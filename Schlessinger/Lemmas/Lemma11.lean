-- import Schlessinger.Categories.ProArtinResAlg
-- import Mathlib.Algebra.Category.ModuleCat.Abelian
-- import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
-- import Schlessinger.Nakayama
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Schlessinger.Categories.Prolimit
import Schlessinger.RelativeCotangentSpace.Defs

-- IMPORTANT: we often have to use categories over Λ with Λ inside of them, so we end up with
-- all sets living in the same universe... maybe this could be fixed somehow
universe u

namespace Deformation

set_option linter.style.header false
-- set_option profiler true

open Deformation IsLocalRing Function CategoryTheory

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

variable [IsLocalRing Λ]
variable (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X]
variable (Y : Type u) [CommRing Y] [Algebra Λ Y] [IsLocalRing Y]

variable {X Y} (f : X →ₐ[Λ] Y) [IsLocalHom f]

theorem surj_tfae_2 : Surjective f → Surjective (map_relCotan f) := by
  intro h
  change Surjective (relativeCotangentSpace.map_aux' f)
  rw [relativeCotangentSpace.map_aux']
  rw [← LinearMap.range_eq_top]
  simp only [Submodule.mapQ, maximalIdeal_map, id_eq, Submodule.range_liftQ, LinearMap.range_comp,
    Submodule.map_mkQ_eq_top]
  rw [← top_le_iff]
  apply le_trans _ le_sup_right
  rw [top_le_iff, LinearMap.range_eq_top]
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := h y
  have : x ∈ (maximalIdeal X) := by aesop
  use ⟨x, this⟩
  aesop


section lem3

local instance [IsResidueAlgebra Λ X] : IsLocalHom (Algebra.ofId Λ X) :=
  letI this : IsLocalHom (algebraMap Λ X) := inferInstance
  AlgHom.isLocalHom_of_isLocalHom_toRingHom _ (h := this)


omit [IsLocalRing Λ] [IsLocalRing X] in
@[simp]
lemma algebraofId_apply (x : Λ) : Algebra.ofId Λ X x = algebraMap Λ X x := rfl

variable (Λ X) in
abbrev f₁ [IsResidueAlgebra Λ X] :=
  Ideal.mapCotangent (maximalIdeal Λ) (maximalIdeal X) (Algebra.ofId Λ X)
    (comap_maximalIdeal (Algebra.ofId Λ X))

variable (Λ X) in
abbrev f₂ := ((cotan_to_relcotan Λ X).restrictScalars Λ)

omit [IsLocalRing Λ] [IsLocalRing X] in
lemma mem_submodule_submodule (A : Submodule Λ X) (J : Submodule Λ A) (x : A) :
    x ∈ J ↔ x.1 ∈ J.map A.subtype := by
  simp only [Submodule.mem_map, Submodule.subtype_apply, SetLike.coe_eq_coe, exists_eq_right]

lemma exact [IsResidueAlgebra Λ X] :
    LinearMap.range (f₁ Λ X) = LinearMap.ker (f₂ Λ X) := by
  apply le_antisymm
  · rintro x ⟨a, _, _⟩
    induction' a using Submodule.Quotient.induction_on with a
    obtain ⟨a, ha⟩ := a
    rw [← Ideal.toCotangent_apply]
    simp only [LinearMap.ker_restrictScalars, Ideal.mapCotangent_toCotangent, algebraofId_apply,
      Submodule.restrictScalars_mem, LinearMap.mem_ker]
    simp only [Ideal.toCotangent_apply, cotan_to_relcotan_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply]
    apply Ideal.mem_sup_right
    exact Ideal.mem_map_of_mem (algebraMap Λ X) ha
  · intro x h
    induction' x using Submodule.Quotient.induction_on with x
    obtain ⟨x, hx⟩ := x
    simp only [LinearMap.ker_restrictScalars, Submodule.restrictScalars_mem, LinearMap.mem_ker,
      cotan_to_relcotan_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply] at h
    obtain ⟨a, b, c, d, _, _⟩ := Submodule.mem_sup.mp h
    have hc : c ∈ (maximalIdeal Λ) • (⊤ : Submodule Λ X) := by simp_all
    -- rw [Ideal.map_eq_submodule_map] at d
    -- suffices (maximalIdeal Λ) • (⊤ : Submodule Λ X) ≤ Submodule.comap ((Submodule.mkQ (maximalIdeal X • ⊤)).restrictScalars Λ) (LinearMap.range (f₁ Λ X)) by
    --   apply this at hc
    --   sorry
    suffices ∃ y : (maximalIdeal Λ), ∃ z : (filter X 2), (algebraMap Λ X y) + z = c by
      obtain ⟨y, z, hc⟩ := this
      subst hc
      use Submodule.Quotient.mk y
      simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, f₁]
      rw [← Ideal.toCotangent_apply, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_apply,
        Submodule.Quotient.eq, mem_submodule_submodule]
      simp [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul,
        AddSubgroupClass.coe_sub, algebraofId_apply]
      ring_nf
      apply Ideal.sub_mem
      · apply (Ideal.neg_mem_iff _).mpr
        exact b
      · exact z.2
    refine Submodule.smul_induction_on hc ?_ ?_
    · intro r hr x hx
      obtain ⟨y, z, hz, _, _⟩ := decomposition Λ x
      use ⟨r * y, ?_⟩
      · use ⟨r • z, ?_⟩
        · simp only [map_mul, smul_add, add_left_inj]
          rw [Algebra.smul_def]
        · rw [Algebra.smul_def, filter, sq]
          apply Ideal.mul_mem_mul _ hz
          · rw [← Ideal.mem_comap]
            apply comap_maximalIdeal (Algebra.ofId Λ X) hr
      · exact Ideal.mul_mem_right _ _ hr
    · rintro _ _ ⟨x₁, x₂, _, _⟩ ⟨y₁, y₂, _, _⟩
      use ⟨x₁.1 + y₁.1, Ideal.add_mem _ x₁.2 y₁.2⟩
      use ⟨x₂.1 + y₂.1, Ideal.add_mem _ x₂.2 y₂.2⟩
      simp only [map_add]
      abel
-- the second part of this proof is really bad
-- #check Submodule.smul_le

variable [IsResidueAlgebra Λ X] [IsResidueAlgebra Λ Y]

variable (Λ X) in
abbrev exactsequence : ComposableArrows (ModuleCat Λ) 2 :=
  ComposableArrows.mk₂
    (ModuleCat.ofHom (f₁ Λ X))
    (ModuleCat.ofHom (f₂ Λ X))

-- i now understand why we dont define things in tactic mode
abbrev sequencemap : exactsequence Λ X ⟶ exactsequence Λ Y :=
  ComposableArrows.homMk₂
    (𝟙 (ModuleCat.of Λ (maximalIdeal Λ).Cotangent))
    (ModuleCat.ofHom ((maximalIdeal X).mapCotangent (maximalIdeal Y) f (comap_maximalIdeal f)))
    (ModuleCat.ofHom (relativeCotangentSpace.map_aux' f))
    (by ext x
        induction' x using Submodule.Quotient.induction_on with x
        rw [← Ideal.toCotangent_apply] -- i should make a simp lemma mapCotangent_mk
        simp)
    (by ext x
        simpa using (congrFun (commutativediag f) x).symm)

-- with four lemma and things
theorem surj_tfae_3 :
    Surjective (map_relCotan f) →
    Surjective ((maximalIdeal X).mapCotangent (maximalIdeal Y) f (comap_maximalIdeal f)) := by
  intro h
  suffices Epi
      (ModuleCat.ofHom ((maximalIdeal X).mapCotangent (maximalIdeal Y) f (comap_maximalIdeal f))) by
    rw [ModuleCat.epi_iff_surjective] at this
    exact this
  apply Abelian.epi_of_epi_of_epi_of_epi (sequencemap f)
  · apply ComposableArrows.exact₂_mk
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      exact exact
    · ext x
      change (f₂ Λ Y) (f₁ Λ Y x) = 0
      rw [← LinearMap.mem_ker, ← exact]
      exact LinearMap.mem_range_self _ _
  · rw [ModuleCat.epi_iff_surjective]
    apply cotan_to_relcotan_surjective
  · simp
    infer_instance
  · rw [ModuleCat.epi_iff_surjective]
    exact h

end lem3

variable [IsResidueAlgebra Λ X] [IsResidueAlgebra Λ Y]

variable [IsNoetherianRing Y] [IsComplete X]
omit [IsLocalRing Λ] [IsResidueAlgebra Λ X] in
theorem surj_tfae_1 :
    Surjective ((maximalIdeal X).mapCotangent (maximalIdeal Y) f (comap_maximalIdeal f))
    → Surjective f := by
  intro h
  apply surj_of_gr_surj
  intro n
  induction' n with n hn
  · rintro y -
    obtain ⟨a, b, c, _, _⟩ := decomposition Λ y
    exact AddSubgroup.add_mem_sup ⟨(algebraMap Λ X) a, by simp⟩ (by simpa)
  · intro y hy
    simp only [filter, pow_add, pow_one, Submodule.mem_toAddSubgroup] at hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro a b c d
      obtain ⟨c1, c2, _, _⟩ : ∃ c1 : maximalIdeal X, ∃ c2 : filter Y 2, f c1 + c2 = c := by
        obtain ⟨e, he⟩ := h (Ideal.toCotangent _ ⟨c, d⟩)
        induction' e using Submodule.Quotient.induction_on with e
        use e
        refine ⟨⟨c - f e.1, ?_⟩, ?_⟩
        · symm at he
          rw [← Ideal.toCotangent_apply, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq] at he
          simpa using he
        · group
      apply hn at b
      rw [AddSubgroup.mem_sup] at b
      obtain ⟨a, ⟨_, g, _, _⟩, c, d, _, _⟩ := b
      simp only [AddMonoidHom.coe_coe, smul_eq_mul]
      rw [add_mul, mul_add, add_assoc, add_assoc]
      apply AddSubgroup.add_mem_sup
      · rw [← map_mul]
        apply AddSubgroup.mem_map_of_mem
        apply Ideal.mul_mem_mul (by trivial) c1.2
      · apply comap_maximalIdeal_pow f at g
        apply AddSubgroup.add_mem
        <;> simp [filter]
        · rw [pow_add]
          apply Ideal.mul_mem_mul <;> simp_all
        · rw [pow_succ]
          apply Ideal.mul_mem_mul <;> simp_all
    · intros
      apply AddMemClass.add_mem <;> simp_all

@[stacks 06S3 "classical case only"]
theorem surj_tfae : List.TFAE [Surjective f,
    Surjective ((maximalIdeal X).mapCotangent (maximalIdeal Y) f (comap_maximalIdeal f)),
    Surjective (map_relCotan f)] := by
  tfae_have 2 → 1 := surj_tfae_1 f
  tfae_have 1 → 3 := surj_tfae_2 f
  tfae_have 3 → 2 := surj_tfae_3 f
  tfae_finish

variable {f} in
-- lemma 1.1 schlessinger
theorem lemma11 : Surjective f ↔ Surjective (map_relCotan f) := (surj_tfae f).out 0 2

end Deformation

-- #min_imports
