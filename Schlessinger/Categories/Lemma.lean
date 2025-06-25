import Schlessinger.IsResidueAlgebra
import Schlessinger.Mathlib.RingTheory.Length
import Schlessinger.Mathlib.Order.Hom.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki

set_option linter.style.header false
-- set_option profiler true

universe u v

open IsLocalRing

namespace Deformation
section


variable (Λ A : Type*) [CommRing Λ] [CommRing A] [Algebra Λ A] [IsLocalRing A]

section length

variable (M : Type*) [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M]

@[stacks 06GG]
lemma length_tower :
    Module.length A M * Module.length Λ (ResidueField A) = Module.length Λ M := by
  generalize h : Module.length A M = n
  induction' n with a
  · have : Module.length Λ (ResidueField A) ≠ 0 := by
      intro h
      rw [Module.length_eq_zero_iff] at h
      nontriviality (ResidueField A)
      exact false_of_nontrivial_of_subsingleton (ResidueField A)
    have := h ▸ Module.length_le_of_tower Λ A M
    simp_all only [ne_eq, top_le_iff, not_false_eq_true, ENat.top_mul]
  · have h'' : Module.length A M ≠ ⊤ := h ▸ ENat.coe_ne_top a
    have := Module.length_ne_top_iff.mp h''
    induction' this with N  _ _ _ M _ _ N h1 h2 h3 generalizing Λ a
    · simp [Module.length_eq_zero, ← h]
    · have h4 := Module.length_eq_add_of_exact N.subtype N.mkQ
        N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      have h4' := Module.length_eq_add_of_exact
        (N.restrictScalars Λ).subtype (N.restrictScalars Λ).mkQ
        (N.restrictScalars Λ).subtype_injective (N.restrictScalars Λ).mkQ_surjective
        (LinearMap.exact_subtype_mkQ (N.restrictScalars Λ))
      simp_all only [(Submodule.Quotient.restrictScalarsEquiv _ _).length_eq,
        Module.length_eq_one]
      rw [← h, ← lt_top_iff_ne_top] at h''
      set b := (Module.length A ↥N).lift (ENat.add_lt_top.mp h'').left
      have h5 := h3 Λ b (ENat.coe_lift _ _).symm (ENat.coe_ne_top b)
      have h6 : Module.length Λ (M ⧸ N) = Module.length Λ (ResidueField A) := by
        obtain ⟨I, hi, hi'⟩ := isSimpleModule_iff_quot_maximal.mp h1
        rw [isMaximal_iff] at hi
        have x := (Classical.choice hi')
        have y := (Submodule.quotEquivOfEq _ _ hi)
        apply LinearEquiv.length_eq
        exact (x ≪≫ₗ y).restrictScalars _
      simp [b] at h5
      rw [← h, add_mul, one_mul, h6, h5]
      rfl

-- it would be enough to have this be ≠ ⊤, which should need less hypotheses
@[simp]
lemma length_residue [IsLocalRing Λ] [IsResidueAlgebra Λ A] :
    Module.length Λ (ResidueField A) = 1 := by
  rw [← (IsResidueAlgebra.algEquiv Λ A).toLinearEquiv.length_eq]
  rw [Module.length_eq_one_iff]
  unfold ResidueField
  rw [isSimpleModule_iff_isCoatom]
  exact Ideal.IsMaximal.out

lemma length_eq [IsLocalRing Λ] [IsResidueAlgebra Λ A] :
    Module.length A M = Module.length Λ M := by
  have := length_tower Λ A M
  simpa using this

end length

open Submodule

-- maybe use span instead?
/-- A residue algebra `A` is generated as a `Λ`-module by the image of `Λ` and `𝔪 A`. -/
lemma range_sup_maximalIdeal_eq_top [IsResidueAlgebra Λ A] :
    (LinearMap.range (Algebra.linearMap Λ A)) ⊔ ((maximalIdeal A).restrictScalars Λ) = ⊤ := by
  rw [← top_le_iff]
  intro y _
  obtain ⟨x, hx⟩ := IsResidueAlgebra.isSurjective Λ A (residue A y)
  let z := (algebraMap Λ A x)
  have : y = z + (y - z) := by abel
  rw [this]
  apply add_mem_sup
  · simp only [LinearMap.mem_range, Algebra.linearMap_apply]
    use x
  · rw [restrictScalars_mem, ← residue_eq_zero_iff, map_sub, ← hx]
    exact sub_self ((algebraMap Λ (ResidueField A)) x)

variable {A} in
lemma decomposition [IsResidueAlgebra Λ A] (a : A) : ∃ a₁ : Λ,
    ∃ a₂ ∈ maximalIdeal A, (algebraMap Λ A) a₁ + a₂ = a := by
  obtain ⟨x, hx⟩ := IsResidueAlgebra.isSurjective Λ A (residue A a)
  let z := (algebraMap Λ A x)
  refine ⟨x, (a - z), ?_, ?_⟩
  · rw [← residue_eq_zero_iff, map_sub, ← hx]
    exact sub_self ((algebraMap Λ (ResidueField A)) x)
  · abel

lemma isNilpotent_maximalIdeal [IsArtinianRing A] : IsNilpotent (maximalIdeal A) := by
  rw [← jacobson_eq_maximalIdeal ⊥ top_ne_bot.symm]
  apply IsArtinianRing.isNilpotent_jacobson_bot

variable {Λ} {A} {B : Type*} [CommRing B] [Algebra Λ B] [IsLocalRing B]
  (f : A →ₐ[Λ] B) {F : Type*} [FunLike F A B] [RingHomClass F A B] (g : F)

lemma isNilpotent_mem_maximalIdeal [IsArtinianRing A] {x : A} (h : x ∈ maximalIdeal A) :
    IsNilpotent x := by
  obtain ⟨n, hn⟩ := isNilpotent_maximalIdeal A
  use n
  suffices x ^ n ∈ maximalIdeal A ^ n by
    rwa [hn] at this
  apply pow_mem_pow _ h

-- because `𝔪 A` is the nilpotent elements
instance [IsArtinianRing A] : IsLocalHom f := by
  suffices IsLocalHom f.toRingHom by apply AlgHom.isLocalHom_of_isLocalHom_toRingHom
  apply ((IsLocalRing.local_hom_TFAE _).out 0 3).mpr
  rw [← jacobson_eq_maximalIdeal ⊥ top_ne_bot.symm, IsArtinianRing.jacobson_eq_radical]
  intro _ hx
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact fun h ↦ h.not_isNilpotent (IsNilpotent.map hx f)

variable [IsLocalHom f] [IsLocalHom g]

/-- If `f` is a local homomorphism, then `f (𝔪 X) ≤ 𝔪 Y`. -/
lemma comap_maximalIdeal : (maximalIdeal A) ≤ (maximalIdeal B).comap f := by
  intro x hx
  simp_all

def maximalIdeal_map :
    (maximalIdeal A) →ₗ[Λ] (maximalIdeal B) := by
  change (maximalIdeal A).restrictScalars Λ →ₗ[Λ] (maximalIdeal B).restrictScalars Λ
  apply LinearMap.restrict f.toLinearMap
  apply comap_maximalIdeal

@[simp]
lemma maximalIdeal_map_apply (x : maximalIdeal A) : (maximalIdeal_map f x).1 = f x := rfl

/-- If `f` is a local homomorphism, then `f (𝔪 X ^ n) ≤ 𝔪 Y ^ n`. -/
lemma comap_maximalIdeal_pow (n) : (maximalIdeal A) ^ n ≤ ((maximalIdeal B) ^ n).comap f := by
  apply le_trans _ (Ideal.le_comap_pow f n)
  apply pow_left_mono
  apply comap_maximalIdeal

/-- if needed `n` is such that (`maximalIdeal B ^ n = 0`) -/
lemma maxideal_pow_le_ker_of_artinian [IsArtinianRing B] : ∃ n, (maximalIdeal A) ^ n ≤ RingHom.ker f := by
  obtain ⟨n, hn⟩ := isNilpotent_maximalIdeal B
  rw [RingHom.ker_eq_comap_bot, bot_eq_zero, ← hn]
  use n
  exact comap_maximalIdeal_pow f n

section bourbakilemma

/- This lemma holds in much more generality. One should define filtrations on groups
and addgroups, graded module associated with a filtrations, topology, maps compatible
with filtrations and maybe show that the AdicCompletion properties are actually
property of the topology defined by the filtration {I ^ n • ⊤}. This proof should adapt easily. -/

variable (A) in
abbrev filter (n) := (maximalIdeal A) ^ n

lemma filter_eq_smul_top (n) : filter A n = ((maximalIdeal A) ^ n • ⊤ : Submodule A A) := by
  simp only [smul_eq_mul, Ideal.mul_top]

variable [IsPrecomplete (maximalIdeal A) A] [IsHausdorff (maximalIdeal B) B]
    (h : ∀ n, (filter B n).toAddSubgroup ≤
      (AddSubgroup.map f (filter A n).toAddSubgroup) ⊔ (filter B (n + 1)).toAddSubgroup)

/- In each step, a preimage is constructed from the preimage of the previous step by
subtracting this delta. -/
private noncomputable def induction_step (y : B)
    {n : ℕ} {xₙ : A} (hk : f xₙ ≡ y [SMOD (filter B n)]) :
    ∃ d, f d ≡ y [SMOD (filter B (n + 1))] ∧ d ≡ xₙ [SMOD (filter A n)] := by
  have h' : y - f (xₙ) ∈ (AddSubgroup.map f (filter A n).toAddSubgroup) ⊔ (filter B (n + 1)).toAddSubgroup := by
    apply h
    rw [mem_toAddSubgroup, ← SModEq.sub_mem]
    exact hk.symm
  rw [AddSubgroup.mem_sup] at h'
  obtain ⟨a, ⟨t, ht, rfl⟩, c, d , e⟩ := h'
  refine ⟨xₙ + t, ?_, ?_⟩
  · rw [SModEq.sub_mem, ← Ideal.neg_mem_iff]
    convert d
    symm at e
    rw [sub_eq_iff_eq_add] at e
    simp only [map_add, e, AddMonoidHom.coe_coe, neg_sub]
    group
  · rw [SModEq.sub_mem, add_sub_cancel_left]
    exact ht

include h in
private noncomputable def preimage_sequence' (y : B) :
  (n : ℕ) → {xₙ : A | f xₙ ≡ y [SMOD (filter B n)]}
  | .zero => ⟨0, by simp⟩
  | .succ n =>
    let ⟨xₙ, hxₙ⟩ := preimage_sequence' y n
    let x := (induction_step f h y hxₙ).choose
    let hx := (induction_step f h y hxₙ).choose_spec
    ⟨x, hx.1⟩

omit [IsLocalHom f] [IsPrecomplete (maximalIdeal A) A] [IsHausdorff (maximalIdeal B) B] in
lemma adiccauchy (y) (n) :
    preimage_sequence' f h y (n + 1) ≡ preimage_sequence' f h y n [SMOD (filter A n)] :=
  (induction_step f h y (preimage_sequence' f h y n).property).choose_spec.2

/- Inductively construct preimage of cauchy sequence. -/
private noncomputable def preimage_sequence (y : B) :
  ∃ x : ℕ → A, (∀ n, f (x n) ≡ y [SMOD (filter B n)]) ∧
    AdicCompletion.IsAdicCauchy (maximalIdeal A) _ x := by
  refine ⟨fun n ↦ (preimage_sequence' f h y n).1, ?_, ?_⟩
  · exact fun n ↦ (preimage_sequence' f h y n).property
  · rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [← filter_eq_smul_top]
    apply SModEq.symm
    apply adiccauchy

include h in
theorem surj_of_gr_surj : Function.Surjective f := by
  intro y
  obtain ⟨x, hy, hx⟩ := preimage_sequence f h y
  obtain ⟨l, hl⟩ := IsPrecomplete.prec ‹_› hx
  use l
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)]
  intro n
  specialize hl n
  specialize hy n
  simp_all only [SModEq.sub_mem, ← filter_eq_smul_top]
  apply comap_maximalIdeal_pow f at hl
  rw [Ideal.mem_comap, ← Ideal.neg_mem_iff, map_sub, neg_sub] at hl
  convert add_mem hl hy using 1
  group

end bourbakilemma

open Function

lemma surjective_iff_maximalIdeal_map [IsResidueAlgebra Λ B] :
    Surjective f ↔ Surjective (maximalIdeal_map f) := by
  constructor <;> intro h
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h y
    refine ⟨⟨x, ?_⟩, ?_⟩
    · subst hx
      simp_all
    · subst hx
      rfl
  · intro y
    obtain ⟨a, b, c, _⟩ := decomposition Λ y
    obtain ⟨⟨x₂, _⟩, _⟩ := h ⟨b, c⟩
    use (algebraMap Λ A a) + x₂
    simp_all [Subtype.ext_iff]

end

section ideals

def relIsoQuotient {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] : Ideal (R ⧸ I) ≃o { J : Ideal R // I ≤ J } :=
  OrderIso.trans (Ideal.relIsoOfSurjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
    (OrderIso.setCongr _ _ (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]))

lemma isartinianring_quotient_iff_wellfounded_subtype (R : Type*) [Ring R] (I : Ideal R)
    [I.IsTwoSided] : IsArtinianRing (R ⧸ I) ↔ WellFoundedLT { p // I ≤ p } := by
  rw [isArtinianRing_iff, IsArtinian]
  -- have e := Ideal.relIsoOfSurjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have e := relIsoQuotient I
  -- exact ⟨fun _ ↦ e.symm.toOrderEmbedding.wellFoundedLT, fun _ ↦ e.toOrderEmbedding.wellFoundedLT⟩
  exact e.wellFoundedLT_congr

instance (R : Type*) [Ring R] (I : Ideal R)
    [I.IsTwoSided] [IsArtinianRing (R ⧸ I)] : WellFoundedLT { p // I ≤ p } := by
  rwa [← isartinianring_quotient_iff_wellfounded_subtype]

end ideals

lemma isArtinian_of_noetherian_nilpotent (X : Type*) [CommRing X] [IsLocalRing X]
    [IsNoetherianRing X] (h : IsNilpotent (maximalIdeal X)) : IsArtinianRing X := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨inferInstance, ?_⟩
  rw [Ring.krullDimLE_zero_iff]
  intro I hI
  rw [IsLocalRing.isMaximal_iff]
  apply le_antisymm
  · apply IsLocalRing.le_maximalIdeal
    exact Ideal.IsPrime.ne_top hI
  · intro x hx
    rw [← hI.radical]
    apply Ideal.radical_mono bot_le
    obtain ⟨n, hn⟩ := h
    use n
    have : x ^ n ∈ (maximalIdeal X) ^ n := Ideal.pow_mem_pow hx _
    simpa [hn] using this
