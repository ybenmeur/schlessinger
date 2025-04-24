import Mathlib.DeformationTheory.ProCategory
import Mathlib.DeformationTheory.HasPullbacks
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Submodule.RestrictScalars

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] -- [IsNoetherianRing Λ]

section cotangentSpace

variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
@[simps]
def denom [isProArtinResAlg Λ X] : Submodule Λ (maximalIdeal X) where
  carrier := setOf fun x ↦ x.1 ∈ maximalIdeal X ^ 2 ⊔ Ideal.map (algebraMap Λ X) (maximalIdeal Λ)
  add_mem' := by
    intro a b a_1 a_2
    simp_all only [Set.mem_setOf_eq, Submodule.coe_add]
    apply Submodule.add_mem <;> trivial
  zero_mem' := by
    simp_all only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, Submodule.zero_mem]
  smul_mem' := by
    intro c x h
    simp_all only [Set.mem_setOf_eq, SetLike.val_smul_of_tower]
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ h

def relativeCotangentSpace [isProArtinResAlg Λ X] :=
  (maximalIdeal X) ⧸ denom Λ X

end cotangentSpace

section surjectionprops

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p)

structure IsSmallExtension : Prop where
  principal : IsPrincipal <| ker p.hom
  nonZero : ker p.hom ≠ 0
  small : maximalIdeal B * (ker p.hom) = 0

omit [IsLocalRing Λ] in
lemma lem : IsSmallExtension p → IsSimpleModule B (ker p.hom) := by
  rintro ⟨⟨r, hr⟩, b, c⟩
  refine isSimpleModule_iff_isAtom.mpr ?_
  refine isAtom_iff_le_of_ge.mpr ⟨b, ?_⟩
  intro I h1 h2 x hx
  simp_all only [Ideal.submodule_span_eq, zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨s, hs⟩ := hx
  subst hs
  obtain ⟨i, hi, hi'⟩ : ∃ i, i ∈ I ∧ i ≠ 0 := exists_mem_ne_zero_of_ne_bot h1
  have := h2 hi
  rw [Ideal.mem_span_singleton] at this
  obtain ⟨si, hsi⟩ := this
  subst hsi
  have : IsUnit si := by
    rw [← @IsLocalRing.not_mem_maximalIdeal]
    intro h
    rw [mul_comm] at hi'
    apply hi'
    have : si * r ∈ maximalIdeal ↑B.obj * Ideal.span {r} := by
      apply Ideal.mul_mem_mul
      · exact h
      · exact Ideal.mem_span_singleton_self r
    rw [c] at this
    exact this
  have : r * s = (r * si) * (this.unit⁻¹ * s) := by
    field_simp
    ring
  rw [this]
  exact Ideal.IsTwoSided.mul_mem_of_left _ hi

omit [IsLocalRing Λ] in
lemma lem' : IsSimpleModule B (ker p.hom) → IsSmallExtension p := by
  rw [isSimpleModule_iff_isAtom]
  intro h
  constructor
  · have : (ker (LocalAlg.Hom.hom p)) ≠ ⊥ := h.1
    obtain ⟨r, hr, hr'⟩ := exists_mem_ne_zero_of_ne_bot this
    use r
    symm
    rw [← IsAtom.le_iff_eq h]
    · exact (span_singleton_le_iff_mem r (ker (LocalAlg.Hom.hom p))).mpr hr
    · simp_all only [ne_eq, mem_ker, Ideal.submodule_span_eq,
        Ideal.span_singleton_eq_bot, not_false_eq_true]
  · exact h.1
  · apply h.2
    by_contra hc
    simp_all [lt_iff_le_and_ne]
    have : maximalIdeal ↑B.obj * ker (LocalAlg.Hom.hom p) ≤ ker (LocalAlg.Hom.hom p) := by
      exact Ideal.mul_le_left
    simp_all
    have (n) : maximalIdeal ↑B.obj ^ n * ker (LocalAlg.Hom.hom p) = ker (LocalAlg.Hom.hom p) := by
      induction n
      · simp
      · rwa [pow_add, pow_one, mul_assoc, hc]
    have ⟨a, b⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R:=B)
    rw [IsLocalRing.jacobson_eq_maximalIdeal] at b
    · specialize this a
      apply h.1
      symm
      simpa [b] using this
    · exact Ne.symm top_ne_bot

omit [IsLocalRing Λ] in
lemma isSmallExtension_iff : IsSmallExtension p ↔ IsSimpleModule B (ker p.hom) := ⟨lem p, lem' p⟩

lemma isSmallExtension_iff_length (h : Surjective p) :
    IsSmallExtension p ↔ Module.length Λ B = Module.length Λ A + 1 := by
  rw [isSmallExtension_iff, ← Module.length_eq_one_iff, length_eq Λ]
  have : Module.length Λ B = Module.length Λ (ker (LocalAlg.Hom.hom p)) + Module.length Λ A := by
    refine Module.length_eq_add_of_exact ?_ ?_ ?_ ?_ ?_
    · exact Submodule.subtype ((ker (LocalAlg.Hom.hom p)).restrictScalars _)
    · exact p.hom.toLinearMap
    · apply Submodule.subtype_injective
    · exact h
    · rw [Exact]
      intro y -- aesop proof
      simp_all only [AlgHom.toLinearMap_apply, Set.mem_range, Subtype.exists, mem_ker]
      apply Iff.intro
      · intro a
        apply Exists.intro
        · apply Exists.intro
          · rfl
          · simp_all only
      · intro a
        obtain ⟨w, h_1⟩ := a
        obtain ⟨w_1, h_1⟩ := h_1
        subst h_1
        exact w_1
  rw [this, add_comm]
  have : Module.length Λ ↑A.obj ≠ ⊤ := Module.length_ne_top
  rw [(ENat.add_right_injective_of_ne_top this).eq_iff]


@[elab_as_elim]
theorem smallext_induction {C : ∀ {A₁ A₂ : ArtinResAlg Λ}, (A₁ ⟶ A₂) → Prop} (p : B ⟶ A)
    (h : Surjective p)
    (h0 : ∀ {A₁ A₂ : ArtinResAlg Λ} (q : A₁ ⟶ A₂), Bijective q → C q)
    (ih : ∀ {A₁ A₂ A₃ : ArtinResAlg Λ} (q₁ : A₁ ⟶ A₂) (q₂ : A₂ ⟶ A₃),
      Surjective q₁ → IsSmallExtension q₁ → Surjective q₂ → C q₂ → C (q₁ ≫ q₂)) : C p := by
  nontriviality B.obj
  nontriviality A.obj
  generalize hn : length Λ B = n
  induction' n using ENat.nat_induction with n ihn generalizing A B
  · exfalso
    rw [length_eq_zero_iff] at hn
    exact false_of_nontrivial_of_subsingleton ↑B.obj
  · by_cases hk : ker p.hom = ⊥
    · apply h0
      rw [← injective_iff_ker_eq_bot] at hk
      exact ⟨hk, h⟩
    · have ⟨N, ⟨eq, ne⟩, min⟩ := wellFounded_lt.has_min {N | N ≤ ker p.hom ∧ N ≠ ⊥}
        ⟨_, le_refl _, hk⟩
      have nontriv : Nontrivial (B ⧸ N) := by
        apply Ideal.Quotient.nontrivial
        apply ne_top_of_le_ne_top _ eq
        exact ker_ne_top (LocalAlg.Hom.hom p)
      have aaa : IsLocalHom (Ideal.Quotient.mkₐ Λ N).toRingHom := by
        have : (Ideal.Quotient.mkₐ Λ N).toRingHom = (algebraMap B (B ⧸ N)) := rfl
        rw [this]
        infer_instance
      set q₁ : B ⟶ ArtinResAlg.of Λ (B ⧸ N) := (LocalAlg.ofHom (Ideal.Quotient.mkₐ Λ N))
      have hq₁ : IsSmallExtension (Λ:=Λ) (A:=.of Λ (B ⧸ N)) q₁ := by
        rw [isSmallExtension_iff, isSimpleModule_iff_isAtom]
        have : (ker (LocalAlg.Hom.hom q₁)) = N := Ideal.Quotient.mkₐ_ker Λ N
        rw [this]
        refine ⟨ne, ?_⟩
        intro b hb
        by_contra hc
        specialize min b ⟨le_trans hb.le eq, hc⟩
        exact min hb
      have : IsLocalHom (Ideal.Quotient.liftₐ N p.hom (fun a ha ↦ eq ha)).toRingHom := by
        rw [Ideal.Quotient.liftₐ]
        infer_instance
      set q₂ : ArtinResAlg.of Λ (B ⧸ N) ⟶ A :=
        (LocalAlg.ofHom (Ideal.Quotient.liftₐ N p.hom (fun a ha ↦ eq ha)))
      have : q₁ ≫ q₂ = p := rfl
      rw [← this]
      apply ih
      · exact Ideal.Quotient.mkₐ_surjective Λ N
      · exact hq₁
      · exact Ideal.Quotient.lift_surjective_of_surjective N _ h
      · apply ihn
        · exact Ideal.Quotient.lift_surjective_of_surjective N _ h
        · infer_instance
        · infer_instance
        · simp [carrier_obj_of]
          rw [(isSmallExtension_iff_length q₁ (Ideal.Quotient.mkₐ_surjective Λ N)).mp hq₁] at hn
          simp [carrier_obj_of] at hn
          exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hn
  · exfalso
    exact Module.length_ne_top hn

def IsEssential : Prop :=
  ∀ (C : ArtinResAlg Λ) (q : C ⟶ B), Surjective (q ≫ p) → Surjective q

end surjectionprops

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
   hom : A.1 ⟶ B.1
   comp : F.map hom A.2 = B.2

/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u :=
  let a := F
  sorry

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

-- TODO : define this
structure Procouple.Hom (A B : Procouple F) where
   hom : A.1 ⟶ B.1
  --  comp : F.map hom A.2 = B.2

/-- TODO : canonical isomorphism from Fhat to natural transformation `hR → F` -/
def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app := sorry
  naturality := sorry

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
def Prorepresents (x : Procouple F) := IsIso (nattrans_of F x.2)


-- smooth
variable (G : ArtinResAlg Λ ⥤ Type u) (η : F ⟶ G)

variable {F G} in
/-- The maps involved in the definition of smooth natural transformation. -/
noncomputable abbrev smooth_def_maps {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    F.obj B ⟶ pullback (η.app A) (G.map f) :=
  pullback.lift (F.map f) (η.app B) (η.naturality f)

/-- a natural transformation `F ⟹ G` is smooth if for any surjective `B ⟶ A` in `ArtinResidueAlg`
the induced morphism `F B ⟶ F A ⨯_G(A) G B` is surjective -/
def IsSmooth := ∀ (A B : ArtinResAlg Λ) (f : B ⟶ A), Surjective f → Surjective (smooth_def_maps η f)
---- TODO: enough for f small extensions

-- TODO: show surjective

-- TODO: show this for any trivsqrext
instance : IsLocalAlgebra Λ (DualNumber (ResidueField Λ)) := sorry

---- temp noncomputable
noncomputable def dualNumber_in_C : ArtinResAlg Λ where
  obj := .of _ (DualNumber (ResidueField Λ))
  property := sorry

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`).
If `F = h_R`, then it is `Hom(R, k[ε])`, which is the usual tangent space of `R`. -/
def tangentSpaceF := F.obj dualNumber_in_C


structure Hull where
  x : Procouple F
  prop : IsSmooth _ _ (nattrans_of F x.2) ∧
    Bijective ((nattrans_of F x.2).app dualNumber_in_C)
