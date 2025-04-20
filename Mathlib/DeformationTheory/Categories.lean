import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Module

import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki

-- set_option profiler true

universe u v

open CategoryTheory IsLocalRing Deformation Limits

section lem

variable (Λ A M : Type*) [CommRing Λ] [CommRing A] [Algebra Λ A]
  [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M]

@[simp]
lemma length_quot_restrictscalar (N : Submodule A M) :
    Module.length Λ (M ⧸ (N.restrictScalars Λ)) = Module.length Λ (M ⧸ N) := by
  apply LinearEquiv.length_eq
  exact Submodule.Quotient.restrictScalarsEquiv Λ N

@[simp]
lemma length_restrictscalar (N : Submodule A M) :
    Module.length Λ (N.restrictScalars Λ) = Module.length Λ N := by
  apply LinearEquiv.length_eq
  exact (LinearEquiv.refl Λ ↥N).symm

lemma length_mono : Module.length A M ≤ Module.length Λ M := by
  simp [Module.length, WithBot.unbot_le_iff]
  apply Order.krullDim_le_of_strictMono (Submodule.restrictScalars _)
  tauto

variable [IsLocalRing A]
---- i think this proof would have been much easier with induction on IsFiniteLength instead
lemma length_tower :
    Module.length A M * Module.length Λ (ResidueField A) = Module.length Λ M := by
  generalize h : Module.length A M = n
  induction' n with a
  · have : Module.length Λ (ResidueField A) ≠ 0 := by
      intro h
      rw [Module.length_eq_zero_iff] at h
      nontriviality (ResidueField A)
      exact false_of_nontrivial_of_subsingleton (ResidueField A)
    have := h ▸ length_mono Λ A M
    simp_all only [ne_eq, top_le_iff, not_false_eq_true, ENat.top_mul]
  · induction' a using Nat.strong_induction_on with a ha generalizing M
    by_cases h' : IsSimpleModule A M
    · obtain ⟨I, hi, hi'⟩ := isSimpleModule_iff_quot_maximal.mp h'
      rw [isMaximal_iff] at hi
      set x := (Classical.choice hi')
      rw [hi] at x
      simp_all [← h]
      apply LinearEquiv.length_eq
      exact x.symm.restrictScalars _
    · rw [IsSimpleModule, isSimpleOrder_iff] at h'
      simp at h'
      by_cases ht : Subsingleton M
      · simp [Module.length_eq_zero, ← h]
      · replace ht : Nontrivial M := not_subsingleton_iff_nontrivial.mp ht
        have hN := Classical.choose_spec (h' ht)
        set N := Classical.choose (h' ht)
        have h1 := Module.length_eq_add_of_exact N.subtype N.mkQ
          N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
        have h1' := Module.length_eq_add_of_exact
          (N.restrictScalars Λ).subtype (N.restrictScalars Λ).mkQ
          (N.restrictScalars Λ).subtype_injective (N.restrictScalars Λ).mkQ_surjective
          (LinearMap.exact_subtype_mkQ (N.restrictScalars Λ))
        have h'' : Module.length A M < ⊤ := h ▸ ENat.coe_lt_top a
        obtain ⟨h2, h2'⟩ : IsNoetherian A M ∧ IsArtinian A M := by
          rw [← isFiniteLength_iff_isNoetherian_isArtinian, ← Module.length_ne_top_iff]
          exact h''.ne
        rw [h1] at h''
        have h6 := ENat.lift_add _ _ h''
        simp [h, ← h1, -ENat.lift_add] at h6
        have h3 := Submodule.length_lt hN.right
        set b := (Module.length A ↥N).lift (ENat.add_lt_top.mp h'').left
        set c := (Module.length A (M ⧸ N)).lift (ENat.add_lt_top.mp h'').right
        replace h3 : b < a := by unfold b; simp_all only [Nat.cast_add, ne_eq, ENat.lift_lt_iff]
        have h4 := ha _ h3 _ (ENat.coe_lift _ _).symm
        simp [b] at h4
        have h5' : (Module.length A (M ⧸ N)) < ⊤ := (ENat.add_lt_top.mp h'').right
        have : 0 < Module.length A N := by
            rw [Module.length_pos_iff, Submodule.nontrivial_iff_ne_bot]
            exact hN.left
        replace : 0 < b := ENat.lt_lift_iff.mpr this
        have h5 : c < a := by linarith
        have h6 := ha _ h5 _ (ENat.coe_lift _ _).symm
        simp [c] at h6
        rw [← h, h1, h1', add_mul, h4, h6]
        simp

lemma length_residue [IsLocalRing Λ] [IsLocalHom (algebraMap Λ A)] [IsResidueAlgebra Λ A] :
    Module.length Λ (ResidueField A) = 1 := by
  rw [← (IsResidueAlgebra.algEquiv Λ A).toLinearEquiv.length_eq]
  rw [Module.length_eq_one_iff]
  unfold ResidueField
  rw [isSimpleModule_iff_isCoatom]
  exact Ideal.IsMaximal.out

lemma length_eq [IsLocalRing Λ] [IsLocalHom (algebraMap Λ A)] [IsResidueAlgebra Λ A] :
    Module.length A M = Module.length Λ M := by
  have := length_tower Λ A M
  simpa [length_residue]

end lem

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalAlgebra Λ X]

variable (Λ) in
class isArtinResAlg : Prop extends IsArtinianRing X, IsResidueAlgebra Λ X

---- could be bad
instance [IsArtinianRing X] [IsResidueAlgebra Λ X] : isArtinResAlg Λ X := ⟨⟩

/-- `isArtinResAlg` for elements of the category `LocalAlg` -/
def isArtinResAlg' : Prop := isArtinResAlg Λ A

variable (Λ) in
/-- The fullsubcategory of `LocalAlg` for the property `isArtinResAlg'`,
i.e the category of local Artinian `Λ`-algebras with same residue field as `Λ`. -/
abbrev ArtinResAlg := FullSubcategory (isArtinResAlg' (Λ := Λ))

variable (Λ) in
def ArtinResAlg.of' [IsArtinianRing A] [IsResidueAlgebra Λ A] : ArtinResAlg Λ := by tauto

variable (Λ) in
def ArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalAlgebra Λ X]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : ArtinResAlg Λ := .of' Λ (.of Λ X)

variable (B : ArtinResAlg Λ)

instance : CoeSort (ArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : isArtinResAlg Λ B := B.property

lemma isArtinianNoethrianModule [isArtinResAlg Λ X] [IsLocalRing Λ] :
    IsNoetherian Λ X ∧ IsArtinian Λ X := by
  rw [← isFiniteLength_iff_isNoetherian_isArtinian, ← Module.length_ne_top_iff,
    ← length_eq Λ X, Module.length_ne_top_iff, ← isArtinianRing_iff_isFiniteLength]
  infer_instance

instance [isArtinResAlg Λ X] [IsLocalRing Λ] : IsArtinian Λ X :=
  (isArtinianNoethrianModule X).2

instance [isArtinResAlg Λ X] [IsLocalRing Λ] : IsNoetherian Λ X :=
  (isArtinianNoethrianModule X).1

lemma coe_of' [IsArtinianRing A] [IsResidueAlgebra Λ A] : (ArtinResAlg.of' Λ A) = A := rfl

lemma carrier_obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalAlgebra Λ X]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : (ArtinResAlg.of Λ X : Type v) = X := rfl

lemma obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalAlgebra Λ X]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] :
    (ArtinResAlg.of Λ X).obj = LocalAlg.of Λ X := rfl

@[simp]
lemma concreteHom {A B : ArtinResAlg Λ} (f : A ⟶ B) :
    (ConcreteCategory.hom f).hom' = f.hom := rfl
