import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Module

import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki

set_option linter.style.header false
-- set_option profiler true

/-! The category of Artinian local `Λ`-algebras with surjective algebra map
from `Λ` to the residue field. -/

universe u v

open CategoryTheory IsLocalRing Deformation Limits

section lem

variable (Λ A M : Type*) [CommRing Λ] [CommRing A] [Algebra Λ A]
  [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M]

lemma length_le_of_tower : Module.length A M ≤ Module.length Λ M := by
  simp [Module.length, WithBot.unbot_le_iff]
  apply Order.krullDim_le_of_strictMono (Submodule.restrictScalars _)
  tauto

variable [IsLocalRing A]
lemma length_tower :
    Module.length A M * Module.length Λ (ResidueField A) = Module.length Λ M := by
  generalize h : Module.length A M = n
  induction' n with a
  · have : Module.length Λ (ResidueField A) ≠ 0 := by
      intro h
      rw [Module.length_eq_zero_iff] at h
      nontriviality (ResidueField A)
      exact false_of_nontrivial_of_subsingleton (ResidueField A)
    have := h ▸ length_le_of_tower Λ A M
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

@[simp]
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
  simpa using this

end lem

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsLocalHom (algebraMap Λ X)]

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
def ArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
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

lemma carrier_obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : (ArtinResAlg.of Λ X : Type v) = X := rfl

lemma obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] :
    (ArtinResAlg.of Λ X).obj = LocalAlg.of Λ X := rfl

@[simp]
lemma concreteHom {A B : ArtinResAlg Λ} (f : A ⟶ B) :
    (ConcreteCategory.hom f).hom' = f.hom := rfl
