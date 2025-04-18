import Mathlib.DeformationTheory.Prolimit
import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki

-- set_option profiler true

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
class isArtinResAlg : Prop where
  [isArtinian : IsArtinian Λ X]
  [isResidueAlgebra : IsResidueAlgebra Λ X]

attribute [instance] isArtinResAlg.isArtinian isArtinResAlg.isResidueAlgebra

/-- `isArtinResAlg` for elements of the category `LocalAlg` -/
def isArtinResAlg' : Prop := isArtinResAlg Λ A

variable (Λ) in
/-- The fullsubcategory of `LocalAlg` for the property `isArtinResAlg'`,
i.e the category of local Artinian `Λ`-algebras with same residue field as `Λ`. -/
abbrev ArtinResAlg := FullSubcategory (isArtinResAlg' (Λ := Λ))

variable (Λ) in
def ArtinResAlg.of' [IsArtinian Λ A] [IsResidueAlgebra Λ A] : ArtinResAlg Λ := by tauto

variable (Λ) in
def ArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsArtinian Λ X] [IsResidueAlgebra Λ X] : ArtinResAlg Λ := .of' Λ (.of Λ X)

variable (B : ArtinResAlg Λ)

instance : CoeSort (ArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : IsArtinian Λ B := B.property.isArtinian

instance : IsResidueAlgebra Λ B := B.property.isResidueAlgebra

instance : isArtinResAlg Λ B := B.property

-- @[simp]
lemma coe_of' [IsArtinian Λ A] [IsResidueAlgebra Λ A] : (ArtinResAlg.of' Λ A) = A := rfl

-- @[simp]
lemma carrier_obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsArtinian Λ X] [IsResidueAlgebra Λ X] : (ArtinResAlg.of Λ X : Type v) = X := rfl

-- @[simp]
lemma obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsArtinian Λ X] [IsResidueAlgebra Λ X] :
    (ArtinResAlg.of Λ X).obj = LocalAlg.of Λ X := rfl
