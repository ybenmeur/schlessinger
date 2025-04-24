import Mathlib.DeformationTheory.Prolimit
import Mathlib.DeformationTheory.Categories

set_option linter.style.header false
-- set_option profiler true

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
class isProArtinResAlg : Prop extends IsNoetherianRing X, isComplete X, IsResidueAlgebra Λ X

/-- `isProArtinResAlg` for elements of the category `LocalAlg` -/
def isProArtinResAlg' : Prop := isProArtinResAlg Λ A

variable (Λ) in
abbrev ProArtinResAlg := FullSubcategory (isProArtinResAlg' (Λ := Λ))

variable (Λ) in
def ProArtinResAlg.of' [IsNoetherianRing A] [isComplete A] [IsResidueAlgebra Λ A] :
    ProArtinResAlg Λ := by tauto

variable (Λ) in
abbrev ProArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsNoetherianRing X] [isComplete X]
    [IsResidueAlgebra Λ X] :
    ProArtinResAlg Λ := .of' Λ (.of Λ X)

variable (C : ProArtinResAlg Λ)

instance : CoeSort (ProArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : isProArtinResAlg Λ C := C.property

-- instance (n) : isArtinResAlg Λ (obj C.obj (n + 1)) := C.property.IsResidueAlgebra n

-- ---- TODO : move this
-- instance [h : IsArtinian Λ A] : IsArtinianRing A := isArtinian_of_tower Λ h

lemma inclusion : isArtinResAlg Λ A → isProArtinResAlg Λ A := by tauto

def inclusionFunctor : (ArtinResAlg Λ) ⥤ (ProArtinResAlg Λ) :=
  FullSubcategory.map (inclusion (Λ:=Λ))

-- TODO: show that A/m^n is in ArtinResAlg
