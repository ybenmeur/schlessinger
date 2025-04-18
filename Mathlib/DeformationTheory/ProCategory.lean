import Mathlib.DeformationTheory.Prolimit
import Mathlib.DeformationTheory.Categories

-- set_option profiler true

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
/-- the property that a local `Λ`-algebra has all quotients Artinian and residue algebras.
When the algebra is complete, this means that it is corresponds to a projective limit
of objects in `ArtinResidueAlg Λ`. -/
abbrev isProLimit := ∀ n, isArtinResAlg Λ (obj X (n + 1))

variable (Λ) in
class isProArtinResAlg : Prop where
  [isNoetherian : IsNoetherianRing X]
  [isComplete : isComplete Λ X]
  [isProLimit : isProLimit Λ X]

attribute [instance] isProArtinResAlg.isNoetherian isProArtinResAlg.isComplete
  isProArtinResAlg.isProLimit

/-- `isProArtinResAlg` for elements of the category `LocalAlg` -/
def isProArtinResAlg' : Prop := isProArtinResAlg Λ A

variable (Λ) in
abbrev ProArtinResAlg := FullSubcategory (isProArtinResAlg' (Λ := Λ))

variable (Λ) in
def ProArtinResAlg.of' [IsNoetherianRing A] [isComplete Λ A]
    [isProLimit Λ A] :
    ProArtinResAlg Λ := by tauto

variable (Λ) in
abbrev ProArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsNoetherianRing X] [isComplete Λ X]
    [isProLimit Λ X] :
    ProArtinResAlg Λ := .of' Λ (.of Λ X)

variable (C : ProArtinResAlg Λ)

instance : CoeSort (ProArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : IsNoetherianRing C := C.property.isNoetherian

instance : isComplete Λ C := C.property.isComplete

instance : isProArtinResAlg Λ C := C.property

instance (n) : isArtinResAlg Λ (obj C.obj (n + 1)) := C.property.isProLimit n

---- TODO : move this
instance [h : IsArtinian Λ A] : IsArtinianRing A := isArtinian_of_tower Λ h

lemma inclusion : isArtinResAlg Λ A → isProArtinResAlg Λ A := by
  rintro ⟨a, b⟩
  have : IsNoetherianRing A := inferInstance
  have : isComplete Λ A := inferInstance
  have : ∀ n, isArtinResAlg Λ (obj A (n + 1)) := by
    intro n
    have : IsArtinian Λ (obj A (n + 1)) := sorry -- quotient by an ideal instead of submodule
    ---- actually this will be fixed when i refactor prolimit
    have : IsResidueAlgebra Λ (obj A (n + 1)) := inferInstance
    tauto
  tauto

def inclusionFunctor : (ArtinResAlg Λ) ⥤ (ProArtinResAlg Λ) :=
  FullSubcategory.map (inclusion (Λ:=Λ))
