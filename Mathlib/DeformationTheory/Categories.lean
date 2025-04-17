import Mathlib.DeformationTheory.InverseLimit
import Mathlib.DeformationTheory.Prolimit
import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki

universe u v

open CategoryTheory IsLocalRing Deformation

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
class isArtinResAlg : Prop where
  [isArtinian : IsArtinianRing X]
  [isResidueAlgebra : IsResidueAlgebra Λ X]

/-- `isArtinResAlg` for elements of the category `LocalAlg` -/
def isArtinResAlg' : Prop := isArtinResAlg Λ A

variable (Λ) in
/-- The fullsubcategory of `LocalAlg` for the property `isArtinResAlg'`,
i.e the category of local Artinian `Λ`-algebras with same residue field as `Λ`. -/
abbrev ArtinResAlg := FullSubcategory (isArtinResAlg' (Λ := Λ))

variable (Λ) in
def ArtinResAlg.of' [IsArtinianRing A] [IsResidueAlgebra Λ A] : ArtinResAlg Λ := by tauto

variable (Λ) in
abbrev ArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : ArtinResAlg Λ := .of' Λ (.of Λ X)

variable (B : ArtinResAlg Λ)

instance : CoeSort (ArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : IsArtinianRing B := B.property.isArtinian

instance : IsResidueAlgebra Λ B := B.property.isResidueAlgebra

instance : isArtinResAlg Λ B := B.property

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

lemma inclusion : isArtinResAlg Λ A → isProArtinResAlg Λ A := by
  rintro ⟨a, b⟩
  have : IsNoetherianRing A := inferInstance
  have : isComplete Λ A := inferInstance
  have : ∀ n, isArtinResAlg Λ (obj A (n + 1)) := by
    intro n
    have : IsArtinianRing (obj A (n + 1)) := inferInstance
    have : IsResidueAlgebra Λ (obj A (n + 1)) := inferInstance
    tauto
  tauto

def inclusionFunctor : (ArtinResAlg Λ) ⥤ (ProArtinResAlg Λ) :=
  FullSubcategory.map (inclusion (Λ:=Λ))


---- slow?

-- instance (n) : IsLocalRing (obj A (n + 1)) := by
--   infer_instance

instance : isProLimit Λ (proLimit Λ C.obj) := sorry

def proLimit_inChat : ProArtinResAlg Λ :=
  .of' Λ (.of Λ (proLimit Λ C.obj))
