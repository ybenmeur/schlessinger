import Schlessinger.IsResidueAlgebra
import Schlessinger.Categories.LocalAlg
import Schlessinger.Categories.Lemma
import Mathlib.RingTheory.Artinian.Module

import Schlessinger.Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki

set_option linter.style.header false
-- set_option profiler true

/-! The category of Artinian local `Λ`-algebras with surjective algebra map
from `Λ` to the residue field. -/

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsLocalHom (algebraMap Λ X)]

variable (Λ) in
class isArtinResAlg : Prop extends IsArtinianRing X, IsResidueAlgebra Λ X

---- could be bad
-- instance (priority := low) [IsArtinianRing X] [IsResidueAlgebra Λ X] : isArtinResAlg Λ X := ⟨⟩

/-- `isArtinResAlg` for elements of the category `LocalAlg` -/
def isArtinResAlg' : Prop := isArtinResAlg Λ A

variable (Λ) in
/-- The fullsubcategory of `LocalAlg` for the property `isArtinResAlg'`,
i.e the category of local Artinian `Λ`-algebras with same residue field as `Λ`. -/
abbrev ArtinResAlg := CategoryTheory.ObjectProperty.FullSubcategory (isArtinResAlg' (Λ := Λ))

variable (Λ) in
abbrev ArtinResAlg.of' [IsArtinianRing A] [IsResidueAlgebra Λ A] : ArtinResAlg Λ := ⟨A, by tauto⟩

variable (Λ) in
abbrev ArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : ArtinResAlg Λ := .of' Λ (.of Λ X)

variable (B : ArtinResAlg Λ)

instance : Coe (ArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : CoeSort (ArtinResAlg Λ) (Type _) := ⟨fun x ↦ x.obj⟩

instance : isArtinResAlg Λ B := B.property

def ArtinResAlg.ofHom {X Y : Type v} [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)] [IsArtinianRing X] [IsResidueAlgebra Λ X]
    [CommRing Y] [Algebra Λ Y] [IsLocalRing Y] [IsLocalHom (algebraMap Λ Y)]
    [IsArtinianRing Y] [IsResidueAlgebra Λ Y] (f : X →ₐ[Λ] Y) :
    ArtinResAlg.of Λ X ⟶ ArtinResAlg.of Λ Y := LocalAlg.ofHom f

def ArtinResAlg.ofHom' {X Y : ArtinResAlg Λ} (f : X →ₐ[Λ] Y) : X ⟶ Y := LocalAlg.ofHom f

omit [IsLocalHom (algebraMap Λ X)] in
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

-- @[simp]
lemma carrier_obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : (ArtinResAlg.of Λ X : Type v) = X := rfl

lemma obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] :
    (ArtinResAlg.of Λ X).obj = LocalAlg.of Λ X := rfl

@[simp]
lemma concreteHom {A B : ArtinResAlg Λ} (f : A ⟶ B) :
    ConcreteCategory.hom f = f.hom := rfl

@[simp]
lemma ofHom_apply {A B : ArtinResAlg Λ} (f : A →ₐ[Λ] B) [IsLocalHom f] (x : A) :
    (LocalAlg.ofHom f) x = f x := rfl

@[simp]
lemma homComp {A B C : ArtinResAlg Λ} (f : A ⟶ B) (g : B ⟶ C):
  (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp]
lemma id_artin {A : ArtinResAlg Λ} : 𝟙 A = 𝟙 (A : LocalAlg Λ) := rfl
