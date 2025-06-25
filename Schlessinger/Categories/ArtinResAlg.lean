import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Schlessinger.Categories.Lemma

universe u

open CategoryTheory Function Limits IsLocalRing

namespace Deformation

variable (Λ : Type u) [CommRing Λ]

-- /-- A local proartinian algebra is a topological ring that is local and proartinian,
-- and that the induced map on the residue fields is bijective. -/
-- class IsLocalProartinianAlgebra
--     (R : Type u) [CommRing R] [TopologicalSpace R] [Algebra Λ R] : Prop extends
--   IsTopologicalRing R, IsLocalRing R, IsProartinian R,
--   IsLocalHom (algebraMap Λ R), IsResidueAlgebra Λ R

variable (X : Type u) [CommRing X] [Algebra Λ X]

class IsArtinResAlg : Prop extends IsLocalRing X, IsArtinianRing X, IsResidueAlgebra Λ X,
  IsLocalHom (algebraMap Λ X)

/-- The category of local proartinian algebras over `Λ` with fixed residue field `𝕜`. -/
structure ArtinResAlg where
  /-- Underlying set of a `ArtinResAlg` -/
  carrier : Type u
  /-- ring structure of a `ArtinResAlg` -/
  [commRing : CommRing carrier]
  /-- algebra structure of a `ArtinResAlg` -/
  [algebra : Algebra Λ carrier]
  /-- local + Artinian + ResidueAlgebra + LocalHom -/
  [isArtinResAlg : IsArtinResAlg Λ carrier]

local notation3:max "𝓒" Λ => ArtinResAlg Λ

namespace ArtinResAlg

attribute [instance] commRing algebra isArtinResAlg

initialize_simps_projections ArtinResAlg (-commRing, -algebra)

instance : CoeSort (ArtinResAlg Λ) (Type u) := ⟨carrier⟩

attribute [coe] ArtinResAlg.carrier

/-- Make a `ArtinResAlg` from an unbundled algebra. -/
abbrev of (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsArtinianRing X]
  [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)] :
    ArtinResAlg Λ := {
  carrier := X
  isArtinResAlg := ⟨⟩ }

lemma coe_of (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsArtinianRing X]
  [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)] :
    of Λ X = X := rfl

variable {Λ} in
/-- The type of morphisms in `ArtinResAlg Λ`. -/
@[ext]
structure Hom (A B : ArtinResAlg Λ) where
  /-- The underlying algebra map. -/
  hom : A →ₐ[Λ] B

instance : Category (ArtinResAlg Λ) where
  Hom A B := Hom A B
  id A := ⟨AlgHom.id Λ A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

-- instance (A B : ArtinResAlg Λ) (f : A ⟶ B) : IsLocalHom f.hom := by
--   convert isLocalHom_of_isContinuous_of_isProartinian f.hom.toRingHom f.hom.cont
--   exact ⟨fun ⟨H⟩ ↦ ⟨H⟩, fun ⟨H⟩ ↦ ⟨H⟩⟩

variable {Λ} in
/-- Typecheck an `AlgHom` as a morphism in `ArtinResAlg`. -/
abbrev ofHom {A B : Type u}
    [CommRing A] [Algebra Λ A] [IsLocalRing A] [IsArtinianRing A]
  [IsResidueAlgebra Λ A] [IsLocalHom (algebraMap Λ A)]
    [CommRing B] [Algebra Λ B] [IsLocalRing B] [IsArtinianRing B]
  [IsResidueAlgebra Λ B] [IsLocalHom (algebraMap Λ B)]
    (f : A →ₐ[Λ] B) :
    of Λ A ⟶ of Λ B := ⟨f⟩

variable {Λ}

variable {X Y Z : Type u}
  [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsArtinianRing X]
  [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)]
  [CommRing Y] [Algebra Λ Y] [IsLocalRing Y] [IsArtinianRing Y]
  [IsResidueAlgebra Λ Y] [IsLocalHom (algebraMap Λ Y)]
  [CommRing Z] [Algebra Λ Z] [IsLocalRing Z] [IsArtinianRing Z]
  [IsResidueAlgebra Λ Z] [IsLocalHom (algebraMap Λ Z)]

variable {A B C : ArtinResAlg Λ}

@[simp]
lemma hom_id : (𝟙 A :).hom = AlgHom.id Λ A := rfl

lemma id_apply (x) : (𝟙 A :).hom x = x := rfl

@[simp]
lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma comp_apply (f : A ⟶ B) (g : B ⟶ C) (x) : (f ≫ g).hom x = g.hom (f.hom x) := rfl

@[ext]
lemma hom_ext {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

lemma hom_ofHom (f : X →ₐ[Λ] Y) : (ofHom f).hom = f := rfl

@[simp]
lemma ofHom_hom (f : A ⟶ B) : ofHom (Hom.hom f) = f := rfl

@[simp]
lemma ofHom_id : ofHom (AlgHom.id Λ X) = 𝟙 (of Λ X) := rfl

@[simp]
lemma ofHom_comp (f : X →ₐ[Λ] Y) (g : Y →ₐ[Λ] Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Build an isomorphism in the category `ArtinResAlg R` from a
  `ContinuousAlgEquiv` between `Algebra`s. -/
@[simps]
def ofEquiv (e : X ≃ₐ[Λ] Y) : of Λ X ≅ of Λ Y where
  hom := ofHom (e : X →ₐ[Λ] Y)
  inv := ofHom (e.symm : Y →ₐ[Λ] X)

/-- Build a `ContinuousAlgEquiv` from an isomorphism in the category `ArtinResAlg R`. -/
def _root_.CategoryTheory.Iso.ArtintoAlgEquiv (i : A ≅ B) : A ≃ₐ[Λ] B where
  __ := i.hom.hom
  invFun := i.inv.hom
  left_inv _ := by simp [← hom_comp, ← comp_apply]
  right_inv _ := by simp [← hom_comp, ← comp_apply]

-- section self

-- variable [IsLocalRing Λ] [IsNoetherianRing Λ]

-- -- /-- `Λ` as a proartinian local algebra. -/
-- -- def self : 𝓒 Λ where
-- --   carrier := Λ
-- --   isArtinResAlg := sorry

-- -- /-- The structure map of a proartinian local algebra as a morphism in the category. -/
-- -- def fromSelf (R : ArtinResAlg Λ) : self ⟶ R where
-- --   hom := Algebra.ofId _ _

-- -- instance (R : ArtinResAlg Λ) : Unique (self ⟶ R) := by
-- --   refine ⟨⟨fromSelf R⟩, fun f ↦ ?_⟩
-- --   ext : 1
-- --   apply AlgHom.coe_inj.mp
-- --   ext

-- -- /-- `Λ` is initial in `ArtinResAlg`. -/
-- -- def isInitialSelf : IsInitial (self (Λ := Λ)) := .ofUnique _

-- end self

section residueField

variable [IsLocalRing Λ]

/-- The residue field `𝕜` as a proartinian local algebra. -/
def residueField : 𝓒 Λ := .of Λ (ResidueField Λ)

noncomputable
instance : Field (residueField (Λ := Λ)) := inferInstanceAs (Field (ResidueField Λ))

/-- The quotient map of a `ArtinResAlg` to the residue field. -/
noncomputable
def toResidueField (R : ArtinResAlg Λ) : R ⟶ residueField where
  hom := (IsResidueAlgebra.algEquiv Λ R).symm.toAlgHom.comp (IsScalarTower.toAlgHom Λ R _)

lemma toResidueField_surjective (R : ArtinResAlg Λ) :
    Function.Surjective (toResidueField R).hom :=
  (IsResidueAlgebra.algEquiv Λ R).symm.surjective.comp Ideal.Quotient.mk_surjective

lemma ker_toResidueField (R : ArtinResAlg Λ) :
    RingHom.ker (toResidueField R).hom = maximalIdeal R :=
  (RingHom.ker_comp_of_injective _ (f := (IsResidueAlgebra.algEquiv Λ R).symm.toRingHom)
    (IsResidueAlgebra.algEquiv Λ R).symm.injective).trans Ideal.mk_ker

lemma to_residueField_apply {R : 𝓒 Λ} (f : R ⟶ residueField) (r : R.carrier) :
    f.hom r = residue _ (IsResidueAlgebra.preimage Λ r) := by
  trans f.hom (algebraMap _ _ (IsResidueAlgebra.preimage Λ r))
  · rw [← sub_eq_zero, ← map_sub, ← not_ne_iff,
      ← @isUnit_iff_ne_zero _ (inferInstanceAs (GroupWithZero (ResidueField Λ)))]
    change ¬IsUnit (f.hom.toRingHom _)
    rw [isUnit_map_iff f.hom.toRingHom, ← mem_nonunits_iff, ← mem_maximalIdeal]
    exact IsResidueAlgebra.preimage_spec _ _
  · rw [AlgHom.commutes]; rfl

noncomputable
instance (R : ArtinResAlg Λ) : Unique (R ⟶ residueField) := by
  refine ⟨⟨toResidueField R⟩, fun f ↦ ?_⟩
  ext
  simp [to_residueField_apply]

/-- `𝕜` is terminal in `ArtinResAlg`. -/
noncomputable
def isTerminalResidueField : IsTerminal (residueField (Λ := Λ)) := .ofUnique _

end residueField

noncomputable def iso_of_bijective
    {X Y : ArtinResAlg Λ} (f : X ⟶ Y) (h : Function.Bijective f.hom) : X ≅ Y :=
  ArtinResAlg.ofEquiv (AlgEquiv.ofBijective f.hom h)

@[simp]
lemma iso_of_bijective_hom
    {X Y : ArtinResAlg Λ} (f : X ⟶ Y) (h : Function.Bijective f.hom) :
  (iso_of_bijective f h).hom = f := rfl

lemma isIso_of_bijective {X Y : ArtinResAlg Λ} (f : X ⟶ Y)
    (h : Function.Bijective f.hom) : IsIso f := by
  rw [← iso_of_bijective_hom f h]
  infer_instance

lemma isIso_iff_bijective {X Y : ArtinResAlg Λ} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom :=
  ⟨fun _ ↦ (asIso f).ArtintoAlgEquiv.bijective, fun h ↦ isIso_of_bijective f h⟩

omit [IsLocalHom (algebraMap Λ X)] in
lemma isArtinianNoethrianModule [IsArtinResAlg Λ X] [IsLocalRing Λ] :
    IsNoetherian Λ X ∧ IsArtinian Λ X := by
  rw [← isFiniteLength_iff_isNoetherian_isArtinian, ← Module.length_ne_top_iff,
    ← length_eq Λ X, Module.length_ne_top_iff, ← isArtinianRing_iff_isFiniteLength]
  infer_instance

instance [IsArtinResAlg Λ X] [IsLocalRing Λ] : IsArtinian Λ X :=
  isArtinianNoethrianModule.2

instance [IsArtinResAlg Λ X] [IsLocalRing Λ] : IsNoetherian Λ X :=
  isArtinianNoethrianModule.1

end ArtinResAlg

end Deformation
