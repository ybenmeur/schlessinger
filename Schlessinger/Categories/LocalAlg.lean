/- modified from CommAlg from Toric varieties -/

/-
Copyright (c) 2025 Yaël Dillies, Christian Merten, Michał Mrugała, Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Christian Merten, Michał Mrugała, Andrew Yang
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.CategoryTheory.ChosenFiniteProducts
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Schlessinger.Mathlib.RingTheory.LocalRing.AlgHom.Basic
import Schlessinger.IsResidueAlgebra -- this only gets used for Inhabited

set_option linter.style.header false

/-!
# Category of local commutative algebras over a commutative ring

We introduce the bundled category `LocalAlg` of local commutative algebras over a fixed
commutative ring `R` .
-/

open CategoryTheory

universe v u

variable {R : Type u} [CommRing R]
variable {X : Type v} [CommRing X] [Algebra R X]

variable (R X) in
class IsLocalAlgebra extends IsLocalRing X, IsLocalHom (algebraMap R X)

variable (R) in
/-- The category of R-algebras and their morphisms. -/
structure LocalAlg where
  private mk ::
  /-- The underlying type. -/
  carrier : Type v
  [isRing : CommRing carrier]
  [isAlgebra : Algebra R carrier]
  [isLocalRing : IsLocalRing carrier]
  [isLocalHom : IsLocalHom (algebraMap R carrier)]

attribute [instance] LocalAlg.isRing LocalAlg.isAlgebra LocalAlg.isLocalRing LocalAlg.isLocalHom

initialize_simps_projections LocalAlg (-isRing, -isAlgebra, -isLocalRing, -isLocalHom)

namespace LocalAlg
variable {A B C : LocalAlg.{v} R}

instance : CoeSort (LocalAlg R) (Type v) := ⟨LocalAlg.carrier⟩

attribute [coe] LocalAlg.carrier

variable (R) in
/-- The object in the category of R-algebras associated to a type equipped with the appropriate
typeclasses. This is the preferred way to construct a term of `LocalAlg R`. -/
abbrev of (X : Type v) [CommRing X] [Algebra R X] [IsLocalRing X]
    [IsLocalHom (algebraMap R X)] : LocalAlg.{v} R := ⟨X⟩

variable (R) in
@[simp]
lemma coe_of (X : Type v) [CommRing X] [Algebra R X] [IsLocalRing X] [IsLocalHom (algebraMap R X)] :
    (of R X : Type v) = X := rfl

/-- The type of morphisms in `LocalAlg R`. -/
@[ext]
structure Hom (A B : LocalAlg.{v} R) where
  private mk ::
  /-- The underlying algebra map. -/
  hom' : A →ₐ[R] B
  [isLocalHom : IsLocalHom hom']

attribute [instance] Hom.isLocalHom

instance : Category (LocalAlg.{v} R) where
  Hom A B := Hom A B
  id A := ⟨AlgHom.id R A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

variable (R) in
@[ext]
structure LocalAlgHom (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] where
  hom' : A →ₐ[R] B
  [isLocalHom : IsLocalHom hom']

attribute [instance] LocalAlgHom.isLocalHom

def LocalAlgHom.comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (g : LocalAlgHom R B C) (f : LocalAlgHom R A B) :
    LocalAlgHom R A C := ⟨g.hom'.comp f.hom'⟩

@[simp]
lemma LocalAlgHom.comp_hom' {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (f : LocalAlgHom R A B) (g : LocalAlgHom R B C) :
    (g.comp f).hom' = g.hom'.comp f.hom' := rfl

instance (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] : FunLike (LocalAlgHom R A B) A B where
  coe f := f.hom'
  coe_injective' _ _ h := LocalAlgHom.ext (DFunLike.coe_injective h)

-- not sure about this... it immediately broke things so probably bad
-- @[simp]
lemma LocalAlgHom.apply_eq_hom'_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [IsLocalRing A] [IsLocalRing B] (f : LocalAlgHom R A B) (x : A) :
    f x = f.hom' x := rfl

instance : AlgHomClass (LocalAlgHom R A B) R A B where
  map_mul f := f.hom'.map_mul
  map_one f := f.hom'.map_one
  map_add f := f.hom'.map_add
  map_zero f := f.hom'.map_zero
  commutes f := f.hom'.commutes

instance : ConcreteCategory (LocalAlg.{v} R) (LocalAlgHom R · ·) where
  hom f := ⟨f.hom'⟩
  ofHom f := Hom.mk f.hom'

/-- Turn a morphism in `LocalAlg` back into an `LocalAlgHom`. -/
abbrev Hom.hom {A B : LocalAlg.{v} R} (f : Hom A B) := f.hom'

@[simp]
lemma concretecategory_hom (A B : LocalAlg.{v} R) (f : A ⟶ B) :
    ConcreteCategory.hom f = f.hom := rfl

@[simp]
lemma concretecategory_hom_coe (A B : LocalAlg.{v} R) (f : A ⟶ B) :
    ConcreteCategory.hom f = (f.hom : A → B) := rfl

/-- Typecheck an `AlgHom` as a morphism in `LocalAlg`. -/
abbrev ofHom {A B : Type v} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalHom (algebraMap R A)]
    [IsLocalRing B] [IsLocalHom (algebraMap R B)] (f : A →ₐ[R] B) [IsLocalHom f] :
    of R A ⟶ of R B := ⟨f⟩

-- could remove this
/-- Typecheck an `AlgHom` as a morphism in `LocalAlg`. -/
abbrev ofHom' {A B : Type v} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalHom (algebraMap R A)]
    [IsLocalRing B] [IsLocalHom (algebraMap R B)] (f : A →ₐ[R] B) (h : IsLocalHom f) :
    of R A ⟶ of R B := ⟨f⟩

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
def Hom.Simps.hom (A B : LocalAlg.{v} R) (f : Hom A B) := f.hom

initialize_simps_projections Hom (hom' → hom)

instance (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalHom (algebraMap R A)]
    [IsLocalRing B] [IsLocalHom (algebraMap R B)] : AlgHomClass (LocalAlgHom R A B) R A B where
      map_mul f x y := MulHomClass.map_mul f.hom' x y
      map_one f := map_one f.hom'
      map_add f x y := map_add f.hom' x y
      map_zero f := map_zero f.hom'
      commutes f r := AlgHom.commutes f.hom' r

/-!
The results below duplicate the `ConcreteCategory` simp lemmas, but we can keep them for `dsimp`.
-/

@[simp] lemma hom_id {A : LocalAlg.{v} R} : (𝟙 A : A ⟶ A).hom = AlgHom.id R A := rfl

/- Provided for rewriting. -/
lemma id_apply (A : LocalAlg.{v} R) (a : A) : (𝟙 A : A ⟶ A) a = a := by simp

@[simp] lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/- Provided for rewriting. -/
lemma comp_apply (f : A ⟶ B) (g : B ⟶ C) (a : A) : (f ≫ g) a = g (f a) := by simp

/- Provided for rewriting. -/
lemma hom_comp_apply (f : A ⟶ B) (g : B ⟶ C) (a : A) : (f ≫ g).hom a = g.hom (f.hom a) := by simp

@[ext] lemma hom_ext {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g := Hom.ext hf

@[simp]
lemma hom_ofHom {X Y : Type v} [CommRing X] [Algebra R X] [IsLocalRing X]
    [IsLocalHom (algebraMap R X)] [CommRing Y]
    [Algebra R Y] [IsLocalRing Y] [IsLocalHom (algebraMap R Y)] (f : X →ₐ[R] Y) [IsLocalHom f]
    : (ofHom f).hom = f := rfl

@[simp] lemma ofHom_hom (f : A ⟶ B) : ofHom (Hom.hom f) = f := rfl

@[simp]
lemma ofHom_id {X : Type v} [CommRing X] [Algebra R X] [IsLocalRing X]
    [IsLocalHom (algebraMap R X)] :
    ofHom (AlgHom.id R X) = 𝟙 (of R X) := rfl

@[simp]
lemma ofHom_comp {X Y Z : Type v} [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra R X] [Algebra R Y] [Algebra R Z] [IsLocalRing X] [IsLocalHom (algebraMap R X)]
    [IsLocalRing Y] [IsLocalHom (algebraMap R Y)] [IsLocalRing Z] [IsLocalHom (algebraMap R Z)]
    (f : X →ₐ[R] Y) (g : Y →ₐ[R] Z) [IsLocalHom f] [IsLocalHom g] :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

lemma ofHom_apply {X Y : Type v} [CommRing X] [Algebra R X] [IsLocalRing X]
    [IsLocalHom (algebraMap R X)] [CommRing Y]
    [Algebra R Y] [IsLocalRing Y] [IsLocalHom (algebraMap R Y)]
    (f : X →ₐ[R] Y) [IsLocalHom f] (x : X) : ofHom f x = f x := rfl

@[simp]
lemma inv_hom_apply (e : A ≅ B) (x : A) : e.inv.hom (e.hom.hom x) = x := by simp [← hom_comp_apply]

@[simp]
lemma hom_inv_apply (e : A ≅ B) (x : B) : e.hom.hom (e.inv.hom x) = x := by simp [← hom_comp_apply]

instance [IsLocalRing R] : Inhabited (LocalAlg R) := ⟨of R R⟩

lemma forget_obj (A : LocalAlg.{v} R) : (forget (LocalAlg.{v} R)).obj A = A := rfl

lemma forget_map (f : A ⟶ B) : (forget (LocalAlg.{v} R)).map f = f := rfl

instance {S : LocalAlg.{v} R} : Ring ((forget (LocalAlg R)).obj S) :=
  inferInstanceAs <| Ring S.carrier

instance {S : LocalAlg.{v} R} : Algebra R ((forget (LocalAlg R)).obj S) :=
  inferInstanceAs <| Algebra R S.carrier

instance hasForgetToCommRing : HasForget₂ (LocalAlg.{v} R) CommRingCat.{v} where
  forget₂.obj A := CommRingCat.of A
  forget₂.map f := CommRingCat.ofHom f.hom.toRingHom

instance hasForgetToModule : HasForget₂ (LocalAlg.{v} R) (ModuleCat.{v} R) where
  forget₂.obj M := ModuleCat.of R M
  forget₂.map f := ModuleCat.ofHom f.hom.toLinearMap

@[simp]
lemma forget₂_module_obj (X : LocalAlg.{v} R) :
    (forget₂ (LocalAlg.{v} R) (ModuleCat.{v} R)).obj X = ModuleCat.of R X := rfl

@[simp]
lemma forget₂_module_map {X Y : LocalAlg.{v} R} (f : X ⟶ Y) :
    (forget₂ (LocalAlg.{v} R) (ModuleCat.{v} R)).map f = ModuleCat.ofHom f.hom.toLinearMap := rfl

/-- Forgetting to the underlying type and then building the bundled object returns the original
algebra. -/
@[simps]
def ofSelfIso (M : LocalAlg.{v} R) : LocalAlg.of R M ≅ M where
  hom := 𝟙 M
  inv := 𝟙 M

end LocalAlg

variable {X₁ X₂ : Type v}

/-- Build an isomorphism in the category `LocalAlg R` from a `AlgEquiv` between `Algebra`s. -/
@[simps]
def AlgEquiv.toLocalAlgIso
    {g₁ : CommRing X₁} {g₂ : CommRing X₂} {m₁ : Algebra R X₁} {m₂ : Algebra R X₂}
    [IsLocalRing X₁] [IsLocalRing X₂] [IsLocalHom (algebraMap R X₁)] [IsLocalHom (algebraMap R X₂)]
    (e : X₁ ≃ₐ[R] X₂) : LocalAlg.of R X₁ ≅ LocalAlg.of R X₂ where
  hom := LocalAlg.ofHom (e : X₁ →ₐ[R] X₂)
  inv := LocalAlg.ofHom (e.symm : X₂ →ₐ[R] X₁)

namespace CategoryTheory.Iso

/-- Build a `AlgEquiv` from an isomorphism in the category `LocalAlg R`. -/
@[simps]
def localAlgIsoToAlgEquiv {X Y : LocalAlg R} (i : X ≅ Y) : X ≃ₐ[R] Y where
  __ := i.hom.hom
  toFun := i.hom
  invFun := i.inv
  left_inv x := by simp
  right_inv x := by simp

end CategoryTheory.Iso

/-- Algebra equivalences between `Algebra`s are the same as (isomorphic to) isomorphisms in
`LocalAlg`. -/
@[simps]
def algEquivIsoLocalAlgIso [CommRing X₁] [CommRing X₂] [Algebra R X₁] [Algebra R X₂]
    [IsLocalRing X₁] [IsLocalRing X₂]
    [IsLocalHom (algebraMap R X₁)] [IsLocalHom (algebraMap R X₂)] :
    (X₁ ≃ₐ[R] X₂) ≅ LocalAlg.of R X₁ ≅ LocalAlg.of R X₂ where
  hom e := e.toLocalAlgIso
  inv i := i.localAlgIsoToAlgEquiv

instance LocalAlg.forget_reflects_isos : (forget (LocalAlg.{u} R)).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let i := asIso ((forget (LocalAlg.{u} R)).map f)
    let e : X ≃ₐ[R] Y := { f.hom, i.toEquiv with }
    exact e.toLocalAlgIso.isIso_hom

/-- Build an isomorphism in the category `LocalAlg R` from a bijective morphism. -/
noncomputable def LocalAlg.Hom.iso_of_bijective
    {X Y : LocalAlg R} (f : LocalAlg.Hom X Y) (h : Function.Bijective f.hom) : X ≅ Y :=
  (AlgEquiv.ofBijective f.hom h).toLocalAlgIso

@[simp]
lemma LocalAlg.Hom.iso_of_bijective_hom
    {X Y : LocalAlg R} (f : X ⟶ Y) (h : Function.Bijective f.hom) :
  (f.iso_of_bijective h).hom = f := rfl
