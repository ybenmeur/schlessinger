import Schlessinger.Categories.ProArtinResAlg
import Schlessinger.Categories.HasPullbacks
import Schlessinger.Lemmas.SmallExtensions
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Submodule.RestrictScalars

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
   hom : A.1 ⟶ B.1
   comp : F.map hom A.2 = B.2

abbrev inverselimitdiag := ℕᵒᵖ

@[simps]
noncomputable def shape (A : ProArtinResAlg Λ) : Functor inverselimitdiag (ArtinResAlg Λ) where
  obj n := quotient_in_C Λ A n.unop
  map f := transitionmap_in_C Λ A (le_of_op_hom f)
  map_id := by
    intro x
    ext
    simp [AdicCompletion.transitionMapₐ]
    rfl
  map_comp f g := (transitionmap_in_C_comp (Λ:=Λ) A (le_of_op_hom g) (le_of_op_hom f)).symm

/-- object part of the extension of a functor `F` by taking the projective limit of `(F A/m^n)` -/
@[simp]
def CategoryTheory.Functor.completion_obj' (A : ProArtinResAlg Λ) : Type u :=
  limit ((shape A) ⋙ F)

@[simps]
def prolimit_map_nattrans {A B : ProArtinResAlg Λ} (f : A ⟶ B) : shape A ⟶ shape B where
  app n := prolimit_map_in_C f.hom n.unop
  naturality _ _ l := (prolimit_map_in_C_commute f.hom (le_of_op_hom l)).symm

@[simp]
lemma prolimit_map_nattrans_id {A : ProArtinResAlg Λ} : (prolimit_map_nattrans (𝟙 A)) = 𝟙 (shape A) := by
  ext n x
  induction x using Submodule.Quotient.induction_on
  rfl

@[simp]
lemma prolimit_map_nattrans_comp {A B C : ProArtinResAlg Λ} (f : A ⟶ B) (g : B ⟶ C) :
    (prolimit_map_nattrans (f ≫ g)) = (prolimit_map_nattrans f) ≫ (prolimit_map_nattrans g) := by
  ext n x
  induction x using Submodule.Quotient.induction_on
  rfl

/-- map part of the extension of a functor `F` by taking the projective limit of `(F A/m^n)` -/
@[simp]
noncomputable def CategoryTheory.Functor.completion_map' {A B : ProArtinResAlg Λ} (f : A ⟶ B) :
    F.completion_obj' A ⟶ F.completion_obj' B :=
  limMap (whiskerRight (prolimit_map_nattrans f) F)

/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
@[simps]
noncomputable def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u where
  obj := F.completion_obj'
  map := F.completion_map'
  map_id _ := by apply limit.hom_ext; aesop
  map_comp _ _ := by apply limit.hom_ext; aesop

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

structure Procouple.Hom (A B : Procouple F) where
   hom : A.1 ⟶ B.1
   comp : F.completion.map hom A.2 = B.2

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

variable [IsLocalRing Λ]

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

/-! a *hull* is a procouple inducting a smooth natural transformation, which is an isomorphism
of tangent spaces. -/
structure Hull where
  x : Procouple F
  prop : IsSmooth _ _ (nattrans_of F x.2) ∧
    Bijective ((nattrans_of F x.2).app dualNumber_in_C)
