import Mathlib.DeformationTheory.Categories
import Mathlib.Algebra.DualNumber

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]

-- TODO
-- fiber product (pullback) (exists in the categories)
-- tangent space
-- derivations?
-- small extension
-- essential
-- artin functors?
-- couple / pro couple
-- h_R  (hom functors)
-- smooth (nattrans)
-- hull
-- pro representable

-- def zariskicotangentspace (A : ProArtinResidueAlg Λ) :=
--   let m := maximalIdeal A
--   let μ := maximalIdeal Λ
--   m ⧸ (m ^ 2 + (Ideal.span (μ • (⊤ : Submodule Λ A))))


variable {A B : ArtinResidueAlg Λ} (p : B ⟶ A) (h : Surjective p)

structure isSmallExtension : Prop where
  principal : Submodule.IsPrincipal <| RingHom.ker p.hom
  nonZero : RingHom.ker p.hom ≠ 0
  small : ∀ (m : maximalIdeal Λ) (x : RingHom.ker p.hom), m • x = 0

def isEssential : Prop :=
  ∀ (C : ArtinResidueAlg Λ) (q : C ⟶ B), Surjective (q ≫ p) → Surjective q

instance : HasPullbacks (ArtinResidueAlg Λ) where
  has_limit := sorry

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResidueAlg Λ) : ArtinResidueAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResidueAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
structure couple where
  obj : ArtinResidueAlg Λ
  elem : F.obj obj

structure couplemorphism (A B : couple F) where
   hom : A.obj ⟶ B.obj
   comp : F.map hom A.elem = B.elem

-- TODO
-- extend F to ProArtinResidueAlg
-- TODO : procouple, with inverse .. see `(A/m^n)` as a cocone ℕ ⥤ C,
-- take the limit of the image by F
-- Alternatively: replace ProArtinResidueAlg by the formal category of proj limits of C (?)

/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
def CategoryTheory.Functor.completion : ProArtinResidueAlg Λ ⥤ Type u :=
  let a := F
  sorry

/-- a couple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
structure procouple where
 obj : ProArtinResidueAlg Λ
 elem : F.completion.obj obj

-- TODO : canonical isomorphism from Fhat to natural transformation `hR → F`
def nattrans_of {R : ProArtinResidueAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app := sorry
  naturality := sorry
-- somehow?

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
def prorepresents (x : procouple F) := IsIso (nattrans_of F x.elem)


-- smooth
variable (G : ArtinResidueAlg Λ ⥤ Type u) (η : F ⟶ G)

---- TODO : define the map correctly
variable {F G} in
def somemap {A B : ArtinResidueAlg Λ} (f : B ⟶ A) :
    F.obj B ⟶ pullback (η.app A) (G.map f) := sorry

/-- a natural transformation `F ⟹ G` is smooth if for any surjective `B ⟶ A` in `ArtinResidueAlg`
the induced morphism `F B ⟶ F A ⨯_G(A) G B` is surjective -/
def smooth := ∀ (A B : ArtinResidueAlg Λ) (f : B ⟶ A), Surjective f → Surjective (somemap η f)
---- enough for f small extensions


instance : IsLocalRing (DualNumber (ResidueField Λ)) := sorry

---- temp noncomputable
noncomputable def dualNumber_in_C : ArtinResidueAlg Λ where
  obj := .of _ (DualNumber (ResidueField Λ))
  property := sorry

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`). -/
def tangentspaceF := F.obj dualNumber_in_C


---- universe moment? had to force `F` to go into some universe
---- it makes sense to me that the universes of codomain `F` and codomain `hR` need to be the same
---- what i dont get is that it shouldnt be `u` (type of `Λ`) it should be the type of `Hom`s
---- maybe i should force it or maybe there is a better way
---- apparently its because of dualnumber which has the univers of residuefield which has the
---- universe of Λ

---- Further note: here the definition of `t_R` comes from the functor `hR`
---- `t_R` can be defined in many ways (it is the space of `Λ`-derivations of `R` in `k`, and also
---- the dual of the Zariski cotangent space, and also `Hom(R,k[ε])`)
/-- a procouple `(R, r)` for a functor `F` is a *hull* if the morphism `hR ⟶ F` induced
by `r` is smooth and the induced map `t_R ⟶ t_F` of tangent spaces is bijective -/
def hull (x : procouple F) := smooth _ _ (nattrans_of F x.elem) ∧
  Bijective ((nattrans_of F x.elem).app dualNumber_in_C)
