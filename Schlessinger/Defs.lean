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

section surjectionprops

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p)

def IsEssential : Prop :=
  ∀ (C : ArtinResAlg Λ) (q : C ⟶ B), Surjective (q ≫ p) → Surjective q

end surjectionprops

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
   hom : A.1 ⟶ B.1
   comp : F.map hom A.2 = B.2

/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u :=
  let a := F
  sorry

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

-- TODO : define this
structure Procouple.Hom (A B : Procouple F) where
   hom : A.1 ⟶ B.1
  --  comp : F.map hom A.2 = B.2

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


structure Hull where
  x : Procouple F
  prop : IsSmooth _ _ (nattrans_of F x.2) ∧
    Bijective ((nattrans_of F x.2).app dualNumber_in_C)
