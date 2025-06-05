import Schlessinger.Defs.Completion
import Schlessinger.Defs.IsSmooth
import Schlessinger.Defs.VectorSpace

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ coyoneda.obj (Opposite.op R)

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
  hom : A.1 ⟶ B.1
  comp : F.map hom A.2 = B.2

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

structure Procouple.Hom (A B : Procouple F) where
  hom : A.1 ⟶ B.1
  comp : F.completion.map hom A.2 = B.2

/-- canonical (iso)morphism from `F.completion.obj R` to natural transformations `(hR R) ⟶ F` -/
noncomputable def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app A u := (F.completion.map u ≫ (completion_iso F A).hom) x
  naturality := by
    intro X Y f
    ext u
    simp only [types_comp_apply, coyoneda_obj_map, hR, Functor.comp_map, ObjectProperty.ιOfLE_map,
      Functor.hom_map, unop_id, Category.id_comp, Functor.map_comp]
    have := (natiso_completion F).inv.naturality f
    simpa using congrFun this (F.completion.map u x)

-- TODO : lemma that looks like ∃ n (f : (shape R ≫ F).obj n ⟶ F.obj A),
--    (nattrans_of x).app A u = (limit.π _ n) ≫ f

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
def Prorepresents (x : Procouple F) := IsIso (nattrans_of F x.2)

variable [IsLocalRing Λ] [IsNoetherianRing Λ]

noncomputable abbrev dualNumber_in_C : ArtinResAlg Λ := tsze_C Λ (ResidueField Λ)

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`).
If `F = h_R`, then it is `Hom(R, k[ε])`, which is the usual tangent space of `R`. -/
abbrev tangentSpaceF := F.obj dualNumber_in_C

/-! a *hull* is a procouple inducting a smooth natural transformation, which is an isomorphism
of tangent spaces. -/
structure Hull where
  x : Procouple F
  prop : IsSmooth (nattrans_of F x.2) ∧ Bijective ((nattrans_of F x.2).app dualNumber_in_C)
