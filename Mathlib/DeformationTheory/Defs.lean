import Mathlib.DeformationTheory.ProCategory
import Mathlib.DeformationTheory.HasPullbacks
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Submodule.RestrictScalars

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] -- [IsNoetherianRing Λ]

section cotangentSpace

variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
@[simps]
def Denom [isProArtinResAlg Λ X] : Submodule Λ (maximalIdeal X) where
  carrier := setOf fun x ↦ x.1 ∈ maximalIdeal X ^ 2 ⊔ Ideal.map (algebraMap Λ X) (maximalIdeal Λ)
  add_mem' := by
    intro a b a_1 a_2
    simp_all only [Set.mem_setOf_eq, Submodule.coe_add]
    apply Submodule.add_mem <;> trivial
  zero_mem' := by
    simp_all only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, Submodule.zero_mem]
  smul_mem' := by
    intro c x h
    simp_all only [Set.mem_setOf_eq, SetLike.val_smul_of_tower]
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ h

def ZariskiCotangentSpace [isProArtinResAlg Λ X] :=
  (maximalIdeal X) ⧸ Denom Λ X

end cotangentSpace

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p)

structure isSmallExtension : Prop where
  principal : Submodule.IsPrincipal <| RingHom.ker p.hom
  nonZero : RingHom.ker p.hom ≠ 0
  small : maximalIdeal Λ • (RingHom.ker p.hom).restrictScalars Λ = 0

lemma issmall_iff : maximalIdeal Λ • (RingHom.ker p.hom).restrictScalars Λ = 0 ↔
    ∀ (m : maximalIdeal Λ) (x : RingHom.ker p.hom), m • x = 0 := by
  constructor <;> intro h
  · intro m x
    ext
    change m • x.1 ∈ (0 : Submodule Λ B)
    rw [← h]
    apply Submodule.smul_mem_smul m.2
    exact Submodule.coe_mem x
  · rw [Submodule.zero_eq_bot, ← le_bot_iff, Submodule.smul_le]
    intro m hm x hx
    simp_all only [Subtype.forall, SetLike.mk_smul_of_tower_mk,
      Submodule.mk_eq_zero, Submodule.restrictScalars_mem, Submodule.mem_bot]
    exact h m hm x hx

def isEssential : Prop :=
  ∀ (C : ArtinResAlg Λ) (q : C ⟶ B), Surjective (q ≫ p) → Surjective q

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev couple := Σ A, F.obj A

structure couplemorphism (A B : couple F) where
   hom : A.1 ⟶ B.1
   comp : F.map hom A.2 = B.2

/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u :=
  let a := F
  sorry

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev procouple := Σ R, F.completion.obj R

/-- TODO : canonical isomorphism from Fhat to natural transformation `hR → F` -/
def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app := sorry
  naturality := sorry

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
def prorepresents (x : procouple F) := IsIso (nattrans_of F x.2)


-- smooth
variable (G : ArtinResAlg Λ ⥤ Type u) (η : F ⟶ G)

variable {F G} in
/-- The maps involved in the definition of smooth natural transformation. -/
noncomputable abbrev smooth_def_maps {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    F.obj B ⟶ pullback (η.app A) (G.map f) :=
  pullback.lift (F.map f) (η.app B) (η.naturality f)

/-- a natural transformation `F ⟹ G` is smooth if for any surjective `B ⟶ A` in `ArtinResidueAlg`
the induced morphism `F B ⟶ F A ⨯_G(A) G B` is surjective -/
def smooth := ∀ (A B : ArtinResAlg Λ) (f : B ⟶ A), Surjective f → Surjective (smooth_def_maps η f)
---- TODO: enough for f small extensions

-- TODO: show surjective

-- TODO: show this for any trivsqrext
instance : IsLocalAlgebra Λ (DualNumber (ResidueField Λ)) := sorry

---- temp noncomputable
noncomputable def dualNumber_in_C : ArtinResAlg Λ where
  obj := .of _ (DualNumber (ResidueField Λ))
  property := sorry

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`). -/
def tangentspaceF := F.obj dualNumber_in_C


def hull (x : procouple F) := smooth _ _ (nattrans_of F x.2) ∧
  Bijective ((nattrans_of F x.2).app dualNumber_in_C)
