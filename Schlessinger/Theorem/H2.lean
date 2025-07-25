import Schlessinger.Defs.Completion
import Schlessinger.Defs.IsSmooth
import Schlessinger.Categories.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

set_option linter.style.header false
-- set_option profiler true

universe u v w


open CategoryTheory IsLocalRing Deformation Function

variable {Λ : Type u} [CommRing Λ]

local notation "tsze" => TrivSqZeroExt
local notation "k" => (ResidueField Λ)

variable (F : ArtinResAlg Λ ⥤ Type u)

variable [IsLocalRing Λ] --[IsNoetherianRing Λ]

noncomputable abbrev dualNumber_C : ArtinResAlg Λ := tsze_C Λ (.of _ k)

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`).
If `F = h_R`, then it is `Hom(R, k[ε])`, which is the usual tangent space of `R`. -/
abbrev tangentSpace := F.obj dualNumber_C

noncomputable section

open FGModuleCat vs

variable (R : Type u) [CommRing R] (r : ℕ)

variable (Λ) in
def finmodule := of R (Fin r → R)
-- def proj (j : Fin r) : finmodule R r ⟶ of R R := ofHom (LinearMap.proj j)
def fintsze := tsze_C Λ (finmodule k r)
def isofinzero : finmodule R 0 ≅ (of _ PUnit) :=
  (LinearEquiv.ofSubsingleton PUnit.{u + 1} (Fin 0 → R)).symm.toFGModuleCatIso
def isterminalfinmodulezero : Limits.IsTerminal (finmodule R 0) := by
  apply Limits.IsTerminal.ofIso _ (isofinzero _).symm
  apply vs.isZero_zero.isTerminal
def isofinonek : finmodule R 1 ≅ .of _ R :=
  (LinearEquiv.funUnique (Fin 1) R R).toFGModuleCatIso
-- lemma isofinonek_prop : (isofinonek _).hom = proj R 1 0 := rfl
def isofinsucc : finmodule R (r + 1) ≅ prod ((.of _ R)) (finmodule R r) :=
  (Fin.consLinearEquiv R fun _ ↦ R).symm.toFGModuleCatIso
-- lemma isofinsucc_hom_fst : (isofinsucc R r).hom ≫ fst _ _ = proj R _ 0 := rfl
-- lemma isofinsucc_hom_snd_proj (j : Fin r) :
--     (isofinsucc R r).hom ≫ snd _ _ ≫ proj R r j = proj R _ j.succ := rfl
-- lemma isofinsucc_inv_proj_zero :
--     (isofinsucc R r).inv ≫ proj R _ 0 = fst _ _ := rfl
-- lemma isofinsucc_inv_proj_succ (j : Fin r) :
--     (isofinsucc R r).inv ≫ proj R _ j.succ = snd _ _ ≫ proj R _ j := rfl
-- #check ModuleCat.productCone
-- not used for now but i should be using the projs when i start talking about products (not binary)
-- TODO: note that some lemmas here are still useless


section product

variable {R} {ι : Type v} [Finite ι] (Z : ι → FGModuleCat.{max v w} R)
namespace vs

open Limits FGModuleCat

@[nolint unusedArguments]
def finrR : Fin r → FGModuleCat R := fun _ ↦ of R R

/-- The product cone induced by the concrete product. -/
def productCone : Fan Z :=
  Fan.mk (of R (∀ i : ι, Z i)) fun i =>
    ofHom (LinearMap.proj i : (∀ i : ι, Z i) →ₗ[R] Z i)

/-- The concrete product cone is limiting. -/
def productConeIsLimit : IsLimit (productCone Z) where
  lift s := ofHom (LinearMap.pi fun j => (s.π.app ⟨j⟩).hom : s.pt →ₗ[R] ∀ i : ι, Z i)
  uniq s m w := by
    ext x
    funext i
    exact DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom (w ⟨i⟩)) x

-- While we could use this to construct a `HasProducts (ModuleCat R)` instance,
-- we already have `HasLimits (ModuleCat R)` in `Algebra.Category.ModuleCat.Limits`.
variable [HasProduct Z]

/-- The categorical product of a family of objects in `ModuleCat`
agrees with the usual module-theoretical product.
-/
noncomputable def piIsoPi : ∏ᶜ Z ≅ FGModuleCat.of R (∀ i, Z i) :=
  limit.isoLimitCone ⟨_, productConeIsLimit Z⟩

-- We now show this isomorphism commutes with the inclusion of the kernel into the source.
@[simp/-, elementwise-/]
theorem piIsoPi_inv_kernel_ι (i : ι) :
    (piIsoPi Z).inv ≫ Pi.π Z i = ofHom (LinearMap.proj i : (∀ i : ι, Z i) →ₗ[R] Z i) :=
  limit.isoLimitCone_inv_π _ _

@[simp/-, elementwise-/]
theorem piIsoPi_hom_ker_subtype (i : ι) :
    (piIsoPi Z).hom ≫ ofHom (LinearMap.proj i : (∀ i : ι, Z i) →ₗ[R] Z i) = Pi.π Z i :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ (limit.isLimit _) (Discrete.mk i)

end vs
end product

end
open Limits

variable [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

def residuefield_in_C : ArtinResAlg Λ := .of Λ (ResidueField Λ)

class H2 : Prop where
  cond : ∀ (A' : ArtinResAlg Λ), PreservesLimit (pair A' (dualNumber_C)) F

variable [H2 F] (r : ℕ) (A' : ArtinResAlg Λ)

section zero

instance : IsIso (prod.fst (X:=F.obj A') (Y:=F.obj (fintsze (Λ:=Λ) 0))) := by
  suffices IsIso (BinaryFan.mk (prod.fst (X:=F.obj A') (Y:=F.obj (fintsze (Λ:=Λ) 0))) prod.snd).fst by
    simpa using this
  rw [← BinaryFan.isLimit_iff_isIso_fst]
  apply Nonempty.intro
  apply prodIsProd
  apply CategoryTheory.Limits.IsTerminal.isTerminalObj
  apply CategoryTheory.Limits.IsTerminal.isTerminalObj tsze_functor
  exact isterminalfinmodulezero k

instance : IsIso (prod.fst (X:=A') (Y:=fintsze (Λ:=Λ) 0)) := by
  suffices IsIso (BinaryFan.mk (prod.fst (X:=A') (Y:=fintsze (Λ:=Λ) 0)) prod.snd).fst by
    simpa using this
  rw [← BinaryFan.isLimit_iff_isIso_fst]
  apply Nonempty.intro
  apply prodIsProd
  apply CategoryTheory.Limits.IsTerminal.isTerminalObj tsze_functor
  exact isterminalfinmodulezero k

omit [H2 F] in
lemma prodcomparisoneqzero : prodComparison F A' (fintsze 0) = F.map prod.fst ≫ inv prod.fst := by
  rw [IsIso.eq_comp_inv, prodComparison_fst]

instance : IsIso (prodComparison F A' (fintsze 0)) := by
  rw [prodcomparisoneqzero]
  infer_instance

end zero

instance : PreservesLimit (pair A' dualNumber_C) F := H2.cond _

instance (A' : ArtinResAlg Λ) : PreservesLimit (pair A' (fintsze 1)) F := by
  apply preservesLimit_of_iso_diagram _ (K₁ := pair A' dualNumber_C)
  apply mapPairIso
  · apply Iso.refl
  · apply tsze_functor.mapIso
    exact (isofinonek _).symm

noncomputable
def goodiso : fintsze (r + 1) ≅ fintsze 1 ⨯ fintsze (Λ:=Λ) r := by
  calc
  _ ≅ tsze_functor.obj (_) := by
    apply tsze_functor.mapIso
    apply isofinsucc
  _ ≅ tsze_functor.obj (vs.prod (finmodule k 1) (finmodule k r)) := by
    apply tsze_functor.mapIso
    apply LinearEquiv.toFGModuleCatIso
    apply LinearEquiv.prodCongr
    refine FGModuleCat.isoToLinearEquiv ?_
    exact (isofinonek _).symm
    exact LinearEquiv.refl k ↑(finmodule k r)
  _ ≅ tsze_functor.obj ((finmodule k 1) ⨯ (finmodule k r)) := by
    apply tsze_functor.mapIso
    apply IsLimit.conePointUniqueUpToIso (vs.cone _ _).isLimit (limit.isLimit _)
  _ ≅ _ := by
    apply PreservesLimitPair.iso tsze_functor

noncomputable
def auxisosucc [∀ A'', PreservesLimit (pair A'' (fintsze r)) F] :
    F.obj (A' ⨯ fintsze (r + 1)) ≅ F.obj (A') ⨯ F.obj (fintsze (r + 1)) := by
  calc
    _ ≅ F.obj (A' ⨯ fintsze 1 ⨯ fintsze r) := by
      apply F.mapIso
      apply prod.mapIso
      exact Iso.refl A'
      exact goodiso r
    _ ≅ F.obj ((A' ⨯ fintsze 1) ⨯ fintsze r) := by
      apply F.mapIso
      apply (prod.associator _ _ _).symm
    _ ≅ F.obj (A' ⨯ fintsze 1) ⨯ F.obj (fintsze r) := by
      exact PreservesLimitPair.iso F (A' ⨯ fintsze 1) (fintsze r)
    _ ≅ (F.obj A' ⨯ F.obj (fintsze 1)) ⨯ F.obj (fintsze r) := by
      apply prod.mapIso
      apply PreservesLimitPair.iso
      exact Iso.refl (F.obj (fintsze r))
    _ ≅ F.obj A' ⨯ (F.obj (fintsze 1) ⨯ F.obj (fintsze r)) := by
      apply prod.associator
    _ ≅ F.obj A' ⨯ (F.obj (fintsze 1 ⨯ fintsze r)) := by
      apply prod.mapIso
      exact Iso.refl (F.obj A')
      exact (PreservesLimitPair.iso F (fintsze 1) (fintsze r)).symm
    _ ≅ _ := by
      apply prod.mapIso
      exact Iso.refl (F.obj A')
      apply F.mapIso
      exact (goodiso r).symm

omit [PreservesLimit (Functor.empty (ArtinResAlg Λ)) F]  in
lemma auxisosucc_eq_prodcomparison [∀ A'', PreservesLimit (pair A'' (fintsze r)) F] :
    (auxisosucc F r A').hom = prodComparison F A' (fintsze _) := by
  apply Limits.prod.hom_ext
  · simp [auxisosucc, ← Functor.map_comp]
  · simp [auxisosucc, ← Functor.map_comp, ← Category.assoc]
    simp [← Functor.map_comp, Category.assoc]
    simp only [← Category.assoc]
    rw [← CategoryTheory.Functor.mapIso_inv, Iso.comp_inv_eq (F.mapIso (goodiso r))]
    simp
    have : IsLimit (F.mapCone (limit.cone (pair (fintsze (Λ:=Λ) 1) (fintsze r)))) := by
      apply Classical.choice (PreservesLimit.preserves (limit.isLimit _))
    apply this.hom_ext
    simp
    intro j
    cases j with
    | mk as => cases as with
    | left => simp
    | right => simp

instance [H2 F] : PreservesLimit (pair A' (fintsze r)) F := by
  induction' r with r hr generalizing A'
  · apply PreservesLimitPair.of_iso_prod_comparison
  · apply PreservesLimitPair.of_iso_prod_comparison (i:=?_)
    rw [← auxisosucc_eq_prodcomparison]
    infer_instance

lemma exists_iso_finmodule (M : FGModuleCat _) : ∃ n, Nonempty (M ≅ finmodule k n) := by
  use Module.finrank k M
  have := nonempty_linearEquiv_of_lift_rank_eq (R:=k) (M:=M) (M':=finmodule k (Module.finrank k M))
    (by simp [finmodule])
  apply Nonempty.intro
  apply LinearEquiv.toFGModuleCatIso
  apply Classical.choice this

instance [H2 F] (M) : PreservesLimit (pair A' (tsze_functor.obj M)) F := by
  let e := Classical.choice (exists_iso_finmodule M).choose_spec
  apply preservesLimit_of_iso_diagram F (K₁ := pair A' (fintsze (exists_iso_finmodule M).choose))
  apply mapPairIso
  · apply Iso.refl A'
  · apply (tsze_functor.mapIso e.symm)


instance [H2 F] (M N) : PreservesLimit (pair M N ⋙ tsze_functor) F :=
  preservesLimit_of_iso_diagram _ (pairComp _ _ _).symm

instance [H2 F] : PreservesLimitsOfShape (Discrete WalkingPair) (tsze_functor ⋙ F) where
  preservesLimit := preservesLimit_of_iso_diagram _ (diagramIsoPair _).symm

-- noncomputable instance [H2 F] : AddCommMonoid (tangentSpace F) := inferInstance

-- noncomputable instance [H2 F] : Module (ResidueField Λ) (tangentSpace F) := inferInstance

-- noncomputable instance [H2 F] : AddCommGroup (tangentSpace F) := inferInstance
