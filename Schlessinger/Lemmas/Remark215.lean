import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.Categories.Products

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

open Function RingHom IsLocalRing Deformation IsResidueAlgebra TrivSqZeroExt CategoryTheory
  ArtinResAlg

namespace rk215

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p.hom) [IsSmallExtension p]

local instance : Module (ResidueField Λ) (ker p.hom) :=
  (IsSmallExtension.istorsion' p).module

local instance : IsScalarTower Λ (ResidueField Λ) (ker p.hom) :=
  (IsSmallExtension.istorsion' p).isScalarTower

-- @[simp]
lemma residueField_smul (r : Λ) (x : ker p.hom) : residue _ r • x = r • x := rfl

omit [IsLocalRing Λ] in
@[simp]
lemma toResidueField_smul (r : B) (x : ker p.hom) : (preimage Λ r) • x = r • x := by
  rw [← IsScalarTower.algebraMap_smul B]
  symm
  rw [← sub_eq_zero, ← sub_smul]
  exact IsSmallExtension.istorsion p (a:=⟨_, preimage_spec Λ r⟩)

instance : Module.Finite Λ (ker p.hom) := by
  change Module.Finite Λ ↥((ker p.hom).restrictScalars Λ)
  rw [Module.Finite.iff_fg]
  apply IsNoetherian.noetherian

instance : Module.Finite (ResidueField Λ) (ker p.hom) :=
  Module.Finite.of_restrictScalars_finite Λ (ResidueField Λ) _

def I := FGModuleCat.of (ResidueField Λ) (ker p.hom)

def hom1 := fstinC p p

-- variable (Λ) in
-- @[simp]
-- noncomputable def residueΛhom (Y : ArtinResAlg Λ) : Y ⟶ residueField :=
--   (residuehom_artin Λ Y) ≫ (residuefieldiso_artin Λ Y).inv

lemma residueΛeq {C : ArtinResAlg Λ} (f : A ⟶ C) (g : B ⟶ C) :
    fstinC f g ≫ toResidueField A = sndinC f g ≫ toResidueField B := by
  apply Limits.IsTerminal.hom_ext
  exact isTerminal_residueField_artin

omit [IsSmallExtension p] in
lemma mem_kerp (x : pullbackinC p p) : x.val.2 - x.val.1 ∈ ker p.hom := by
  rw [mem_ker, map_sub, sub_eq_zero]
  symm
  apply pullbackprop

@[simp]
lemma subtype_zero (R : Type*) [Ring R] (I : Ideal R) (h) : ⟨0, h⟩ = (0 : I) := rfl

noncomputable def hom2_alghom : pullbackinC p p →ₐ[Λ] tsze_C Λ (I p) where
  toFun x := inl ((toResidueField _).hom x) +
    inr ⟨(sndinC _ _).hom x - (fstinC _ _).hom x, mem_kerp p x⟩
  map_one' := by simp
  map_mul' x y := by
    simp [pullbackinC, tsze_C, fstinC, sndinC]
    ext <;> simp [I]
    ext
    simp
    rw [to_residueField_apply]
    rw [to_residueField_apply]
    -- have := residue_hom _ (fstinC _ _).hom x
    rw [residue_preimage_map _ (fstinC _ _).hom]
    rw [residue_preimage_map _ (sndinC _ _).hom]
    simp only [residueField_smul, toResidueField_smul]
    simp
    ring
  map_zero' := by simp
  map_add' x y := by simp [pullbackinC, tsze_C, fstinC, sndinC]; ext <;> simp [I]; group
  commutes' r := by simp [pullbackinC, tsze_C, fstinC, sndinC]; ext <;> simp [I] <;> rfl

noncomputable def hom2 : pullbackinC p p ⟶ tsze_C Λ (I p) := ofHom (hom2_alghom p)

noncomputable def hom := productlift (hom1 p) (hom2 p)

noncomputable def inv1 : pullbackproduct B (tsze_C Λ (I p)) ⟶ B :=
  (productcone B (tsze_C Λ (I p))).fst

@[simp]
lemma inv1_apply (x : pullbackproduct B (tsze_C Λ (I p))) : (inv1 p).hom x = x.val.1 := rfl

@[simps]
noncomputable def inv2_alghom : pullbackproduct B (tsze_C Λ (I p)) →ₐ[Λ] B where
  toFun x := (fstinC _ _).hom x + (sndHom _ _ ((sndinC _ _).hom x)).val
  map_one' := by simp only [map_one, sndHom_apply, snd_one, ZeroMemClass.coe_zero, add_zero]
  map_mul' x y := by simp only [map_mul, sndHom_apply]; simp only [I, tsze_C, FGModuleCat.of_carrier, pullbackinC, fstinC,
    pullbackSubalgebra_fst_apply, sndinC, pullbackSubalgebra_snd_apply, snd_mul,
    Commutative.RightModule.op_smul, Submodule.coe_add]; sorry
  map_zero' := by simp only [map_zero, sndHom_apply, snd_zero, ZeroMemClass.coe_zero, add_zero]
  map_add' x y := by simp only [map_add, sndHom_apply]; simp only [I, tsze_C, FGModuleCat.of_carrier, pullbackinC, fstinC,
    pullbackSubalgebra_fst_apply, sndinC, pullbackSubalgebra_snd_apply, snd_add, Submodule.coe_add]; abel
  commutes' r := by simp only [sndHom_apply]; simp only [I, tsze_C, FGModuleCat.of_carrier,
    pullbackinC, fstinC, pullbackSubalgebra_fst_apply, sndinC, pullbackSubalgebra_snd_apply]; sorry

noncomputable def inv2 : pullbackproduct B (tsze_C Λ (I p)) ⟶ B :=
  ArtinResAlg.ofHom (inv2_alghom p)

lemma inv12comm : inv1 p ≫ p = inv2 p ≫ p := by
  ext x
  change p.hom x.val.1 = p.hom (x.val.1 + x.val.2.2.val)
  simp
  exact x.val.2.2.2

noncomputable def inv : pullbackproduct B (tsze_C Λ (I p)) ⟶ pullbackinC p p :=
  pullbackinC_lift (Limits.PullbackCone.mk (inv1 p) (inv2 p) (inv12comm p))

lemma trivsqfst_eq :
    ofHom (TrivSqZeroExt.fstHom Λ (ResidueField Λ) (I p)) = toResidueField _ := by
  apply (isTerminal_residueField_artin).hom_ext

lemma trivsqfst (x : tsze_C Λ (I p)) : TrivSqZeroExt.fst x = (toResidueField _).hom x := by
  simpa using congr($(trivsqfst_eq p).hom x)

noncomputable def iso : pullbackinC p p ≅ pullbackproduct B (tsze_C Λ (I p)) where
  hom := hom p
  inv := inv p
  hom_inv_id := by
    apply Limits.PullbackCone.IsLimit.hom_ext (isLimit_pullbackConeinC _ _)
    · ext
      simp only [hom, inv, Category.assoc, ArtinResAlg.hom_comp, AlgHom.coe_comp,
        Function.comp_apply, Category.id_comp]
      simp [pullbackConeinC]
      rfl
    · ext x
      obtain ⟨x, hx⟩ := x
      simp [hom, inv, inv2, hom1, hom2, -fstinC_apply, -sndinC_apply]
      simp [hom2, hom2_alghom, I, tsze_C]
  inv_hom_id := by
    apply Limits.BinaryFan.IsLimit.hom_ext (islimitproduct _ _)
    · ext
      simp only [Limits.pair_obj_left, inv, hom, hom1, Category.assoc, productlift_fst,
        ArtinResAlg.hom_comp, AlgHom.coe_comp, Function.comp_apply, Category.id_comp]
      apply fstinC_lift_alghom
    · simp [hom, inv, hom1, hom2, inv1, inv2]
      ext x
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hom, inv, hom1, hom2, productcone]
        simp [tsze_C, hom2_alghom]
        rw [← ArtinResAlg.comp_apply, to_residueField_apply]
        rw [trivsqfst]
        erw [← ArtinResAlg.comp_apply]
        rw [to_residueField_apply]
      · simp [hom, inv, hom1, hom2, productcone, inv1, inv2]
        simp [tsze_C, hom2_alghom, I]
        refine Subtype.ext ?_
        -- change x.val.1 + x.val.2.2.val - x.val.1 = x.val.2.2.val
        exact add_sub_cancel_left x.val.1 x.val.2.2.val
