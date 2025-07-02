import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.Categories.Products

-- set_option profiler true

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

open Function RingHom IsLocalRing Deformation IsResidueAlgebra TrivSqZeroExt CategoryTheory
  ArtinResAlg

namespace rk215

variable {A B C : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p.hom) [IsSmallExtension p]

local instance : Module (ResidueField Λ) (ker p.hom) :=
  (IsSmallExtension.istorsion' p).module

local instance : IsScalarTower Λ (ResidueField Λ) (ker p.hom) :=
  (IsSmallExtension.istorsion' p).isScalarTower

-- @[simp]
lemma residueField_smul (r : Λ) (x : ker p.hom) : residue _ r • x = r • x := rfl

omit [IsLocalRing Λ] in
@[simp]
lemma preimage_smul (r : B) (x : ker p.hom) : (preimage Λ r) • x = r • x := by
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

lemma residue_pullback_eq (f : A ⟶ C) (g : B ⟶ C) :
    fstinC f g ≫ toResidueField A = sndinC f g ≫ toResidueField B := by
  apply Limits.IsTerminal.hom_ext
  exact isTerminal_residueField_artin

lemma residue_pullback_eq_apply (f : A ⟶ C) (g : B ⟶ C) (x : pullbackinC f g) :
    A.toResidueField.hom x.val.1 = B.toResidueField.hom x.val.2 := by
  simpa using congr($(residue_pullback_eq f g).hom x)

lemma residueΛeq (f : A ⟶ C) (g : B ⟶ C) :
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
  map_one' := by simp only [map_one, inl_one, sndinC_apply, OneMemClass.coe_one, Prod.snd_one,
    fstinC_apply, Prod.fst_one, sub_self, subtype_zero, inr_zero, add_zero]
  map_mul' x y := by
    simp only [map_mul, sndinC_apply, fstinC_apply, tsze_C, to_residueField_apply]
    simp only [residueField]
    simp only [inl_mul]
    ext
    · simp only [I, FGModuleCat.of_carrier, fst_add, fst_inl, fst_inr, add_zero, fst_mul]
    simp only [I, FGModuleCat.of_carrier, snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add,
      fst_inl, fst_inr, add_zero, Commutative.RightModule.op_smul]
    ext
    simp only [smul_zero, add_zero, zero_add, Submodule.coe_add]
    rw [residue_preimage_map _ (fstinC _ _).hom]
    rw [residue_preimage_map _ (sndinC _ _).hom]
    simp only [residueField_smul, preimage_smul]
    simp only [fstinC_apply, SetLike.mk_smul_mk, smul_eq_mul, sndinC_apply]
    ring
  map_zero' := by simp only [map_zero, inl_zero, sndinC_apply, ZeroMemClass.coe_zero, Prod.snd_zero,
    fstinC_apply, Prod.fst_zero, sub_self, subtype_zero, inr_zero, add_zero]
  map_add' x y := by
    simp only [map_add, tsze_C, inl_add, inr_add]
    ext
    · simp only [sndinC_apply, fstinC_apply, fst_add, fst_inl, fst_inr, add_zero]
    · simp only [I, FGModuleCat.of_carrier, sndinC_apply, fstinC_apply, snd_add, snd_inl, add_zero,
      snd_inr, zero_add, AddMemClass.mk_add_mk, Subtype.mk.injEq]
      group
  commutes' r := by
    simp only [tsze_C, AlgHom.commutes, sub_self, subtype_zero, inr_zero, add_zero]
    ext
    · rfl
    · rfl

noncomputable def hom2 : pullbackinC p p ⟶ tsze_C Λ (I p) := ofHom (hom2_alghom p)

noncomputable def hom := productlift (hom1 p) (hom2 p)

noncomputable def inv1 : pullbackproduct B (tsze_C Λ (I p)) ⟶ B :=
  (productcone B (tsze_C Λ (I p))).fst

@[simp]
lemma inv1_apply (x : pullbackproduct B (tsze_C Λ (I p))) : (inv1 p).hom x = x.val.1 := rfl

lemma _root_.Module.IsTorsionBySet.zero_of_mem (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Set R) (h : Module.IsTorsionBySet R M s) (r : R) (x : M) (hr : r ∈ s) : r • x = 0 :=
  h (a:=⟨r, hr⟩)


@[simps]
noncomputable def inv2_alghom : pullbackproduct B (tsze_C Λ (I p)) →ₐ[Λ] B where
  toFun x := (fstinC _ _).hom x + (sndHom _ _ ((sndinC _ _).hom x)).val
  map_one' := by simp only [map_one, sndHom_apply, snd_one, ZeroMemClass.coe_zero, add_zero]
  map_mul' x y := by
    simp only [map_mul]
    simp only [fstinC_apply, sndinC_apply, sndHom_apply]
    simp only [tsze_C, snd_mul, op_smul_eq_smul]
    simp only [tsze_fst_eq_residue, ← product_residue]
    simp only [to_residueField_apply, residueField_smul, preimage_smul, I, FGModuleCat.of_carrier]
    simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul]
    ring_nf
    simp only [left_eq_add]
    suffices y.val.2.snd.val * x.val.2.snd.val ∈ maximalIdeal B * ker p.hom by
      rw [IsSmallExtension.small] at this
      exact this
    apply Ideal.mul_mem_mul
    · apply IsLocalRing.le_maximalIdeal (ker_ne_top p.hom)
      apply Submodule.coe_mem
    · apply Submodule.coe_mem
  map_zero' := by simp only [map_zero, sndHom_apply, snd_zero, ZeroMemClass.coe_zero, add_zero]
  map_add' x y := by
    simp only [map_add, sndHom_apply, fstinC_apply, sndinC_apply]
    simp only [tsze_C, I, FGModuleCat.of_carrier, Submodule.coe_add]
    abel
  commutes' r := by
    simp only [sndHom_apply, fstinC_apply, sndinC_apply]
    simp only [I, tsze_C, FGModuleCat.of_carrier, pullbackproduct, pullbackinC,
      SubalgebraClass.coe_algebraMap, Prod.algebraMap_apply, add_eq_left, ZeroMemClass.coe_eq_zero]
    simp only [algebraMap_eq_inl', ResidueField.algebraMap_eq, snd_inl]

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
