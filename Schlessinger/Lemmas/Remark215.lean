import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.Categories.Products
import Schlessinger.Theorem.Defs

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
  map_one' := by simp only [map_one, inl_one, sub_self, subtype_zero, inr_zero, add_zero]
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
  map_zero' := by simp only [map_zero, inl_zero, sub_self, subtype_zero, inr_zero, add_zero]
  map_add' x y := by
    simp only [map_add, tsze_C, inl_add]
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
  map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero, add_zero]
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

lemma inv2_zero : productlift (𝟙 _ ) (zero_map' _ _) ≫ inv2 p = 𝟙 _ := by
  ext
  simp [inv2]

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
      simp [hom, inv, inv2, hom1, hom2]
      simp [hom2_alghom, I, tsze_C]
  inv_hom_id := by
    apply Limits.BinaryFan.IsLimit.hom_ext (islimitproduct _ _)
    · ext
      simp only [Limits.pair_obj_left, inv, hom, hom1, Category.assoc, productlift_fst,
        ArtinResAlg.hom_comp, AlgHom.coe_comp, Function.comp_apply, Category.id_comp]
      apply fstinC_lift_alghom
    · simp [hom, inv, hom1, hom2, inv1, inv2]
      ext x
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [tsze_C, hom2_alghom]
        rw [← ArtinResAlg.comp_apply, to_residueField_apply]
        rw [trivsqfst]
        erw [← ArtinResAlg.comp_apply]
        rw [to_residueField_apply]
      · simp [tsze_C, hom2_alghom, I]
        refine Subtype.ext ?_
        -- change x.val.1 + x.val.2.2.val - x.val.1 = x.val.2.2.val
        exact add_sub_cancel_left x.val.1 x.val.2.2.val

@[simp]
lemma iso_hom_fst : (iso p).hom ≫ fstinC _ _ = fstinC _ _ := rfl
@[simp]
lemma iso_inv_fst : (iso p).inv ≫ fstinC _ _ = fstinC _ _ := rfl

@[simp]
lemma iso_hom_snd : (iso p).hom ≫ sndinC _ _ = hom2 p := rfl
@[simp]
lemma iso_inv_snd : (iso p).inv ≫ sndinC _ _ = inv2 p := rfl

noncomputable section action

open Limits

variable (F : ArtinResAlg Λ ⥤ Type u) [H2 F] [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

open ZeroObject in
-- TODO: move this
@[simp]
lemma zero_map_F (x : F.obj B) : F.map (zero_map' (I p) _) x = 0 := by
  rw [zero_map']
  simp only [tsze_functor_map, FunctorToTypes.map_comp_apply]
  apply congrArg
  subsingleton

def auxiso1 [H2 F] :
    F.obj (pullbackproduct B (tsze_C Λ (I p))) ≅ F.obj B × F.obj (tsze_C Λ (I p)) := by
  refine ?_ ≪≫ PreservesLimitPair.iso F B (tsze_functor.obj (I p)) ≪≫ ?_
  · apply F.mapIso
    exact (prodiso B (tsze_functor.obj (I p))).symm
  · exact Types.binaryProductIso (F.obj B) (F.obj (tsze_functor.obj (I p)))

@[simp]
lemma auxiso1_hom_fst : (auxiso1 p F).hom ≫ Prod.fst = F.map (fstinC _ _) := by
  simp [auxiso1, ← F.map_comp]
@[simp]
lemma auxiso1_hom_snd : (auxiso1 p F).hom ≫ Prod.snd = F.map (sndinC _ _) := by
  simp [auxiso1, ← F.map_comp]
@[simp]
lemma auxiso1_inv_fst : (auxiso1 p F).inv ≫ F.map (fstinC _ _) = Prod.fst := by
  simp [auxiso1, ← F.map_comp]
@[simp]
lemma auxiso1_inv_snd : (auxiso1 p F).inv ≫ F.map (sndinC _ _) = Prod.snd := by
  simp [auxiso1, ← F.map_comp]

@[simp]
lemma auxiso1_hom_fst_apply (x) : ((auxiso1 p F).hom x).1 = F.map (fstinC _ _) x :=
  congrFun (auxiso1_hom_fst _ _) x
@[simp]
lemma auxiso1_hom_snd_apply (x)  : ((auxiso1 p F).hom x).2 = F.map (sndinC _ _) x :=
  congrFun (auxiso1_hom_snd _ _) x
@[simp]
lemma auxiso1_inv_fst_apply (x)  : F.map (fstinC _ _) ((auxiso1 p F).inv x) = x.1 :=
  congrFun (auxiso1_inv_fst _ _) x
@[simp]
lemma auxiso1_inv_snd_apply (x)  : F.map (sndinC _ _) ((auxiso1 p F).inv x) = x.2 :=
  congrFun (auxiso1_inv_snd _ _) x

def auxmap2 : F.obj (pullbackinC p p) ⟶ Types.PullbackObj (F.map p) (F.map p) :=
  F.map (pullbackiso p p).inv ≫ pullbackComparison F p p ≫
    (Types.pullbackIsoPullback (F.map p) (F.map p)).hom

def action : F.obj B × F.obj (tsze_C Λ (I p)) → Types.PullbackObj (F.map p) (F.map p) :=
  (auxiso1 p F).inv ≫ F.map (iso p).inv ≫ auxmap2 p F

@[simp]
lemma action_fst' : action p F ≫ (Types.pullbackCone _ _).fst = Prod.fst := by
  rw [action, auxiso1, auxmap2]
  have : (Types.pullbackIsoPullback (F.map p) (F.map p)).hom ≫
    (Types.pullbackCone _ _).fst = pullback.fst _ _ := rfl
  simp_all [← F.map_comp]

@[simp]
lemma action_fst (x : F.obj B × F.obj (tsze_C Λ (I p))) : (action p F x).val.1 = x.1 :=
  congrFun (action_fst' p F) x

@[simp]
lemma action_snd' : action p F ≫ (Types.pullbackCone _ _).snd =
    (auxiso1 p F).inv ≫ F.map (inv2 p) := by
  rw [action, auxiso1, auxmap2]
  have : (Types.pullbackIsoPullback (F.map p) (F.map p)).hom ≫
    (Types.pullbackCone _ _).snd = pullback.snd _ _ := rfl
  simp_all only [PullbackCone.mk_π_app, PullbackCone.mk_pt, tsze_functor_obj, Functor.mapIso_symm,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Category.assoc, pullbackComparison_comp_snd,
    Iso.cancel_iso_inv_left, ← F.map_comp]
  simp

@[simp]
lemma action_snd (x : F.obj B × F.obj (tsze_C Λ (I p))) :
    (action p F x).val.2 = F.map (inv2 p) ((auxiso1 p F).inv x) :=
  congrFun (action_snd' p F) x

lemma action_surj [H1 F] : Surjective (action p F) := by
  rw [action, auxmap2]
  apply Surjective.comp
  · apply Surjective.comp
    · apply Surjective.comp
      · apply Surjective.comp
        · apply surjective_of_epi
        · apply H1.cond _  _ ‹_›
      · apply surjective_of_epi
    · apply surjective_of_epi
  · apply surjective_of_epi

lemma action_bij [H4 F] : Bijective (action p F) := by
  rw [action, auxmap2]
  constructor
  · apply injective_of_mono
  · apply surjective_of_epi

variable {F} {G : ArtinResAlg Λ ⥤ Type u} [H2 G] [PreservesLimit.{0} (Functor.empty (ArtinResAlg Λ)) G]
  (η : G ⟶ F)

@[simps]
def app1 : G.obj B × G.obj (tsze_C Λ (I p)) → F.obj B × F.obj (tsze_C Λ (I p)) :=
  fun x ↦ (η.app _ x.1, η.app _ x.2)

omit [H2 F] [PreservesLimit (Functor.empty (ArtinResAlg Λ)) F] [H2 G]
  [PreservesLimit (Functor.empty (ArtinResAlg Λ)) G] in
lemma app1_def (x) : app1 p η x = (η.app _ x.1, η.app _ x.2) := rfl

@[simps]
def app2 : Types.PullbackObj (G.map p) (G.map p) → Types.PullbackObj (F.map p) (F.map p) :=
  fun x ↦ ⟨(η.app _ x.val.1, η.app _ x.val.2), by
    have := (congrFun (η.naturality p) x.val.1).symm
    have := (congrFun (η.naturality p) x.val.2).symm
    simp_all [x.2]⟩

lemma appcomm_aux : app1 p η ≫ (auxiso1 p F).inv = (auxiso1 p G).inv ≫ η.app _ := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp (auxiso1 p G)]
  ext x
  · have := η.naturality (fstinC B.toResidueField (tsze_C Λ (I p)).toResidueField)
    simpa [-NatTrans.naturality] using congrFun this x
  · have := η.naturality (sndinC B.toResidueField (tsze_C Λ (I p)).toResidueField)
    simpa [-NatTrans.naturality] using congrFun this x

lemma appcomm (x) : action p F (app1 p η x) = app2 p η (action p G x) := by
  ext
  · simp
  · have := congrFun (η.naturality (inv2 p)) ((auxiso1 p G).inv x)
    simp at this
    simp [this]
    apply congrArg
    simpa using congrFun (appcomm_aux p η) x

lemma exist_of_surj [H1 F] (h : Surjective (η.app (tsze_C Λ (I p)))) (x1 : G.obj B) (x2 : F.obj B)
    (h12 : (F.map p) (η.app _ x1) = (F.map p) x2) :
    ∃ y : G.obj B, (G.map p) y = (G.map p) x1 ∧  η.app _ y = x2 := by
  obtain ⟨⟨x', σ⟩, hσ⟩ := action_surj p F ⟨(η.app _ x1, x2), h12⟩
  obtain ⟨σ', rfl⟩ := h σ
  use (action p G (x1, σ')).val.2
  constructor
  · rw [← (action p G (x1, σ')).2]
    simp
  · have : x' = η.app B x1 := by
      apply_fun Subtype.val at hσ
      apply_fun Prod.fst at hσ
      simpa using hσ
    rw [this, ← app1_def _ _ (x1, σ'), appcomm] at hσ
    simpa using congr(Prod.snd (Subtype.val $hσ))

lemma action_zero (x : F.obj B) : (action p F (x, 0)).val.2 = x := by
  have := inv2_zero p
  apply_fun (F.map · x) at this
  simp at this
  simp
  convert this
  rw [← (auxiso1 p F).toEquiv.apply_eq_iff_eq]
  ext <;> simp [← FunctorToTypes.map_comp_apply]

end action
