import Schlessinger.Categories.HasPullbacks
import Schlessinger.Categories.Terminal
import Schlessinger.TrivSqZeroExt
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Schlessinger.Mathlib.Algebra.Algebra.Tower
import Schlessinger.Mathlib.Algebra.Module.Commutative
import Schlessinger.Categories.VectorSpace

universe u

namespace Deformation

open CategoryTheory Limits DualNumber IsLocalRing TrivSqZeroExt Deformation ArtinResAlg
-- open scoped Commutative.RightModule

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]
local notation3 "k" => (ResidueField Λ)

section prod
-- variable {Λ} in
-- noncomputable def pullbackproduct (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :=
--   pullbackinC (h.from X) (h.from Y)

-- variable {Λ} in
-- def productcone (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :=
--   BinaryFan.mk (fstinC (h.from X) (h.from Y)) (sndinC (h.from X) (h.from Y))

-- variable {Λ} in
-- noncomputable def islimitproduct (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :
--     IsLimit (productcone X Y Z h) :=
--   isProductOfIsTerminalIsPullback (h.from X) (h.from Y)
--     (fstinC (h.from X) (h.from Y))
--     (sndinC (h.from X) (h.from Y))
--     h
--     (PullbackCone.mkSelfIsLimit (isLimit_pullbackConeinC _ _))

-- variable {Λ} in
-- noncomputable def productlift {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ pullbackproduct X Y Z h :=
--   (islimitproduct _ _ _ _).lift (BinaryFan.mk f g)

-- @[simp]
-- lemma productlift_fst {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) : productlift h f g ≫ (productcone X Y Z h).fst = f := rfl

-- @[simp]
-- lemma productlift_snd {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) : productlift h f g ≫ (productcone X Y Z h).snd = g := rfl

-- @[simp]
-- lemma productlift_fstinC {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) : productlift h f g ≫ fstinC _ _ = f := rfl

-- @[simp]
-- lemma productlift_sndinC {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) : productlift h f g ≫ sndinC _ _ = g := rfl

-- @[simp]
-- lemma productlift_fst_apply {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
--     (productcone X Y Z h).fst.hom ((productlift h f g).hom x) = f.hom x := rfl

-- @[simp]
-- lemma productlift_snd_apply {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
--     (productcone X Y Z h).snd.hom ((productlift h f g).hom x) = g.hom x := rfl

-- @[simp]
-- lemma productlift_fstinC_apply {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
--     (fstinC _ _).hom ((productlift h f g).hom x) = f.hom x := rfl

-- @[simp]
-- lemma productlift_sndinC_apply {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
--     (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
--     (sndinC _ _).hom ((productlift h f g).hom x) = g.hom x := rfl

-- variable {Λ} in
-- noncomputable def prodiso (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :
--     prod X Y ≅ pullbackproduct X Y Z h :=
--   limit.isoLimitCone ⟨_, islimitproduct X Y Z h⟩

variable {Λ} in
noncomputable def pullbackproduct (X Y : ArtinResAlg Λ) :=
  pullbackinC (toResidueField X) (toResidueField Y)

variable {Λ} in
noncomputable def productcone (X Y : ArtinResAlg Λ) :=
  BinaryFan.mk
    (fstinC (toResidueField X) (toResidueField Y))
    (sndinC (toResidueField X) (toResidueField Y))

variable {Λ} in
noncomputable def islimitproduct (X Y : ArtinResAlg Λ) : IsLimit (productcone X Y) :=
  isProductOfIsTerminalIsPullback (toResidueField X) (toResidueField Y)
    (fstinC (toResidueField X) (toResidueField Y))
    (sndinC (toResidueField X) (toResidueField Y))
    isTerminalResidueField
    (PullbackCone.mkSelfIsLimit (isLimit_pullbackConeinC _ _))

variable {Λ} in
noncomputable def productlift {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ pullbackproduct X Y :=
  (islimitproduct _ _).lift (BinaryFan.mk f g)

@[simp]
lemma productlift_fst {W X Y : ArtinResAlg Λ} (f : W ⟶ X) (g : W ⟶ Y) :
    productlift f g ≫ (productcone X Y).fst = f := rfl

@[simp]
lemma productlift_snd {W X Y : ArtinResAlg Λ} (f : W ⟶ X) (g : W ⟶ Y) :
    productlift f g ≫ (productcone X Y).snd = g := rfl

@[simp]
lemma productlift_fstinC {W X Y : ArtinResAlg Λ} (f : W ⟶ X) (g : W ⟶ Y) :
    productlift f g ≫ fstinC _ _ = f := rfl

@[simp]
lemma productlift_sndinC {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) : productlift f g ≫ sndinC _ _ = g := rfl

@[simp]
lemma productcone_fst {X Y : ArtinResAlg Λ} :
    (productcone X Y).fst = fstinC _ _ := rfl

@[simp]
lemma productcone_snd {X Y : ArtinResAlg Λ} :
    (productcone X Y).snd = sndinC _ _ := rfl


@[simp]
lemma productlift_fstinC_apply {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
    ((productlift f g).hom x).val.1 = f.hom x := rfl

@[simp]
lemma productlift_sndinC_apply {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
    ((productlift f g).hom x).val.2 = g.hom x := rfl

variable {Λ} in
noncomputable def prodiso (X Y : ArtinResAlg Λ) :
    prod X Y ≅ pullbackproduct X Y :=
  limit.isoLimitCone ⟨_, islimitproduct X Y⟩

@[simp]
lemma prodiso_hom_fst (X Y : ArtinResAlg Λ) : (prodiso X Y).hom ≫ fstinC _ _ = prod.fst := rfl
@[simp]
lemma prodiso_hom_snd (X Y : ArtinResAlg Λ) : (prodiso X Y).hom ≫ sndinC _ _ = prod.snd := rfl
@[simp]
lemma prodiso_inv_fst (X Y : ArtinResAlg Λ) : (prodiso X Y).inv ≫ prod.fst = fstinC _ _ := by
  rw [Iso.inv_comp_eq]
  rfl
@[simp]
lemma prodiso_inv_snd (X Y : ArtinResAlg Λ) : (prodiso X Y).inv ≫ prod.snd = sndinC _ _ := by
  rw [Iso.inv_comp_eq]
  rfl

variable {Λ} in
lemma product_toResidueField (X Y : ArtinResAlg Λ) :
    fstinC (toResidueField X) (toResidueField Y) ≫ toResidueField X =
    sndinC _ _ ≫ toResidueField Y := Subsingleton.elim _ _

variable {Λ} in
lemma product_residue {X Y : ArtinResAlg Λ} (x : pullbackproduct X Y) :
    (toResidueField X).hom x.val.1 = (toResidueField Y).hom x.val.2 := by
  simpa using congr($(product_toResidueField X Y).hom x)

variable {Λ} in
lemma product_toResidueField1 (X Y : ArtinResAlg Λ) :
    toResidueField (pullbackproduct X Y) =
    fstinC _ _ ≫ toResidueField X := Subsingleton.elim _ _

variable {Λ} in
lemma product_residue1 {X Y : ArtinResAlg Λ} (x : pullbackproduct X Y) :
    (toResidueField _).hom x = (toResidueField X).hom x.val.1 := by
  simpa using congr($(product_toResidueField1 X Y).hom x)

end prod

local notation "tsze" => TrivSqZeroExt
variable (M N : FGModuleCat (ResidueField Λ))
-- variable [AddCommGroup M] [AddCommGroup N]
-- variable [Module (ResidueField Λ) M]
-- variable [Module (ResidueField Λ) N]

section tszebasic

noncomputable scoped instance (priority:=low) : Module Λ M := RestrictScalars.module Λ k M

scoped instance : IsScalarTower Λ k M := RestrictScalars.isScalarTower _ _ _

noncomputable
scoped instance : Module kᵐᵒᵖ M := Commutative.RightModule.instModuleMulOpposite_schlessinger _ _

scoped instance : IsCentralScalar k M := Commutative.RightModule.instIsCentralScalar_schlessinger _ _

-- variable (M' : FGModuleCat (ResidueField Λ))

-- noncomputable scoped instance : Module Λ M' := RestrictScalars.module Λ k M'

-- variable [Module.Finite (ResidueField Λ) M] [Module.Finite (ResidueField Λ) N]

noncomputable def tsze_C : ArtinResAlg Λ := .of Λ (tsze k M)

@[simps!]
noncomputable
def tsze_C_fst : tsze_C Λ M ⟶ residueField := ofHom (fstHom _ _ _)

lemma tsze_C_fst_hom : tsze_C_fst Λ M = toResidueField _ := Subsingleton.elim _ _

@[simps!]
noncomputable
def tsze_C_inl : residueField ⟶ tsze_C Λ M := ofHom ((Algebra.ofId _ _).restrictScalars Λ)

lemma tsze_C_inl_hom (x : k) : (tsze_C_inl Λ M).hom x = inl x := rfl

lemma tsze_fst_eq_residue (x : tsze_C Λ M) : x.fst = (toResidueField _).hom x := by
  simpa using congr($(tsze_C_fst_hom Λ M).hom x)

open TrivSqZeroExt in
lemma lem1' (M N) (f : tsze_C Λ M ⟶ tsze_C Λ N) (x : tsze_C Λ M) : x.fst = (f.hom x).fst := by
  rw [tsze_fst_eq_residue]
  rw [tsze_fst_eq_residue]
  rw [← ArtinResAlg.comp_apply]
  simp only [ArtinResAlg.to_residueField_apply]

open TrivSqZeroExt in
lemma lem1 (M N) (f : tsze_C Λ M ⟶ tsze_C Λ N) (x : k) : x = (f.hom (inl x)).fst := by
  rw [← lem1']
  rfl

open TrivSqZeroExt in
lemma lem2 (M N) (f : tsze_C Λ M ⟶ tsze_C Λ N) (x : k) : 0 = (f.hom (inl x)).snd := by
  rw [← algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
  refine Submodule.Quotient.induction_on _ x fun r ↦ ?_
  rw [Ideal.Quotient.mk_eq_mk, ← residue_def, ← ResidueField.algebraMap_eq]
  rw [algebraMap_smul, map_smul, map_one]
  simp [tsze_C]

open TrivSqZeroExt in
lemma lem3 (M N) (f : tsze_C Λ M ⟶ tsze_C Λ N) (x : M) : 0 = (f.hom (inr x)).fst := by
  rw [← lem1']
  rfl

variable {Λ M N} in
noncomputable def tsze_C_map (f : M →ₗ[k] N) : tsze_C Λ M ⟶ tsze_C Λ N :=
  ArtinResAlg.ofHom ((map f).restrictScalars Λ)

@[simp]
lemma tsze_C_map_apply (f : M →ₗ[k] N) (x : tsze_C Λ M) : (tsze_C_map f).hom x = map f x := rfl

variable {Λ} in
@[simps]
noncomputable def tsze_functor : FGModuleCat k ⥤ ArtinResAlg Λ where
  obj M := tsze_C Λ M
  map f := tsze_C_map f.hom
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [tsze_C_map, tsze_C, map_comp_map]

noncomputable
def fstHom_C : tsze_C Λ M ⟶ ArtinResAlg.of Λ k := ArtinResAlg.ofHom (fstHom Λ k M)

variable {Λ M N} in
lemma hom_comp_fst_eq {A : ArtinResAlg Λ} (f : A ⟶ tsze_C Λ M) (g : A ⟶ tsze_C Λ N) :
    f ≫ fstHom_C Λ M = g ≫ fstHom_C Λ N := by
  apply IsTerminal.hom_ext
  exact isTerminal_residueField_artin

variable {Λ M N} in
lemma fst_eq {A : ArtinResAlg Λ} (f : A ⟶ tsze_C Λ M) (g : A ⟶ tsze_C Λ N) (x : A) :
    (f.hom x).fst = (g.hom x).fst := by
  simpa using congr($(hom_comp_fst_eq f g).hom x)
end tszebasic

@[simp]
noncomputable
def prodfst := FGModuleCat.ofHom (LinearMap.fst k M N)
@[simp]
noncomputable
def prodsnd := FGModuleCat.ofHom (LinearMap.snd k M N)

@[simps!]
noncomputable def tsze_prod_cone : BinaryFan (tsze_C Λ M) (tsze_C Λ N) :=
  BinaryFan.mk (tsze_functor.map (prodfst Λ M N)) (tsze_functor.map (prodsnd Λ M N))

@[simps!]
noncomputable def tsze_prod_lift (s : BinaryFan (tsze_C Λ M) (tsze_C Λ N)) :
    s.pt →ₐ[Λ] tsze k (M × N) where
  toFun x := inlHom _ _ (s.fst.hom x).fst + inrHom _ _ ((s.fst.hom x).snd, (s.snd.hom x).snd)
  map_one' := by simp; rfl
  map_mul' x y := by
    simp only [tsze_C]
    ext
    · simp
    · simp
    · have := fst_eq s.fst s.snd x
      have := fst_eq s.fst s.snd y
      simp_all [tsze_C]
  map_zero' := by simp; rfl
  map_add' x y := by
    ext
    · simp [tsze_C]
    · simp [tsze_C]
    · simp [tsze_C]
  commutes' := by intros; ext <;> simp <;> rfl

noncomputable def tsze_prod_lift_hom (s : BinaryFan (tsze_C Λ M) (tsze_C Λ N)) :
    s.pt ⟶ tsze_C Λ (.of _ (M × N)) := ArtinResAlg.ofHom (tsze_prod_lift Λ M N s)

noncomputable def tsze_prod_limit : IsLimit (tsze_prod_cone Λ M N) := by
  apply BinaryFan.isLimitMk (tsze_prod_lift_hom Λ M N)
  · intro s
    ext x
    simp [tsze_prod_lift_hom, tsze_prod_lift, tsze_C_map, tsze_C]
    ext <;> simp
  · intro s
    ext x
    simp [tsze_prod_lift_hom, tsze_C_map, tsze_C]
    refine ext ?_ ?_
    · simpa using (fst_eq s.fst s.snd x)
    · simp
  · intro s m h1 h2
    ext x
    simp [tsze_C, tsze_prod_lift_hom]
    ext
    · simpa using (fst_eq m s.fst x)
    · simpa using congr(snd (($h1).hom x))
    · simpa using congr(snd (($h2).hom x))

noncomputable
def prodcone_iso : tsze_functor.mapCone (vs.cone M N).cone ≅
    (Cones.postcompose (pairComp M N tsze_functor).inv).obj (tsze_prod_cone Λ M N) where
  hom := {
    hom := by simp only [Functor.mapCone_pt, tsze_functor_obj, Cones.postcompose_obj_pt]; exact 𝟙 _
    w := by aesop_cat
  }
  inv := {
    hom := by simp only [Functor.mapCone_pt, tsze_functor_obj, Cones.postcompose_obj_pt]; exact 𝟙 _
    w := by aesop_cat
  }
  hom_inv_id := rfl
  inv_hom_id := rfl

instance : PreservesLimit (pair M N) tsze_functor := by
  apply preservesLimit_of_preserves_limit_cone (vs.cone M N).isLimit
  apply IsLimit.ofIsoLimit _ (prodcone_iso _ _ _).symm
  apply (IsLimit.postcomposeHomEquiv (pairComp _ _ _).symm _).invFun
  exact tsze_prod_limit Λ M N

instance : PreservesLimitsOfShape (Discrete WalkingPair) (tsze_functor (Λ:=Λ)) where
  preservesLimit := preservesLimit_of_iso_diagram _ (diagramIsoPair _).symm

variable (F : ArtinResAlg Λ ⥤ Type u) [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

-- TODO: move this probably
open ZeroObject in
noncomputable def iso_punit_zero : tsze_C Λ (FGModuleCat.of k PUnit.{u + 1}) ≅ tsze_C Λ 0 := by
  apply tsze_functor.mapIso
  apply IsZero.iso
  exact vs.isZero_zero
  exact isZero_zero (FGModuleCat k)

noncomputable def iso_terminal : tsze_C Λ (FGModuleCat.of k PUnit.{u + 1}) ≅ residueField := by
  apply ArtinResAlg.ofEquiv
  apply AlgEquiv.ofBijective (fstHom _ _ _)
  constructor
  · intro x y hxy
    ext
    · simpa using hxy
    · rfl
  · intro y
    use ⟨y, PUnit.unit⟩
    simp

instance : PreservesLimit (Functor.empty.{0} (FGModuleCat k)) tsze_functor := by
  apply preservesLimit_of_preserves_limit_cone vs.isZero_zero.isTerminal
  apply (isLimitMapConeEmptyConeEquiv _ _).symm _
  exact IsTerminal.ofIso isTerminalResidueField (iso_terminal Λ).symm

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) (tsze_functor (Λ:=Λ)) :=
  preservesLimitsOfShape_pempty_of_preservesTerminal tsze_functor

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) (tsze_functor ⋙ F) :=
  comp_preservesLimitsOfShape _ _

variable [PreservesLimitsOfShape (Discrete WalkingPair) (tsze_functor ⋙ F)]

instance : PreservesFiniteProducts (tsze_functor (Λ:=Λ)) :=
  .of_preserves_binary_and_terminal _

instance : PreservesFiniteProducts (tsze_functor ⋙ F) :=
  .of_preserves_binary_and_terminal _

noncomputable instance : AddCommGroup (F.obj (tsze_C Λ M)) :=
  inferInstanceAs (AddCommGroup ((tsze_functor ⋙ F).obj M))
noncomputable instance : Module k (F.obj (tsze_C Λ M)) :=
  inferInstanceAs (Module k ((tsze_functor ⋙ F).obj M))

open ZeroObject
noncomputable
instance : Unique (F.obj (tsze_C Λ 0)) := inferInstanceAs (Unique ((tsze_functor ⋙ F).obj 0))

variable {Λ} (B : ArtinResAlg Λ)

-- TODO: move this (maybe?)
noncomputable
def zero_map : B ⟶ (tsze_C Λ 0) :=
  (isTerminal_residueField_artin.ofIso ((iso_terminal Λ).symm ≪≫ iso_punit_zero Λ)).from B
noncomputable
def zero_map' : B ⟶ (tsze_C Λ M) := zero_map B ≫ tsze_functor.map (vs.zero_hom 0 M)

@[simp]
lemma zero_map'_apply (x : B) : (zero_map' M B).hom x = ((toResidueField _).hom x, 0) := by
  dsimp only [tsze_C, zero_map', zero_map, FGModuleCat.of_carrier, tsze_functor_map, tsze_C_map,
    ArtinResAlg.hom_comp, AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply]
  ext
  · simp only [fst_map, tsze_fst_eq_residue, fst_mk, tsze_C]
    rw [← ArtinResAlg.comp_apply]
    simp only [to_residueField_apply]
  · simp
    rfl

variable {F} {G : ArtinResAlg Λ ⥤ Type u}
  [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) G]
  [PreservesLimitsOfShape (Discrete WalkingPair) (tsze_functor ⋙ G)]
  (η : G ⟶ F)

lemma nattrans_isLinear (M : FGModuleCat k) : IsLinearMap k (η.app (tsze_C Λ M)) := by
  let ν := tsze_functor.whiskerLeft η
  have := vs.nattrans_eq_linmap ν M
  simp [ν] at this
  rw [this]
  apply LinearMap.isLinear

section maps

local notation3 "kM" => (tsze (ResidueField Λ) M)
local notation3 "prj" => (fstHom Λ (ResidueField Λ) M)
local notation3 "plbk" => pullbackSubalgebra prj prj

-- #min_imports
