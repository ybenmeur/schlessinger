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
lemma productlift_fst_apply {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
    (productcone X Y).fst.hom ((productlift f g).hom x) = f.hom x := rfl

@[simp]
lemma productlift_snd_apply {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
    (productcone X Y).snd.hom ((productlift f g).hom x) = g.hom x := rfl

@[simp]
lemma productlift_fstinC_apply {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
    (fstinC _ _).hom ((productlift f g).hom x) = f.hom x := rfl

@[simp]
lemma productlift_sndinC_apply {W X Y : ArtinResAlg Λ}
    (f : W ⟶ X) (g : W ⟶ Y) (x : W) :
    (sndinC _ _).hom ((productlift f g).hom x) = g.hom x := rfl

variable {Λ} in
noncomputable def prodiso (X Y : ArtinResAlg Λ) :
    prod X Y ≅ pullbackproduct X Y :=
  limit.isoLimitCone ⟨_, islimitproduct X Y⟩

local notation "tsze" => TrivSqZeroExt
variable (M N : FGModuleCat (ResidueField Λ))
-- variable [AddCommGroup M] [AddCommGroup N]
-- variable [Module (ResidueField Λ) M]
-- variable [Module (ResidueField Λ) N]

noncomputable scoped instance (priority:=low) : Module Λ M := RestrictScalars.module Λ k M

scoped instance : IsScalarTower Λ k M := RestrictScalars.isScalarTower _ _ _

scoped instance : Module kᵐᵒᵖ M := Commutative.RightModule.instModuleMulOpposite_schlessinger _ _

scoped instance : IsCentralScalar k M := Commutative.RightModule.instIsCentralScalar_schlessinger _ _

-- variable (M' : FGModuleCat (ResidueField Λ))

-- noncomputable scoped instance : Module Λ M' := RestrictScalars.module Λ k M'

-- variable [Module.Finite (ResidueField Λ) M] [Module.Finite (ResidueField Λ) N]

noncomputable def tsze_C : ArtinResAlg Λ := .of Λ (tsze k M)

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

@[simp]
def prodfst := FGModuleCat.ofHom (LinearMap.fst k M N)
@[simp]
def prodsnd := FGModuleCat.ofHom (LinearMap.snd k M N)

@[simps!]
noncomputable def tsze_prod_cone : BinaryFan (tsze_C Λ M) (tsze_C Λ N) :=
  BinaryFan.mk (tsze_functor.map (prodfst Λ M N)) (tsze_functor.map (prodsnd Λ M N))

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

@[simps!]
noncomputable def tsze_prod_lift (s : BinaryFan (tsze_C Λ M) (tsze_C Λ N)) :
    s.pt →ₐ[Λ] tsze k (M × N) where
  toFun x := inlHom _ _ (s.fst.hom x).fst + inrHom _ _ ((s.fst.hom x).snd, (s.snd.hom x).snd)
  map_one' := by simp
  map_mul' x y := by
    simp only [tsze_C]
    ext
    · simp
    · simp
    · have := fst_eq s.fst s.snd x
      have := fst_eq s.fst s.snd y
      simp_all [tsze_C]
  map_zero' := by simp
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
    simp [tsze_prod_lift_hom, tsze_prod_lift, tsze_C_map, tsze_C, map_comp_map]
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

variable (F : ArtinResAlg Λ ⥤ Type u) [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) (tsze_functor (Λ:=Λ)) := sorry

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
  CategoryTheory.Limits.preservesLimitsOfShape_pempty_of_preservesTerminal _

instance : PreservesLimitsOfShape (Discrete.{0} PEmpty) (tsze_functor ⋙ F) :=
  comp_preservesLimitsOfShape _ _

variable [PreservesLimitsOfShape (Discrete WalkingPair) (tsze_functor ⋙ F)]

instance : PreservesFiniteProducts (tsze_functor ⋙ F) :=
  CategoryTheory.Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal _

noncomputable instance : AddCommMonoid (F.obj (tsze_C Λ M)) :=
  inferInstanceAs (AddCommMonoid ((tsze_functor ⋙ F).obj M))
noncomputable instance : Module k (F.obj (tsze_C Λ M)) :=
  inferInstanceAs (Module k ((tsze_functor ⋙ F).obj M))

section maps

local notation3 "kM" => (tsze (ResidueField Λ) M)
local notation3 "prj" => (fstHom Λ (ResidueField Λ) M)
local notation3 "plbk" => pullbackSubalgebra prj prj

-- #min_imports
