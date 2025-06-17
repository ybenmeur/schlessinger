import Schlessinger.Categories.HasPullbacks
import Schlessinger.Categories.Terminal
import Schlessinger.TrivSqZeroExt
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Schlessinger.Mathlib.Algebra.Algebra.Tower

universe u


open CategoryTheory Limits DualNumber IsLocalRing TrivSqZeroExt
-- open scoped RightActions

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]
local notation3 "k" => (ResidueField Λ)

instance : HasBinaryProducts (ArtinResAlg.{u, u} Λ) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks _

variable {Λ} in
noncomputable def pullbackproduct (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :=
  pullbackinC (h.from X) (h.from Y)

variable {Λ} in
def productcone (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :=
  BinaryFan.mk (fstinC (h.from X) (h.from Y)) (sndinC (h.from X) (h.from Y))

variable {Λ} in
noncomputable def islimitproduct (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) :
    IsLimit (productcone X Y Z h) :=
  isProductOfIsTerminalIsPullback (h.from X) (h.from Y)
    (fstinC (h.from X) (h.from Y))
    (sndinC (h.from X) (h.from Y))
    h
    (PullbackCone.mkSelfIsLimit (isLimit_pullbackConeinC _ _))

variable {Λ} in
noncomputable def productlift {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
    (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ pullbackproduct X Y Z h := LocalAlg.ofHom
    (lift_alghom (PullbackCone.mk f g (h.hom_ext _ _)))

@[simp]
lemma productlift_fst {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
    (f : W ⟶ X) (g : W ⟶ Y) : productlift h f g ≫ (productcone X Y Z h).fst = f := rfl

@[simp]
lemma productlift_snd {W X Y Z : ArtinResAlg Λ} (h : IsTerminal Z)
    (f : W ⟶ X) (g : W ⟶ Y) : productlift h f g ≫ (productcone X Y Z h).snd = g := rfl

variable {Λ} in
noncomputable def prodiso (X Y Z : ArtinResAlg Λ) (h : IsTerminal Z) : prod X Y ≅ pullbackproduct X Y Z h := by
  apply limit.isoLimitCone ⟨_, islimitproduct X Y Z h⟩

local notation "tsze" => TrivSqZeroExt
variable (M N : Type u)
variable [AddCommGroup M] [AddCommGroup N]
variable [Module (ResidueField Λ) M]
variable [Module (ResidueField Λ) N]

local instance (priority:=900) [Module Λ M] : Module Λᵐᵒᵖ M where
  smul a x := a.unop • x
  one_smul := one_smul _
  mul_smul a b := mul_comm a b ▸ mul_smul _ _
  smul_zero _ := smul_zero _
  smul_add _ := smul_add _
  add_smul _ _ := add_smul _ _
  zero_smul := zero_smul _

local instance [Module Λ M] : IsCentralScalar Λ M where
  op_smul_eq_smul _ _ := rfl

noncomputable local instance (priority:=low) : Module Λ M := RestrictScalars.module Λ k M

local instance : IsScalarTower Λ k M := RestrictScalars.isScalarTower _ _ _

variable [Module.Finite (ResidueField Λ) M] [Module.Finite (ResidueField Λ) N]

noncomputable def tsze_C : ArtinResAlg Λ := .of Λ (tsze k M)

variable {Λ M N} in
noncomputable def tsze_C_map (f : M →ₗ[k] N) : tsze_C Λ M ⟶ tsze_C Λ N :=
  LocalAlg.ofHom ((map f).restrictScalars Λ)

@[simp]
lemma tsze_C_map_apply (f : M →ₗ[k] N) (x : tsze_C Λ M) : (tsze_C_map f).hom x = map f x := rfl

@[simps]
noncomputable def tsze_functor : FGModuleCat k ⥤ ArtinResAlg Λ where
  obj M := tsze_C Λ M
  map f := tsze_C_map f.hom
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [tsze_C_map, tsze_C, map_comp_map]

@[simps!]
noncomputable def tsze_prod_cone : BinaryFan (tsze_C Λ M) (tsze_C Λ N) :=
  BinaryFan.mk (tsze_C_map (LinearMap.fst k M N)) (tsze_C_map (LinearMap.snd k M N))

def fstHom_C : tsze_C Λ M ⟶ ArtinResAlg.of Λ k := LocalAlg.ofHom (fstHom Λ k M)

variable {Λ M N} in
lemma hom_comp_fst_eq {A : ArtinResAlg Λ} (f : A ⟶ tsze_C Λ M) (g : A ⟶ tsze_C Λ N) :
    f ≫ fstHom_C Λ M = g ≫ fstHom_C Λ N := by
  apply IsTerminal.hom_ext
  exact isTerminal_residueField_artin Λ

variable {Λ M N} in
lemma fst_eq {A : ArtinResAlg Λ} (f : A ⟶ tsze_C Λ M) (g : A ⟶ tsze_C Λ N) (x : A) :
    (f x).fst = (g x).fst := by
  simpa using congr($(hom_comp_fst_eq f g) x)

@[simps!]
noncomputable def tsze_prod_lift (s : BinaryFan (tsze_C Λ M) (tsze_C Λ N)) :
    s.pt →ₐ[Λ] tsze k (M × N) where
  toFun x := inlHom _ _ (s.fst x).fst + inrHom _ _ ((s.fst x).snd, (s.snd x).snd)
  map_one' := by simp
  map_mul' x y := by
    ext
    · simp only [Functor.const_obj_obj, pair_obj_left, concreteHom, map_mul, inlHom_apply,
      pair_obj_right, inrHom_apply, fst_add, fst_inl, fst_inr, add_zero, fst_mul]
      simp only [tsze_C, BinaryFan.π_app_left, fst_mul]
    · simp [tsze_C]
    · simp [tsze_C]
      have := fst_eq s.fst s.snd
      simp [tsze_C] at this
      rw [this x, this y]
  map_zero' := by simp
  map_add' := by intros; ext <;> simp [tsze_C]
  commutes' := by intros; ext <;> simp [tsze_C] <;> (rw [AlgHomClass.map_algebraMap]; rfl)

noncomputable def tsze_prod_lift_hom (s : BinaryFan (tsze_C Λ M) (tsze_C Λ N)) :
    s.pt ⟶ tsze_C Λ (M × N) := LocalAlg.ofHom (tsze_prod_lift Λ M N s)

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
    · simpa using congr(snd ($h1 x))
    · simpa using congr(snd ($h2 x))

section maps

local notation3 "kM" => (tsze (ResidueField Λ) M)
local notation3 "prj" => (fstHom Λ (ResidueField Λ) M)
local notation3 "plbk" => pullbackSubalgebra prj prj
