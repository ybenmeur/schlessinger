import Schlessinger.TrivSqZeroExt
import Schlessinger.Categories.ArtinResAlg
import Schlessinger.Categories.HasPullbacks
import Schlessinger.Categories.Terminal
import Mathlib.CategoryTheory.Limits.Types.Shapes

-- TODO : generalize to any functor FGModuleCat ⥤ Type that preserves finite products

universe u

open Deformation DualNumber IsLocalRing TrivSqZeroExt CategoryTheory

variable (Λ M : Type u)
variable [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M]
variable [Module Λ M]
  [Module (ResidueField Λ) M] [Module (ResidueField Λ)ᵐᵒᵖ M] [IsCentralScalar (ResidueField Λ) M]
variable [IsScalarTower Λ (ResidueField Λ) M]

local notation "tsze" => TrivSqZeroExt
local notation3 "k" => (ResidueField Λ)


def tsze_C [Module.Finite Λ M] : ArtinResAlg Λ := .of Λ (tsze (ResidueField Λ) M)

section maps

local notation3 "kM" => (tsze (ResidueField Λ) M)
local notation3 "prj" => (fstHom Λ (ResidueField Λ) M)
local notation3 "plbk" => pullbackSubalgebra prj prj

-- this should not be needed here but need IsLocalHom refactor...
instance : IsLocalHom prj where
  map_nonunit x hx := by simp_all [isUnit_iff_isUnit_fst]

@[simps]
def add_alghom : plbk →ₐ[Λ] kM where
  toFun x := ⟨x.val.1.fst, x.val.1.snd + x.val.2.snd⟩
  map_one' := by
    simp_all only [OneMemClass.coe_one, Prod.fst_one, fst_one, snd_one, Prod.snd_one, add_zero]
    rfl
  map_mul' x y := by
    ext <;> simp only [MulMemClass.coe_mul, Prod.fst_mul, fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, Prod.snd_mul, snd_mk, fst_mk, smul_add]
    have := pullbackprop prj prj x
    have := pullbackprop prj prj y
    simp_all only [fstHom_apply]
    module
  map_zero' := by aesop
  map_add' x y := by
    ext <;>
      simp only [AddMemClass.coe_add, Prod.fst_add, fst_add, snd_add, Prod.snd_add, fst_mk, snd_mk]
    have := pullbackprop prj prj x
    have := pullbackprop prj prj y
    simp_all only [fstHom_apply]
    module
  commutes' := by
    intro r
    simp_all only [SubalgebraClass.coe_algebraMap, Prod.algebraMap_apply]
    ext : 1
    · simp_all only [fst_mk]
    · simp_all only [snd_mk, add_eq_left]
      rfl

instance : IsLocalHom (add_alghom Λ M) where
  map_nonunit a ha := by simp_all [isUnit_iff_isUnit_fst, isunit_iff_fst_pullback]

def add_hom_localg := LocalAlg.ofHom (add_alghom Λ M)

@[simps!]
noncomputable def smul_alghom (a : k) : kM →ₐ[Λ] kM := by
  apply TrivSqZeroExt.lift (inlAlgHom Λ _ _) (inrHom k M ∘ₗ (DistribMulAction.toLinearMap Λ M a))
  all_goals aesop

instance (a : k) : IsLocalHom (smul_alghom Λ M a) where
  map_nonunit x hx := by simp_all [isUnit_iff_isUnit_fst]

noncomputable def smul_hom_localg (a : k) := LocalAlg.ofHom (smul_alghom Λ M a)

variable [Module.Finite Λ M]

def prhom : tsze_C Λ M ⟶ (ArtinResAlg.of Λ k) := LocalAlg.ofHom (fstHom Λ (ResidueField Λ) M)

local notation3 "plbkC" => pullbackinC (prhom Λ M) (prhom Λ M)

def add_hom : plbkC ⟶ tsze_C Λ M := add_hom_localg Λ M

noncomputable def smul_hom (a : k) : tsze_C Λ M ⟶ tsze_C Λ M := smul_hom_localg Λ M a

def zero_hom_localalg := LocalAlg.ofHom (inlAlgHom Λ k M)

def zero_hom : ArtinResAlg.of Λ k ⟶ tsze_C Λ M := LocalAlg.ofHom (inlAlgHom Λ k M)

-- maybe generalize?
@[simps]
def tszepunit_iso [Unique M] : tsze (ResidueField Λ) M ≃ₐ[Λ] (ResidueField Λ) where
  toFun x := x.1
  invFun x := ⟨x, default⟩
  left_inv x := by ext; rfl; subsingleton
  right_inv x := rfl
  map_mul' := by aesop
  map_add' := by aesop
  commutes' := by aesop

def tszeCpunit_iso [Unique M] : tsze_C Λ M ≅ ArtinResAlg.of Λ k :=
  ObjectProperty.isoMk _ (tszepunit_iso Λ _).toLocalAlgIso

def zero_hom' : tsze_C Λ PUnit ⟶ tsze_C Λ M := (tszeCpunit_iso Λ _).hom ≫ (zero_hom _ _)

@[simp]
lemma zero_hom'_apply (x : tsze_C Λ PUnit) : zero_hom' Λ M x = ⟨x.1, 0⟩ := rfl

end maps

open CategoryTheory Limits

-- local notation3 "k[" V "]" => (tsze (ResidueField Λ) V)
-- local notation3 "prj" V => (fstHom Λ (ResidueField Λ) V)
-- local notation3 "plbk" V => pullbackSubalgebra (prj V) (prj V)

variable (F : ArtinResAlg Λ ⥤ Type u)

class lotsofthings (M : Type u) where
  [i1 : AddCommGroup M]
  [i2 : Module Λ M]
  [i5 : Module k M]
  [i6 : Module kᵐᵒᵖ M]
  [i7 : IsCentralScalar k M]
  [i8 : IsScalarTower Λ k M]
  [i9 : Module.Finite Λ M]

attribute [instance 100] lotsofthings.i1 lotsofthings.i2
  lotsofthings.i5 lotsofthings.i6 lotsofthings.i7 lotsofthings.i8 lotsofthings.i9

variable {Λ}

class lemcondition : Prop where
  plbkcomm : ∀ (V W : Type u) [lotsofthings Λ V] [lotsofthings Λ W],
    PreservesLimit (cospan (prhom Λ V) (prhom Λ W)) F
    -- was IsIso (pullbackComparison F (prhom Λ V) (prhom Λ W))

attribute [instance] lemcondition.plbkcomm

variable [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

@[simps]
def pullbackisoprodofunique {X Y Z : Type u} (f : X ⟶ Z)
    (g : Y ⟶ Z) [Unique Z] : Types.PullbackObj f g ≅ X × Y where
  hom x := x
  inv x := ⟨x, by subsingleton⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

noncomputable def isterminalobjresiduefield : IsTerminal (F.obj (ArtinResAlg.of Λ k)) :=
  (IsTerminal.isTerminalObj _ _ (isTerminal_residueField_artin Λ))

noncomputable instance uniqueobjresiduefield : Unique (F.obj (ArtinResAlg.of Λ k)) :=
  Types.isTerminalEquivUnique _ (isterminalobjresiduefield _)

noncomputable def isterminalobjresiduefield' (Y : ArtinResAlg Λ) :
    IsTerminal (F.obj (ArtinResAlg.of Λ (ResidueField Y))) :=
  (IsTerminal.isTerminalObj _ _ (isTerminal_residueField_artin' Λ Y))

noncomputable instance uniqueobjresiduefield' (Y : ArtinResAlg Λ) :
    Unique (F.obj (ArtinResAlg.of Λ (ResidueField Y))) :=
  Types.isTerminalEquivUnique _ (isterminalobjresiduefield' _ _)

noncomputable def isterminalobjtsze [Unique M] :
    IsTerminal (F.obj (tsze_C Λ M)) :=
  (IsTerminal.ofIso (isterminalobjresiduefield F) (F.mapIso (tszeCpunit_iso Λ _).symm))

noncomputable instance uniqueobjtsze [Unique M] :
    Unique (F.obj (tsze_C Λ M)) :=
  Types.isTerminalEquivUnique _ (isterminalobjtsze _ _)

noncomputable def plbkisoproduct (V W : Type u) [lotsofthings Λ V] [lotsofthings Λ W] :
    pullback (F.map (prhom Λ V)) (F.map (prhom Λ W)) ≅ F.obj (tsze_C Λ V) × F.obj (tsze_C Λ W) :=
  (Types.pullbackIsoPullback _ _).trans
  (pullbackisoprodofunique (F.map (prhom Λ V)) (F.map (prhom Λ W)))

-- note : maybe some lemmas first on the different conditions
-- such as maybe a folder ArtinFunctor

variable [lemcondition F]

variable {F} in
noncomputable def FplbkIsoProd
    {V W : Type u} [lotsofthings Λ V] [lotsofthings Λ W] :
    F.obj (pullbackinC (prhom Λ V) (prhom Λ W)) ≅ F.obj (tsze_C Λ V) × F.obj (tsze_C Λ W) :=
  (F.mapIso (pullbackiso _ _)).symm.trans ((asIso (pullbackComparison F (prhom Λ V) (prhom Λ W))).trans
    (plbkisoproduct _ _ _))

noncomputable instance (V : Type u) [lotsofthings Λ V] : Zero (F.obj (tsze_C Λ V)) where
  zero := F.map (zero_hom' _ _) default

omit [lemcondition F] in
lemma zero_def (V : Type u) [lotsofthings Λ V] :
    (0 : F.obj (tsze_C Λ V)) = F.map (zero_hom' _ _) default := rfl

noncomputable instance (V : Type u) [lotsofthings Λ V] : Add (F.obj (tsze_C Λ V)) where
  add x y := F.map (add_hom _ _) (FplbkIsoProd.inv ⟨x, y⟩)

lemma add_def (V : Type u) [lotsofthings Λ V] (x y : F.obj (tsze_C Λ V)) :
    x + y = F.map (add_hom _ _) (FplbkIsoProd.inv ⟨x, y⟩) := rfl

noncomputable instance (V : Type u) [lotsofthings Λ V] : SMul k (F.obj (tsze_C Λ V)) where
  smul a x := F.map (smul_hom _ _ a) x

omit [PreservesLimit (Functor.empty (ArtinResAlg Λ)) F] [lemcondition F] in
lemma smul_def (V : Type u) [lotsofthings Λ V] (a : k) (x : F.obj (tsze_C Λ V)) :
    a • x = F.map (smul_hom _ _ a) x := rfl

noncomputable instance (V : Type u) [lotsofthings Λ V] :
    AddCommMonoid (F.obj (tsze_C Λ V)) where
  add_assoc := by simp [zero_def, add_def, smul_def]; sorry
  zero_add := by simp [zero_def, add_def, smul_def]; sorry
  add_zero := by simp [zero_def, add_def, smul_def]; sorry
  nsmul := nsmulRec
  add_comm := by simp [zero_def, add_def, smul_def]; sorry

noncomputable instance (V : Type u) [lotsofthings Λ V] :
    Module k (F.obj (tsze_C Λ V)) where
  one_smul := by simp [zero_def, add_def, smul_def]; sorry
  mul_smul := by simp [zero_def, add_def, smul_def]; sorry
  smul_zero := by simp [zero_def, add_def, smul_def]; sorry
  smul_add := by simp [zero_def, add_def, smul_def]; sorry
  add_smul := by simp [zero_def, add_def, smul_def]; sorry
  zero_smul := by simp [zero_def, add_def, smul_def]; sorry

-- all these sorries are shown by showing morphism equalities

variable (G : ArtinResAlg Λ ⥤ Type u)
  [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) G] [lemcondition G]
  (η : F ⟶ G)

/-- the components of a natural transformations on `TrivSqZeroExt`s are linear. -/
@[simps]
def linearNatTrans (V : Type u) [lotsofthings Λ V] : F.obj (tsze_C Λ V) →ₗ[k] G.obj (tsze_C Λ V) where
  toFun := η.app _
  map_add' := sorry
  map_smul' := sorry
