import Schlessinger.Categories.ArtinResAlg
import Schlessinger.Categories.Prolimit
import Schlessinger.Mathlib.RingTheory.Ideal.Quotient.Operations
import Schlessinger.Mathlib.RingTheory.LocalRing.AlgHom.Basic

universe u

open CategoryTheory Function Limits IsLocalRing

namespace Deformation

variable (Λ : Type u) [CommRing Λ]

-- /-- A local proartinian algebra is a topological ring that is local and proartinian,
-- and that the induced map on the residue fields is bijective. -/
-- class IsLocalProartinianAlgebra
--     (R : Type u) [CommRing R] [TopologicalSpace R] [Algebra Λ R] : Prop extends
--   IsTopologicalRing R, IsLocalRing R, IsProartinian R,
--   IsLocalHom (algebraMap Λ R), IsResidueAlgebra Λ R

variable (X : Type u) [CommRing X] [Algebra Λ X]

class IsProArtinResAlg : Prop extends IsLocalRing X, IsNoetherianRing X, IsComplete X,
  IsResidueAlgebra Λ X, IsLocalHom (algebraMap Λ X)


/-- The category of local proartinian algebras over `Λ` with fixed residue field `𝕜`. -/
structure ProArtinResAlg where
  /-- Underlying set of a `ProArtinResAlg` -/
  carrier : Type u
  /-- ring structure of a `ProArtinResAlg` -/
  [commRing : CommRing carrier]
  /-- algebra structure of a `ProArtinResAlg` -/
  [algebra : Algebra Λ carrier]
  /-- local + Artinian + ResidueAlgebra + LocalHom -/
  [isProArtinResAlg : IsProArtinResAlg Λ carrier]

local notation3:max "𝓒^" Λ => ProArtinResAlg Λ

namespace ProArtinResAlg

attribute [instance] commRing algebra isProArtinResAlg

initialize_simps_projections ProArtinResAlg (-commRing, -algebra)

instance : CoeSort (ProArtinResAlg Λ) (Type u) := ⟨carrier⟩

attribute [coe] ProArtinResAlg.carrier

/-- Make a `ProArtinResAlg` from an unbundled algebra. -/
abbrev of (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsNoetherianRing X]
    [IsComplete X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)] :
    ProArtinResAlg Λ := {
  carrier := X
  isProArtinResAlg := ⟨⟩ }

lemma coe_of (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsNoetherianRing X]
    [IsComplete X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)] :
    of Λ X = X := rfl

variable {Λ} in
/-- The type of morphisms in `ProArtinResAlg Λ`. -/
@[ext]
structure Hom (A B : ProArtinResAlg Λ) where
  /-- The underlying algebra map. -/
  hom : A →ₐ[Λ] B
  [isLocal : IsLocalHom hom]

attribute [instance] Hom.isLocal

instance : Category (ProArtinResAlg Λ) where
  Hom A B := Hom A B
  id A := ⟨AlgHom.id Λ A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

-- instance (A B : ProArtinResAlg Λ) (f : A ⟶ B) : IsLocalHom f.hom := by
--   convert isLocalHom_of_isContinuous_of_isProartinian f.hom.toRingHom f.hom.cont
--   exact ⟨fun ⟨H⟩ ↦ ⟨H⟩, fun ⟨H⟩ ↦ ⟨H⟩⟩

variable {Λ} in
/-- Typecheck an `ContinuousAlgHom` as a morphism in `ProArtinResAlg`. -/
abbrev ofHom {A B : Type u}
    [CommRing A] [Algebra Λ A] [IsLocalRing A] [IsNoetherianRing A]
    [IsComplete A] [IsResidueAlgebra Λ A] [IsLocalHom (algebraMap Λ A)]
    [CommRing B] [Algebra Λ B] [IsLocalRing B] [IsNoetherianRing B]
    [IsComplete B] [IsResidueAlgebra Λ B] [IsLocalHom (algebraMap Λ B)]
    (f : A →ₐ[Λ] B) [h : IsLocalHom f] :
    of Λ A ⟶ of Λ B := ⟨f⟩

variable {Λ}

variable {X Y Z : Type u}
  [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsNoetherianRing X]
    [IsComplete X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)]
  [CommRing Y] [Algebra Λ Y] [IsLocalRing Y] [IsNoetherianRing Y]
    [IsComplete Y] [IsResidueAlgebra Λ Y] [IsLocalHom (algebraMap Λ Y)]
  [CommRing Z] [Algebra Λ Z] [IsLocalRing Z] [IsNoetherianRing Z]
    [IsComplete Z] [IsResidueAlgebra Λ Z] [IsLocalHom (algebraMap Λ Z)]

variable {A B C : ProArtinResAlg Λ}

@[simp]
lemma hom_id : (𝟙 A :).hom = AlgHom.id Λ A := rfl

lemma id_apply (x) : (𝟙 A :).hom x = x := rfl

@[simp]
lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma comp_apply (f : A ⟶ B) (g : B ⟶ C) (x) : (f ≫ g).hom x = g.hom (f.hom x) := rfl

@[ext]
lemma hom_ext {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

lemma hom_ofHom (f : X →ₐ[Λ] Y) [IsLocalHom f] : (ofHom f).hom = f := rfl

@[simp]
lemma ofHom_hom (f : A ⟶ B) : ofHom (Hom.hom f) = f := rfl

@[simp]
lemma ofHom_id : ofHom (AlgHom.id Λ X) = 𝟙 (of Λ X) := rfl

@[simp]
lemma ofHom_comp (f : X →ₐ[Λ] Y) [IsLocalHom f] (g : Y →ₐ[Λ] Z) [IsLocalHom g] :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Build an isomorphism in the category `ProArtinResAlg R` from a
  `ContinuousAlgEquiv` between `Algebra`s. -/
@[simps]
def ofEquiv (e : X ≃ₐ[Λ] Y) : of Λ X ≅ of Λ Y where
  hom := ofHom (e : X →ₐ[Λ] Y)
  inv := ofHom (e.symm : Y →ₐ[Λ] X)

/-- Build a `AlgEquiv` from an isomorphism in the category `ProArtinResAlg R`. -/
def _root_.CategoryTheory.Iso.ProArtinIsotoAlgEquiv (i : A ≅ B) : A ≃ₐ[Λ] B where
  __ := i.hom.hom
  invFun := i.inv.hom
  left_inv _ := by simp [← hom_comp, ← comp_apply]
  right_inv _ := by simp [← hom_comp, ← comp_apply]

-- section self

-- variable [IsLocalRing Λ] [IsNoetherianRing Λ]

-- -- /-- `Λ` as a proartinian local algebra. -/
-- -- def self : 𝓒 Λ where
-- --   carrier := Λ
-- --   isProArtinResAlg := sorry

-- -- /-- The structure map of a proartinian local algebra as a morphism in the category. -/
-- -- def fromSelf (R : ProArtinResAlg Λ) : self ⟶ R where
-- --   hom := Algebra.ofId _ _

-- -- instance (R : ProArtinResAlg Λ) : Unique (self ⟶ R) := by
-- --   refine ⟨⟨fromSelf R⟩, fun f ↦ ?_⟩
-- --   ext : 1
-- --   apply ContinuousAlgHom.coe_inj.mp
-- --   ext

-- -- /-- `Λ` is initial in `ProArtinResAlg`. -/
-- -- def isInitialSelf : IsInitial (self (Λ := Λ)) := .ofUnique _

-- end self

section residueField

variable [IsLocalRing Λ]

/-- The residue field `𝕜` as a proartinian local algebra. -/
def residueField : 𝓒^ Λ := .of Λ (ResidueField Λ)

noncomputable
instance : Field (residueField (Λ := Λ)) := inferInstanceAs (Field (ResidueField Λ))

/-- The quotient map of a `ProArtinResAlg` to the residue field. -/
noncomputable
def toResidueField (R : ProArtinResAlg Λ) : R ⟶ residueField where
  hom := (IsResidueAlgebra.algEquiv Λ R).symm.toAlgHom.comp (IsScalarTower.toAlgHom Λ R _)
  isLocal :=  by
    apply @AlgHom.isLocalHom_comp _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    · infer_instance
    · apply AlgHom.isLocalHom_of_isLocalHom_toRingHom (h:=?_)
      simp
      infer_instance

lemma toResidueField_surjective (R : ProArtinResAlg Λ) :
    Function.Surjective (toResidueField R).hom :=
  (IsResidueAlgebra.algEquiv Λ R).symm.surjective.comp Ideal.Quotient.mk_surjective

lemma ker_toResidueField (R : ProArtinResAlg Λ) :
    RingHom.ker (toResidueField R).hom = maximalIdeal R :=
  (RingHom.ker_comp_of_injective _ (f := (IsResidueAlgebra.algEquiv Λ R).symm.toRingHom)
    (IsResidueAlgebra.algEquiv Λ R).symm.injective).trans Ideal.mk_ker

lemma to_residueField_apply {R : 𝓒^ Λ} (f : R ⟶ residueField) (r : R.carrier) :
    f.hom r = residue _ (IsResidueAlgebra.preimage Λ r) := by
  trans f.hom (algebraMap _ _ (IsResidueAlgebra.preimage Λ r))
  · rw [← sub_eq_zero, ← map_sub, ← not_ne_iff,
      ← @isUnit_iff_ne_zero _ (inferInstanceAs (GroupWithZero (ResidueField Λ)))]
    change ¬IsUnit (f.hom.toRingHom _)
    rw [isUnit_map_iff f.hom.toRingHom, ← mem_nonunits_iff, ← mem_maximalIdeal]
    exact IsResidueAlgebra.preimage_spec _ _
  · rw [AlgHom.commutes]; rfl

noncomputable
instance (R : ProArtinResAlg Λ) : Unique (R ⟶ residueField) := by
  refine ⟨⟨toResidueField R⟩, fun f ↦ ?_⟩
  ext
  simp [to_residueField_apply]

/-- `𝕜` is terminal in `ProArtinResAlg`. -/
noncomputable
def isTerminalResidueField : IsTerminal (residueField (Λ := Λ)) := .ofUnique _

end residueField

noncomputable def iso_of_bijective
    {X Y : ProArtinResAlg Λ} (f : X ⟶ Y) (h : Function.Bijective f.hom) : X ≅ Y :=
  ProArtinResAlg.ofEquiv (AlgEquiv.ofBijective f.hom h)

@[simp]
lemma iso_of_bijective_hom
    {X Y : ProArtinResAlg Λ} (f : X ⟶ Y) (h : Function.Bijective f.hom) :
  (iso_of_bijective f h).hom = f := rfl

lemma isIso_of_bijective {X Y : ProArtinResAlg Λ} (f : X ⟶ Y)
    (h : Function.Bijective f.hom) : IsIso f := by
  rw [← iso_of_bijective_hom f h]
  infer_instance

lemma isIso_iff_bijective {X Y : ProArtinResAlg Λ} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom :=
  ⟨fun _ ↦ (asIso f).ProArtinIsotoAlgEquiv.bijective, fun h ↦ isIso_of_bijective f h⟩

end ProArtinResAlg

lemma inclusion : IsArtinResAlg Λ X → IsProArtinResAlg Λ X := by tauto

variable {Λ} in
@[simps]
def inclusionFunctor : (ArtinResAlg Λ) ⥤ (ProArtinResAlg Λ) where
  obj X := .of Λ X
  map f := ⟨f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Deformation


section tempthings

open Deformation

variable (Λ X : Type u) [CommRing Λ] [CommRing X] [Algebra Λ X] [IsLocalRing X]
  [IsNoetherianRing X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)]

variable {Λ}

instance (n) : Nontrivial (X ⧸ (prolimit.denom X (n + 1))) := by
  rw [prolimit.denom]
  apply Submodule.Quotient.nontrivial_of_lt_top
  simp [pow_add]
  apply lt_of_le_of_lt
  apply Ideal.mul_le_left
  rw [lt_top_iff_ne_top]
  apply Ideal.IsMaximal.ne_top
  exact maximalIdeal.isMaximal X

lemma comap_maxideal_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) [IsLocalHom f] :
    Ideal.comap f (maximalIdeal S) = maximalIdeal R := by
  apply ((local_hom_TFAE (f : R →+* S)).out 0 4).mp
  infer_instance

lemma map_maxideal_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (h : Function.Surjective f)
    [IsLocalHom f] : maximalIdeal S = Ideal.map f (maximalIdeal R) := by
  rw [← comap_maxideal_general f, Ideal.map_comap_of_surjective _ h]

lemma comap_maxideal_pow_le_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) [IsLocalHom f] (n : ℕ) :
    (maximalIdeal R) ^ n ≤ ((maximalIdeal S) ^ n).comap f := by
  apply le_trans _ (Ideal.le_comap_pow f n)
  apply pow_left_mono
  rw [comap_maxideal_general]

lemma map_maxideal_pow_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (h : Function.Surjective f)
    [IsLocalHom f] (n : ℕ) : maximalIdeal S ^ n = Ideal.map f (maximalIdeal R ^ n) := by
  rw [map_maxideal_general f h, Ideal.map_pow]

variable {X} in
class QuotInC (J : Ideal X) where
  lt_top : J < ⊤
  maxideal_le' : ∃ n, maximalIdeal X ^ n ≤ J

instance (J : Ideal X) [QuotInC J] : Nontrivial (X ⧸ J) := by
  apply Submodule.Quotient.nontrivial_of_lt_top
  exact QuotInC.lt_top

structure QuotCIdeal where
  ideal : Ideal X
  quotinc : QuotInC ideal

attribute [instance] QuotCIdeal.quotinc

variable {X} in
def QuotInC.maxideal_le (J : Ideal X) [QuotInC J] : ∃ n, maximalIdeal X ^ n ≤ J :=
  QuotInC.maxideal_le'

variable {X} in
instance is_artinian_of_exists (J : Ideal X) [QuotInC J] : IsArtinianRing (X ⧸ J) := by
  apply isArtinian_of_noetherian_nilpotent
  obtain ⟨n, hn⟩ := QuotInC.maxideal_le J
  use n
  rw [← bot_eq_zero, eq_bot_iff]
  rw [map_maxideal_pow_general (Ideal.Quotient.mk J) (Ideal.Quotient.mk_surjective),
    ← (Ideal.map_mk_eq_bot_of_le (le_refl _))]
  apply Ideal.map_mono hn

omit [IsNoetherianRing X] in
variable {X} in
lemma QuotInC.of_nontrivial (J : Ideal X) [Nontrivial (X ⧸ J)]
    (h : ∃ n, maximalIdeal X ^ n ≤ J) : QuotInC J where
  lt_top := (IsResidueAlgebra.Ideal.neq_top_of_nontrivial_quotient _).lt_top
  maxideal_le' := h

instance (n) : QuotInC (prolimit.denom X (n + 1)) :=
  QuotInC.of_nontrivial _ (by use (n + 1); simp [prolimit.denom])

-- for n=0 we dont get a localring...
variable (Λ) in
/-- note: since we are in a category of local rings, `quotient_in_C Λ X n`
is defined to be `$X ⧸ (𝔪 X) ^ (n + 1)` -/
@[simp]
def quotient_in_C (n : ℕ) : ArtinResAlg Λ := .of Λ (X ⧸ (prolimit.denom X (n + 1)))

variable (Λ) {X} in
/-- `X ⧸ J` as an `ArtinResAlg` -/
@[simp]
def quot_C (J : Ideal X) [QuotInC J] : ArtinResAlg Λ := .of Λ (X ⧸ J)

@[simp]
noncomputable def transitionmap {n m} (hmn : m ≤ n) :
    X ⧸ (prolimit.denom X n) →ₐ[X] X ⧸ (prolimit.denom X m) :=
  AdicCompletion.transitionMapₐ (maximalIdeal X) hmn

variable {X} in
@[simp]
noncomputable def transitionmap' {I J : Ideal X} (h : I ≤ J) :
    X ⧸ I →ₐ[X] X ⧸ J := Ideal.Quotient.factorₐ X h

variable (Λ) in
@[simp]
noncomputable def transitionmap_lambda {n m} (hmn : m ≤ n) :
    X ⧸ (prolimit.denom X n) →ₐ[Λ] X ⧸ (prolimit.denom X m) :=
  (transitionmap X hmn).restrictScalars Λ

variable (Λ) {X} in
@[simp]
noncomputable def transitionmap'_lambda {I J : Ideal X} (h : I ≤ J) :
    X ⧸ I →ₐ[Λ] X ⧸ J := (transitionmap' h).restrictScalars Λ

instance {n m} (hmn : m ≤ n) : IsLocalHom (transitionmap_lambda Λ X (Nat.succ_le_succ hmn)) := by
  refine AlgHom.isLocalHom_of_isLocalHom_toRingHom (h := ?_)
  apply IsLocalHom.of_surjective
  apply Submodule.factor_surjective
  apply Submodule.smul_mono_left
  apply Ideal.pow_le_pow_right
  exact Nat.succ_le_succ hmn

instance {I J : Ideal X} [QuotInC I] [QuotInC J] (h : I ≤ J) :
    IsLocalHom (transitionmap'_lambda Λ h) := by
  refine AlgHom.isLocalHom_of_isLocalHom_toRingHom (h := ?_)
  apply IsLocalHom.of_surjective
  apply Submodule.factor_surjective h

variable (Λ) in
@[simp]
noncomputable def transitionmap_in_C {n m} (hmn : m ≤ n) :
    (quotient_in_C Λ X n) ⟶ (quotient_in_C Λ X m) :=
  ArtinResAlg.ofHom (transitionmap_lambda Λ X (Nat.succ_le_succ hmn))

variable (Λ) {X} in
@[simp]
noncomputable def transitionmap_C {I J : Ideal X} [QuotInC I] [QuotInC J] (h : I ≤ J) :
    (quot_C Λ I) ⟶ (quot_C Λ J) :=
  ArtinResAlg.ofHom (transitionmap'_lambda Λ h)

@[simp]
lemma transitionmap_C_self (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsNoetherianRing X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)] {I : Ideal X}
    [QuotInC I] : transitionmap_C Λ (le_refl I) = 𝟙 _ := by ext; simp [Ideal.Quotient.factorₐ]

lemma transitionmap_in_C_comp {n m l} (hlm : l ≤ m) (hmn : m ≤ n) :
    transitionmap_in_C Λ X hmn ≫ transitionmap_in_C Λ X hlm =
    transitionmap_in_C Λ X (hlm.trans hmn) := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  rfl

lemma transitionmap_C_comp {I J K: Ideal X} [QuotInC I] [QuotInC J] [QuotInC K]
    (hij : I ≤ J) (hjk : J ≤ K) :
    transitionmap_C Λ hij ≫ transitionmap_C Λ hjk =
    transitionmap_C Λ (hij.trans hjk) := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  rfl

variable (Y : Type u) [CommRing Y] [Algebra Λ Y] [IsLocalRing Y]
variable [IsNoetherianRing Y] [IsResidueAlgebra Λ Y] [IsLocalHom (algebraMap Λ Y)]

variable {X Y}

def prolimit_map_in_C (f : X →ₐ[Λ] Y) [IsLocalHom f] (n) :
    quotient_in_C Λ X n ⟶ quotient_in_C Λ Y n :=
  ArtinResAlg.ofHom (Ideal.quotientMapₐ _ f (prolimit.comap_maximalIdeal_pow' _ _))

lemma prolimit_map_in_C_commute (f : X →ₐ[Λ] Y) [IsLocalHom f] {n m} (hmn : m ≤ n) :
    prolimit_map_in_C f n ≫ transitionmap_in_C _ _ hmn =
    transitionmap_in_C _ _ hmn ≫ prolimit_map_in_C f m := by
  ext x
  induction x using Submodule.Quotient.induction_on
  simp
  rfl
