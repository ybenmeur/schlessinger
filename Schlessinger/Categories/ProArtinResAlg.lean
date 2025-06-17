import Schlessinger.Categories.Prolimit
import Schlessinger.Categories.ArtinResAlg
import Schlessinger.Mathlib.RingTheory.Ideal.Quotient.Operations

set_option linter.style.header false
-- set_option profiler true

/-!
The category of complete Noetherian local `Λ`-algebras with surjective algebra map
from `Λ` to the residue field.

`ArtinResAlg Λ` is a full subcategory of `ProArtinResAlg Λ`, and any element of `ProArtinResAlg Λ`
is the projective limit of elements of `ArtinResAlg Λ`.

Note: This is not the whole pro-category. It is the category defined for a functor
to be consider "pro-representable".
-/

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)
variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
class isProArtinResAlg : Prop extends IsNoetherianRing X, IsComplete X, IsResidueAlgebra Λ X

/-- `isProArtinResAlg` for elements of the category `LocalAlg` -/
def isProArtinResAlg' : Prop := isProArtinResAlg Λ A

variable (Λ) in
abbrev ProArtinResAlg := CategoryTheory.ObjectProperty.FullSubcategory (isProArtinResAlg' (Λ := Λ))

variable (Λ) in
def ProArtinResAlg.of' [IsNoetherianRing A] [IsComplete A] [IsResidueAlgebra Λ A] :
    ProArtinResAlg Λ := by tauto

variable (Λ) in
abbrev ProArtinResAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsNoetherianRing X] [IsComplete X]
    [IsResidueAlgebra Λ X] :
    ProArtinResAlg Λ := .of' Λ (.of Λ X)

variable (C : ProArtinResAlg Λ)

instance : CoeSort (ProArtinResAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

instance : isProArtinResAlg Λ C := C.property

lemma ProArtinResAlg.coe_of' [IsArtinianRing A] [IsResidueAlgebra Λ A] : (ArtinResAlg.of' Λ A) = A := rfl

lemma ProArtinResAlg.carrier_obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : (ArtinResAlg.of Λ X : Type v) = X := rfl

lemma ProArtinResAlg.obj_of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsLocalHom (algebraMap Λ X)]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] :
    (ProArtinResAlg.of Λ X).obj = LocalAlg.of Λ X := rfl

@[simp]
lemma ProArtinResAlg.concreteHom {A B : ProArtinResAlg Λ} (f : A ⟶ B) :
    (ConcreteCategory.hom f).hom' = f.hom := rfl

@[simp]
lemma ProArtinResAlg.homComp {A B C : ProArtinResAlg Λ} (f : A ⟶ B) (g : B ⟶ C):
  (f ≫ g).hom = g.hom.comp f.hom := rfl

-- instance (n) : isArtinResAlg Λ (obj C.obj (n + 1)) := C.property.IsResidueAlgebra n

-- ---- TODO : move this
-- instance [h : IsArtinian Λ A] : IsArtinianRing A := isArtinian_of_tower Λ h

lemma inclusion : isArtinResAlg Λ A → isProArtinResAlg Λ A := by tauto

def inclusionFunctor : (ArtinResAlg Λ) ⥤ (ProArtinResAlg Λ) :=
  CategoryTheory.ObjectProperty.ιOfLE (inclusion (Λ:=Λ))

variable [IsNoetherianRing X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)]
-- rk: we always need to assume either LocalRing Λ (together with IsResidueAlgebra)
-- or IsLocalHom (algebraMap Λ X)


instance (n) : Nontrivial (X ⧸ (prolimit.denom X (n + 1))) := by
  rw [prolimit.denom]
  apply Submodule.Quotient.nontrivial_of_lt_top
  simp [pow_add]
  apply lt_of_le_of_lt
  apply Ideal.mul_le_left
  rw [lt_top_iff_ne_top]
  apply Ideal.IsMaximal.ne_top
  exact maximalIdeal.isMaximal X

-- TODO: move this
lemma isArtinian_of_noetherian_nilpotent (h : IsNilpotent (maximalIdeal X)) : IsArtinianRing X := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨inferInstance, ?_⟩
  rw [Ring.krullDimLE_zero_iff]
  intro I hI
  rw [IsLocalRing.isMaximal_iff]
  apply le_antisymm
  · apply IsLocalRing.le_maximalIdeal
    exact Ideal.IsPrime.ne_top hI
  · intro x hx
    rw [← hI.radical]
    apply Ideal.radical_mono bot_le
    obtain ⟨n, hn⟩ := h
    use n
    have : x ^ n ∈ (maximalIdeal X) ^ n := Ideal.pow_mem_pow hx _
    simpa [hn] using this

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
  LocalAlg.ofHom (transitionmap_lambda Λ X (Nat.succ_le_succ hmn))

variable (Λ) {X} in
@[simp]
noncomputable def transitionmap_C {I J : Ideal X} [QuotInC I] [QuotInC J] (h : I ≤ J) :
    (quot_C Λ I) ⟶ (quot_C Λ J) :=
  LocalAlg.ofHom (transitionmap'_lambda Λ h)

@[simp]
lemma transitionmap_C_self (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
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

variable (Y : Type v) [CommRing Y] [Algebra Λ Y] [IsLocalRing Y]
variable [IsNoetherianRing Y] [IsResidueAlgebra Λ Y] [IsLocalHom (algebraMap Λ Y)]

variable {X Y}

def prolimit_map_in_C (f : X →ₐ[Λ] Y) [IsLocalHom f] (n) :
    quotient_in_C Λ X n ⟶ quotient_in_C Λ Y n :=
  LocalAlg.ofHom (Ideal.quotientMapₐ _ f (prolimit.comap_maximalIdeal_pow' _ _))

lemma prolimit_map_in_C_commute (f : X →ₐ[Λ] Y) [IsLocalHom f] {n m} (hmn : m ≤ n) :
    prolimit_map_in_C f n ≫ transitionmap_in_C _ _ hmn =
    transitionmap_in_C _ _ hmn ≫ prolimit_map_in_C f m := by
  ext x
  induction x using Submodule.Quotient.induction_on
  simp
  rfl
