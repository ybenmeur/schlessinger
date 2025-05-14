import Schlessinger.Categories.Prolimit
import Schlessinger.Categories.ArtinResAlg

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

-- maybe generalize to localring with nilpotent maxideal
instance (n) : IsArtinianRing (X ⧸ (prolimit.denom X (n + 1))) := by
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
    use n + 1
    induction' x using Submodule.Quotient.induction_on with x hx
    have : x ∈ maximalIdeal X := by
      have : IsLocalHom (Ideal.Quotient.mk (prolimit.denom X (n + 1))) := by
        apply IsLocalHom.of_surjective
        exact Ideal.Quotient.mk_surjective
      simp
      rw [← isUnit_map_iff (Ideal.Quotient.mk (prolimit.denom X (n + 1)))]
      exact hx
    have : x ^ (n + 1) ∈ (maximalIdeal X) ^ (n + 1) := Ideal.pow_mem_pow this _
    rw [Ideal.Quotient.mk_eq_mk]
    rw [Submodule.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    simpa

-- for n=0 we dont get a localring...
variable (Λ) in
/-- note: since we are in a category of local rings, `quotient_in_C Λ X n`
is defined to be `$X ⧸ (𝔪 X) ^ (n + 1)`-/
@[simp]
def quotient_in_C (n : ℕ) : ArtinResAlg Λ := .of Λ (X ⧸ (prolimit.denom X (n + 1)))

@[simp]
noncomputable def transitionmap {n m} (hmn : m ≤ n) :
    X ⧸ (prolimit.denom X n) →ₐ[X] X ⧸ (prolimit.denom X m) :=
  AdicCompletion.transitionMapₐ (maximalIdeal X) hmn

variable (Λ) in
@[simp]
noncomputable def transitionmap_lambda {n m} (hmn : m ≤ n) :
    X ⧸ (prolimit.denom X n) →ₐ[Λ] X ⧸ (prolimit.denom X m) :=
  (transitionmap X hmn).restrictScalars Λ

instance {n m} (hmn : m ≤ n) : IsLocalHom (transitionmap_lambda Λ X (Nat.succ_le_succ hmn)) := by
  refine AlgHom.isLocalHom_of_isLocalHom_toRingHom (h := ?_)
  apply IsLocalHom.of_surjective
  apply Submodule.factor_surjective
  apply Submodule.smul_mono_left
  apply Ideal.pow_le_pow_right
  exact Nat.succ_le_succ hmn

variable (Λ) in
@[simps]
noncomputable def transitionmap_in_C {n m} (hmn : m ≤ n) :
    (quotient_in_C Λ X n) ⟶ (quotient_in_C Λ X m) :=
  LocalAlg.ofHom (transitionmap_lambda Λ X (Nat.succ_le_succ hmn))

lemma transitionmap_in_C_comp {n m l} (hlm : l ≤ m) (hmn : m ≤ n) :
    transitionmap_in_C Λ X hmn ≫ transitionmap_in_C Λ X hlm =
    transitionmap_in_C Λ X (hlm.trans hmn) := by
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
