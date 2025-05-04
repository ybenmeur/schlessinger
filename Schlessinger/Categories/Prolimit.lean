import Schlessinger.InverseLimit
import Schlessinger.IsResidueAlgebra
import Schlessinger.Categories.LocalAlg
import Schlessinger.Categories.Lemma
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.AdicCompletion.Exactness
import Schlessinger.Mathlib.RingTheory.AdicCompletion.IsPrecomplete
import Schlessinger.Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Noetherian

set_option linter.style.header false

universe u v

variable {Λ : Type*} [CommRing Λ]
variable (A : Type*) [CommRing A] [Algebra Λ A] [IsLocalRing A]

open IsLocalRing AdicCompletion Deformation

abbrev Prolimit := AdicCompletion (maximalIdeal A) A

abbrev IsComplete := IsPrecomplete (maximalIdeal A) A

section isComplete

variable [IsComplete A] [IsNoetherianRing A]

instance : IsAdicComplete (maximalIdeal A) A := ⟨⟩

instance : IsLocalRing (Prolimit A) :=
  (algEquiv A A (maximalIdeal A)).toRingEquiv.isLocalRing

instance : IsNoetherianRing (Prolimit A) :=
  isNoetherianRing_of_ringEquiv A (algEquiv A A _).toRingEquiv

-- instance {M : Type*} [CommRing M] [Module A M] (I : Ideal A):
--     IsPrecomplete I (AdicCompletion I M) := inferInstance

lemma maximalIdealProLimit :
    (maximalIdeal A).map (algEquiv A A _) = (maximalIdeal (Prolimit A)) := by
  apply eq_maximalIdeal
  apply Ideal.map_isMaximal_of_equiv

instance : IsComplete (Prolimit A) := by
  apply (algEquiv A A (maximalIdeal A)).toRingEquiv.isPrecomplete _ _ (maximalIdeal A)
  exact (maximalIdealProLimit _)

end isComplete

instance isComplete_of_artinian [IsArtinianRing A] : IsComplete A := by
  rw [IsComplete, isPrecomplete_iff]
  obtain ⟨n, hn⟩ : ∃ n, maximalIdeal A ^ n = ⊥ := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    use n
    rw [← jacobson_eq_maximalIdeal]
    · assumption
    · exact Ne.symm top_ne_bot
  intro f h
  use f n
  intro m
  rcases (Nat.le_or_ge m n) with h' | h'
  · exact h h'
  · specialize h h'
    simp [SModEq.sub_mem, hn] at h
    congr 1
    exact (eq_of_sub_eq_zero h).symm

section quotient
/-
- show that the A/m^n  are artinian local Λ-algebras
- define induced maps A/m_A^n -> B/m_B^n (already did for n=1)
- then define map AdicCompletion m_A A → AdicCompletion m_B B
- show that the equivalence A ≃ AdicCompletion m_A A commutes with the maps
- at this point we have `map' f` surj => `f` surj
- show that `map' f` is surj ↔ all `A/m_A^n -> B/m_B^n` are surj (especially we want ←)
-/

namespace prolimit

variable {A} {B : Type*} [CommRing B] [Algebra Λ B] [IsLocalRing B] (f : A →ₐ[Λ] B) [IsLocalHom f]

attribute [-simp] smul_eq_mul Algebra.id.smul_eq_mul Ideal.Quotient.mk_eq_mk -- this causes issues
-- because AdicCompletion is defined with modules

variable (A) in
abbrev denom (n : ℕ) : Ideal A := (maximalIdeal A) ^ n • ⊤

/-- If `f` is a local homomorphism, then `f (𝔪 X ^ n) ≤ 𝔪 Y ^ n`. -/
lemma comap_maximalIdeal_pow' (n) : denom A n ≤ (denom B n).comap f := by
  simp only [Ideal.smul_top_eq_map, Algebra.id.map_eq_id, Ideal.map_id,
    Submodule.restrictScalars_self]
  apply comap_maximalIdeal_pow

def quot_maximalIdeal_map_pow_lin (n) :
    (A ⧸ denom A n) →ₗ[Λ] (B ⧸ denom B n) := by
  change (A ⧸ ((denom A n).restrictScalars Λ)) →ₗ[Λ] (B ⧸ ((denom B n).restrictScalars Λ))
  apply Submodule.mapQ  _ _ f
  apply comap_maximalIdeal_pow'

@[simp]
lemma maximalIdeal_map_pow_lin_apply (n) (x : A) :
    (quot_maximalIdeal_map_pow_lin f n (Submodule.Quotient.mk x)) =
    Submodule.Quotient.mk (f x) := rfl

@[simp]
lemma maximalIdeal_map_pow_lin_apply' (n) (x : A) :
    (quot_maximalIdeal_map_pow_lin f n (Ideal.Quotient.mk _ x)) =
    Submodule.Quotient.mk (f x) := rfl

def _root_.AlgHom.reduceModMaxIdeal (n) :
    (A ⧸ denom A n) →ₐ[Λ] (B ⧸ denom B n) := by
  apply AlgHom.ofLinearMap (quot_maximalIdeal_map_pow_lin f n)
  · erw [maximalIdeal_map_pow_lin_apply]
    rw [map_one]
    rfl
  · intro x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    simp
    rw [Ideal.Quotient.mk_eq_mk, Ideal.Quotient.mk_eq_mk, ← map_mul,
      maximalIdeal_map_pow_lin_apply', map_mul, Ideal.Quotient.mk_eq_mk, map_mul]
    rfl

@[simp]
lemma maximalIdeal_map_pow_apply (n) (x : A) :
    (f.reduceModMaxIdeal n (Submodule.Quotient.mk x)) =
    Submodule.Quotient.mk (f x) := rfl

@[simp]
lemma maximalIdeal_map_pow_apply' (n) (x : A) :
    (f.reduceModMaxIdeal n (Ideal.Quotient.mk _ x)) =
    Submodule.Quotient.mk (f x) := rfl

theorem transitionMap_comp_reduceModMaxIdeal {m n : ℕ}
    (hmn : m ≤ n) : transitionMap (maximalIdeal B) B hmn ∘ (f.reduceModMaxIdeal n) =
      (f.reduceModMaxIdeal m) ∘ transitionMap (maximalIdeal A) A hmn := by
  ext x
  induction' x using Submodule.Quotient.induction_on
  simp

@[simps]
def prolimit_map_lin : Prolimit A →ₗ[Λ] Prolimit B where
  toFun := fun x ↦ ⟨fun n ↦ f.reduceModMaxIdeal n (x.1 n), fun {m n} hmn ↦ by
    have hx := x.2 hmn
    have := congrFun (transitionMap_comp_reduceModMaxIdeal f hmn) (x.1 n)
    simp_all⟩
  map_add' _ _ := by ext; simp only [Submodule.mapQ_eq_factor, val_add, Pi.add_apply, map_add]
  map_smul' r s := by
    ext n
    induction' s using AdicCompletion.induction_on with s
    simp only [Submodule.mapQ_eq_factor, RingHom.id_apply, mk_apply_coe, Submodule.mkQ_apply,
      maximalIdeal_map_pow_apply]
    change (f.reduceModMaxIdeal _) (r • s n) = _
    simp
    rfl

@[simps!]
def _root_.AlgHom.prolimit : Prolimit A →ₐ[Λ] Prolimit B :=
  .ofLinearMap (prolimit_map_lin f) (by ext; simp) (fun _ _ ↦ by ext; simp)

-- im not sure if this is true actually (i want ← ...)
-- theorem prolimit_surjective_iff_components :
--     Function.Surjective f.prolimit ↔ ∀ n, Function.Surjective (f.reduceModMaxIdeal n) := by
--   sorry

variable [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]

-- #check algEquiv

theorem AlgHom.prolimit_commute : f.prolimit.comp (algEquiv A Λ (maximalIdeal A)) =
    (algEquiv B Λ (maximalIdeal B)).toAlgHom.comp f := rfl

end prolimit

end quotient
