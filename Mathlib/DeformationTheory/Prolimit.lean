import Mathlib.DeformationTheory.InverseLimit
import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki

universe u v

variable {Λ : Type u} [CommRing Λ]
variable (A : Type v) [CommRing A] [Algebra Λ A] [IsLocalRing A]

open IsLocalRing

abbrev obj := fun n ↦ A ⧸ (maximalIdeal A) ^ n

instance (n) : Nontrivial (A ⧸ (maximalIdeal A) ^ (n + 1)) := by
  apply Ideal.Quotient.nontrivial
  refine ne_top_of_le_ne_top ?_ (Ideal.pow_le_pow_right (Nat.le_add_left 1 n))
  rw [pow_one]
  exact Ideal.IsPrime.ne_top'

variable (Λ) in
def func {i j} (h : i ≤ j) : obj A j →ₐ[Λ] obj A i := by
  refine Ideal.Quotient.liftₐ _ (Ideal.Quotient.mkₐ _ _) ?_
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (Ideal.pow_le_pow_right (by linarith)) ha

variable (Λ) in
abbrev proLimit := Algebra.InverseLimit (func Λ A)

-- omit [IsNoetherianRing Λ] [IsLocalRing Λ] in
@[simp]
lemma proLimit.prop (a : proLimit Λ A) {i j} (h : i ≤ j) {thing} :
    Ideal.Quotient.lift _ (Ideal.Quotient.mkₐ Λ _).toRingHom thing (a.val j) = a.val i :=
  a.prop _ _ h

variable (Λ) in
def inj : A →ₐ[Λ] proLimit Λ A := by
  apply Algebra.InverseLimit.map_of_maps (func _ A) (fun _ ↦ Ideal.Quotient.mkₐ _ _)
  simp [func]

@[simp]
lemma inj_apply (a n) : (inj Λ A a).val n = a := rfl

---- ishausdorff
lemma inj_inj [IsNoetherianRing A] : Function.Injective (inj Λ A) := by
  rw [@injective_iff_map_eq_zero]
  intro a ha
  rw [← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro n
  apply_fun fun x ↦ x.val n at ha
  simp at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp ha

-- TODO : refactor everything here to use the definition IsAdicComplete
variable (Λ) in
class isComplete where
  surj : Function.Surjective (inj Λ A)

-- TODO : make an iso from this
variable (Λ) in
noncomputable def equiv_prolimit [IsNoetherianRing A] [isComplete Λ A] :
    A ≃ₐ[Λ] proLimit Λ A :=
  .ofBijective (inj _ _) ⟨inj_inj _, isComplete.surj⟩

instance [IsNoetherianRing A] [isComplete Λ A] : IsLocalRing (proLimit Λ A) :=
  RingEquiv.isLocalRing (equiv_prolimit Λ A).toRingEquiv

instance [IsNoetherianRing A] [isComplete Λ A] : IsNoetherianRing (proLimit Λ A) :=
  isNoetherianRing_of_ringEquiv A (equiv_prolimit Λ A).toRingEquiv

instance [IsNoetherianRing A] [isComplete Λ A] : isComplete Λ (proLimit Λ A) := by
  have := (equiv_prolimit Λ A).toRingEquiv
  sorry

instance isComplete_of_artinian [IsArtinianRing A] : isComplete Λ A := by
  constructor
  obtain ⟨n, hn⟩ : ∃ n, maximalIdeal A ^ n = ⊥ := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    use n
    rw [← jacobson_eq_maximalIdeal]
    · assumption
    · exact Ne.symm top_ne_bot
  intro y
  use Quotient.out (y.val n)
  ext i
  by_cases h : i ≤ n
  · sorry
  · sorry
