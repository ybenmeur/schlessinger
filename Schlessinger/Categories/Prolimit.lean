import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Artinian.Ring

universe u v

namespace Deformation

variable {Λ : Type*} [CommRing Λ]
variable (A : Type*) [CommRing A] [Algebra Λ A] [IsLocalRing A]

open IsLocalRing AdicCompletion Deformation

abbrev IsComplete := IsPrecomplete (maximalIdeal A) A

instance isComplete_of_artinian [IsArtinianRing A] : IsComplete A := by
  rw [IsComplete, isPrecomplete_iff]
  obtain ⟨n, hn⟩ : ∃ n, maximalIdeal A ^ n = ⊥ := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    use n
    rw [← jacobson_eq_maximalIdeal _ top_ne_bot.symm]
    assumption
  intro f h
  use f n
  intro m
  rcases (Nat.le_or_ge m n) with h' | h'
  · exact h h'
  · specialize h h'
    simp [SModEq.sub_mem, hn] at h
    rw [← eq_of_sub_eq_zero h]

-- #min_imports
