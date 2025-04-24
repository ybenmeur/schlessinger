import Mathlib.DeformationTheory.InverseLimit
import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.IsPrecomplete
import Mathlib.RingTheory.AdicCompletion.Noetherian

set_option linter.style.header false

universe u v

variable {Λ : Type u} [CommRing Λ]
variable (A : Type v) [CommRing A] [Algebra Λ A] [IsLocalRing A] [IsNoetherianRing A]

open IsLocalRing AdicCompletion

abbrev proLimit := AdicCompletion (maximalIdeal A) A

abbrev isComplete := IsPrecomplete (maximalIdeal A) A

section isComplete

variable [isComplete A]

instance : IsAdicComplete (maximalIdeal A) A := ⟨⟩

instance : IsLocalRing (proLimit A) :=
  (algEquiv A A (maximalIdeal A)).toRingEquiv.isLocalRing

instance : IsLocalHom (algEquiv A A (maximalIdeal A)) := sorry

instance : IsNoetherianRing (proLimit A) :=
  isNoetherianRing_of_ringEquiv A (algEquiv A A _).toRingEquiv

-- instance {M : Type*} [CommRing M] [Module A M] (I : Ideal A):
--     IsPrecomplete I (AdicCompletion I M) := inferInstance

lemma maximalIdealProLimit :
    (maximalIdeal A).map (algEquiv A A _) = (maximalIdeal (proLimit A)) := by
  sorry

instance : isComplete (proLimit A) := by
  apply (algEquiv A A (maximalIdeal A)).toRingEquiv.isPrecomplete _ _ (maximalIdeal A)
  exact (maximalIdealProLimit _)

end isComplete

instance isComplete_of_artinian [IsArtinianRing A] : isComplete A := by
  rw [isComplete, isPrecomplete_iff]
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
