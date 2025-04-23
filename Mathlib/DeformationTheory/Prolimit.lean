import Mathlib.DeformationTheory.InverseLimit
import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Noetherian

set_option linter.style.header false

universe u v

variable {Λ : Type u} [CommRing Λ]
variable (A : Type v) [CommRing A] [Algebra Λ A] [IsLocalRing A]

open IsLocalRing AdicCompletion

variable (Λ) in
abbrev proLimit := AdicCompletion (maximalIdeal A) A

/- lemma inj_inj [IsNoetherianRing A] : IsHausdorff (maximalIdeal A) A := by
  exact?
  constructor
  intro a ha
  rw [← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro n
  specialize ha n
  simp at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp ha -/

abbrev isComplete := IsPrecomplete (maximalIdeal A) A

---- TODO: define algEquiv to get this
-- instance [IsNoetherianRing A] [isComplete A] : IsLocalRing (proLimit A) :=
  -- RingEquiv.isLocalRing (linEquiv _ _).toRingEquiv

-- instance [IsNoetherianRing A] [isComplete A] : IsNoetherianRing (proLimit Λ A) :=
--   isNoetherianRing_of_ringEquiv A (equiv_prolimit Λ A).toRingEquiv

-- instance [IsNoetherianRing A] [isComplete A] : isComplete Λ (proLimit Λ A) := by
--   have := (equiv_prolimit Λ A).toRingEquiv
--   sorry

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
