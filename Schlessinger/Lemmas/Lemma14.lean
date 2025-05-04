import Schlessinger.Defs
import Schlessinger.Lemmas.Lemma11

-- set_option profiler true

universe u

open CategoryTheory IsLocalRing Deformation Function IsSmallExtension

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

section surjectionprops

open RingHom Submodule Module

variable {A B : ArtinResAlg.{u, u} Λ} (p : B ⟶ A) (h : Surjective p)

include h in
lemma lem14i : IsEssential p ↔ Bijective (map_relCotan p.hom) := by
  constructor <;> intro h'
  · refine ⟨?_, lemma11.mp h⟩
    sorry
  · intro C q hqp
    apply lemma11.mpr
    apply lemma11.mp at hqp
    simp at hqp
    exact (Surjective.of_comp_iff' h' _).mp hqp

omit [IsLocalRing Λ] in
lemma smallextnotinj : IsSmallExtension p → ¬ Injective p := by
  rw [isSmallExtension_iff, injective_iff_ker_eq_bot]
  rintro ⟨⟩
  tauto

lemma lem14ii (h : IsSmallExtension p) : ¬ (IsEssential p) ↔ IsSplitEpi p := by
  constructor <;> intro h'
  · sorry
  · obtain ⟨s, hs⟩ := h'
    intro hc
    suffices ¬ Surjective s by
      apply this
      apply hc
      rw [hs]
      exact RightInverse.surjective (congrFun rfl)
    intro hc
    apply smallextnotinj p h
    have : Injective (s ≫ p) := by rw [hs]; exact fun ⦃a₁ a₂⦄ a ↦ a
    exact Injective.of_comp_right this hc
