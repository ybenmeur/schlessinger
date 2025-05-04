/- from FLT -/

import Schlessinger.Mathlib.RingTheory.LocalRing.RingHom.Basic

set_option linter.style.header false

variable {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [Nontrivial (R ⧸ I)]

open IsLocalRing

instance IsLocalRing.quot : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective

instance IsLocalHom.quotient_mk : IsLocalHom (algebraMap R (R ⧸ I)) :=
  .of_surjective _ Ideal.Quotient.mk_surjective

lemma IsLocalRing.maximalIdeal_comap_mk :
    (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk _) = maximalIdeal R := by
  apply ((local_hom_TFAE (Ideal.Quotient.mk I)).out 0 4).mp
  exact IsLocalHom.quotient_mk I

variable {Λ : Type*} [CommRing Λ] [Algebra Λ R] [IsLocalHom (algebraMap Λ R)]

instance IsLocalHom.algebraMap_quotient : IsLocalHom (algebraMap Λ (R ⧸ I)) := by
  have : (algebraMap Λ (R ⧸ I)) = (algebraMap R (R ⧸ I)).comp (algebraMap Λ R) := rfl
  rw [this]
  exact RingHom.isLocalHom_comp (algebraMap R (R ⧸ I)) (algebraMap Λ R)

instance IsLocalHom.lift {S : Type*} [I.IsTwoSided] [Semiring S] (f : R →+* S) [h : IsLocalHom f]
    (H : ∀ a ∈ I, f a = 0) : IsLocalHom (Ideal.Quotient.lift I f H) := by
  rw [← Ideal.Quotient.lift_comp_mk I f H] at h
  apply isLocalHom_of_comp_surj _ _ (Ideal.Quotient.mk_surjective)
