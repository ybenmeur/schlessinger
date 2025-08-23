import Mathlib.RingTheory.Ideal.Quotient.Operations

variable (R₁ : Type*) {A : Type*} [CommSemiring R₁] [Ring A] [Algebra R₁ A]

namespace Ideal

section

variable {I J : Ideal A} [I.IsTwoSided] [J.IsTwoSided] (hIJ : I ≤ J)

@[simp]
lemma Quotient.factorₐ_eq : factorₐ R₁ (le_refl I) = AlgHom.id R₁ _ := by
  ext
  simp [factorₐ]

end
