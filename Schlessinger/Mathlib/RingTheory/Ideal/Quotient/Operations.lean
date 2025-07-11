import Mathlib.RingTheory.Ideal.Quotient.Operations

variable (R₁ : Type*) {A : Type*} [CommSemiring R₁] [Ring A] [Algebra R₁ A]

-- -- This is in updated mathlib

namespace Ideal

section

-- /-- `AlgHom` version of `Ideal.Quotient.factor`. -/
-- def Quotient.factorₐ {I J : Ideal A} [I.IsTwoSided] [J.IsTwoSided] (hIJ : I ≤ J) :
--     A ⧸ I →ₐ[R₁] A ⧸ J where
--   __ := Ideal.Quotient.factor hIJ
--   commutes' _ := rfl

variable {I J : Ideal A} [I.IsTwoSided] [J.IsTwoSided] (hIJ : I ≤ J)

-- @[simp]
-- lemma Quotient.coe_factorₐ :
--     (Ideal.Quotient.factorₐ R₁ hIJ : A ⧸ I →+* A ⧸ J) = Ideal.Quotient.factor hIJ := rfl

-- @[simp]
-- lemma Quotient.factorₐ_apply_mk (x : A) :
--     Ideal.Quotient.factorₐ R₁ hIJ x = x := rfl

-- @[simp]
-- lemma Quotient.factorₐ_comp_mk :
--     (Ideal.Quotient.factorₐ R₁ hIJ).comp (Ideal.Quotient.mkₐ R₁ I) = Ideal.Quotient.mkₐ R₁ J := rfl

-- @[simp]
-- lemma Quotient.factorₐ_comp {K : Ideal A} [K.IsTwoSided] (hJK : J ≤ K) :
--     (Ideal.Quotient.factorₐ R₁ hJK).comp (Ideal.Quotient.factorₐ R₁ hIJ) =
--       Ideal.Quotient.factorₐ R₁ (hIJ.trans hJK) :=
--   Ideal.Quotient.algHom_ext _ (by ext; simp)


@[simp]
lemma Quotient.factorₐ_eq : factorₐ R₁ (le_refl I) = AlgHom.id R₁ _ := by
  ext
  simp [factorₐ]

end
