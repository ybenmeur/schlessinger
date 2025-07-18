import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Opposite

open MulOpposite

namespace Commutative

namespace RightModule

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

scoped instance : Module Rᵐᵒᵖ M where
  smul a x := a.unop • x
  one_smul := one_smul _
  mul_smul a b := mul_comm a b ▸ mul_smul _ _
  smul_zero _ := smul_zero _
  smul_add _ := smul_add _
  add_smul _ _ := add_smul _ _
  zero_smul := zero_smul _

scoped instance : IsCentralScalar R M where
  op_smul_eq_smul _ _ := rfl

@[simp]
lemma op_smul (r : R) (x : M) : (op r) • x = r • x := rfl

-- bad diamond when `M = R` because of Semiring.toOppositeModule that defines `(op r) • x = x * r`
-- for non necessarily commutative semirings
