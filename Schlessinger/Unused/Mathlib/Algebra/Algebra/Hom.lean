import Mathlib.Algebra.Algebra.Hom

@[simp]
lemma Algebra.ofId_coe (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    ((Algebra.ofId R A) : R →+* A) = algebraMap R A := rfl
