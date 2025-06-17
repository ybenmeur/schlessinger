import Mathlib.Algebra.Algebra.Tower

variable {R S A B : Type*} [CommSemiring R]
  [CommSemiring S] [Semiring A] [Semiring B] [Algebra R S] [Algebra S A] [Algebra S B] [Algebra R A] [Algebra R B]
  [IsScalarTower R S A] [IsScalarTower R S B]

open IsScalarTower

@[simp]
theorem AlgHomClass.map_algebraMap {F : Type*} [FunLike F A B] [AlgHomClass F S A B]
    (f : F) (r : R) : f (algebraMap R A r) = algebraMap R B r := by
  rw [algebraMap_apply R S A r, AlgHomClass.commutes, ← algebraMap_apply R S B]

variable (R)

@[simp]
theorem AlgHomClass.comp_algebraMap_of_tower {F : Type*} [FunLike F A B] [AlgHomClass F S A B]
    (f : F) : (f : A →+* B).comp (algebraMap R A) = algebraMap R B :=
  RingHom.ext (AlgHomClass.map_algebraMap f)
