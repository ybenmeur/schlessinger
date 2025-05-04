import Schlessinger.RelativeCotangentSpace.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

open IsLocalRing Function Deformation Module

variable {Λ : Type*} [CommRing Λ] -- [IsNoetherianRing Λ]

section cotangentSpace

variable [IsLocalRing Λ] (X : Type*) [CommRing X] [Algebra Λ X] [IsLocalRing X]
  [IsResidueAlgebra Λ X]

instance : SMulCommClass (ResidueField Λ) X (ResidueField X) :=
  SMulCommClass.of_commMonoid (ResidueField Λ) X (ResidueField X)

-- not 100% sure when to use (ResidueField Λ) and (ResidueField X)
-- the direction (ResidueField Λ) → (ResidueField X) should be nicer

def dual_relcotan_equiv_deriv :
    Dual (ResidueField X) (relativeCotangentSpace Λ X) ≃ₗ[ResidueField Λ]
    Derivation Λ X (ResidueField X) := sorry
