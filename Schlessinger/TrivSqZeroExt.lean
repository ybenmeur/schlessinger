import Mathlib.Algebra.DualNumber
import Schlessinger.Categories.LocalAlg
import Mathlib.RingTheory.Derivation.Basic
import Schlessinger.IsResidueAlgebra

universe v u

open Deformation DualNumber IsLocalRing TrivSqZeroExt LocalAlg

variable (Λ : Type v) (M : Type u)
variable [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M]
variable [Module Λ M] [Module Λᵐᵒᵖ M] [IsCentralScalar Λ M]
  [Module (ResidueField Λ) M] [Module (ResidueField Λ)ᵐᵒᵖ M] [IsCentralScalar (ResidueField Λ) M]
variable [IsScalarTower Λ (ResidueField Λ) M]

variable (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsResidueAlgebra Λ X]
  [Module X M] [Module Xᵐᵒᵖ M] [IsCentralScalar X M]
variable [IsScalarTower Λ X M]

local notation "tsze" => TrivSqZeroExt

instance : IsLocalRing (tsze Λ M) where
  exists_pair_ne := exists_pair_ne (TrivSqZeroExt Λ M)
  isUnit_or_isUnit_of_add_one h := by
    simpa [isUnit_iff_isUnit_fst] using isUnit_or_isUnit_of_add_one congr(fst $h)

-- this is not needed at all thanks to IsResidueAlgebra...
instance : IsLocalHom (algebraMap Λ (tsze Λ M)) where
  map_nonunit := by simp [isUnit_iff_isUnit_fst, algebraMap_eq_inl]

-- this is general but the more restrictive proof felt nicer.. maybe intermediate proof?
instance : IsResidueAlgebra Λ (tsze X M) where
  isSurjective' := by
    intro y
    induction' y using Submodule.Quotient.induction_on with y
    obtain ⟨x, hx⟩ := IsResidueAlgebra.surjective Λ X (residue X y.fst)
    use x.out
    apply (Submodule.Quotient.eq _).mpr
    simp [isUnit_iff_isUnit_fst]
    simp only [← mem_maximalIdeal, ← mem_nonunits_iff]
    apply (Submodule.Quotient.eq _).mp
    simp [algebraMap_eq_inl', sub_eq_zero]
    rw [← Quotient.out_eq x] at hx
    exact hx

def LocalAlg.TrivSqZeroExt : LocalAlg Λ := .of Λ (tsze (ResidueField Λ) M)

variable (Y : Type v) [CommRing Y] [Algebra Λ Y] [IsLocalRing Y] [IsResidueAlgebra Λ Y]

def deriv_equiv_hom_keps :
    Derivation Λ X (ResidueField X) ≃ LocalAlgHom Λ X (tsze (ResidueField X) (ResidueField X)) := sorry

-- variable [Module.Finite Λ M] -- maybe (ResidueField Λ) ? its the same anyway...
