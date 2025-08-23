import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic
import Schlessinger.Categories.ArtinResAlg

universe v u

open Deformation DualNumber IsLocalRing TrivSqZeroExt

variable (Λ k : Type*) (M : Type*)
variable [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Field k]
variable [Module Λ M] [Module Λᵐᵒᵖ M] [IsCentralScalar Λ M]
  [Module (ResidueField Λ) M] [Module (ResidueField Λ)ᵐᵒᵖ M] [IsCentralScalar (ResidueField Λ) M]
variable [IsScalarTower Λ (ResidueField Λ) M]
variable [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
variable [Algebra Λ k] [IsScalarTower Λ k M]

variable (X : Type*) [CommRing X] [Algebra Λ X] [IsLocalRing X] [IsResidueAlgebra Λ X]
  [Module X M] [Module Xᵐᵒᵖ M] [IsCentralScalar X M]
variable [IsScalarTower Λ X M]

local notation "tsze" => TrivSqZeroExt

instance : IsLocalRing (tsze Λ M) where
  exists_pair_ne := exists_pair_ne (TrivSqZeroExt Λ M)
  isUnit_or_isUnit_of_add_one h := by
    simpa [isUnit_iff_isUnit_fst] using isUnit_or_isUnit_of_add_one congr(fst $h)

-- this is not needed at all thanks to IsResidueAlgebra...
-- instance : IsLocalHom (algebraMap Λ (tsze Λ M)) where
--   map_nonunit := by simp [isUnit_iff_isUnit_fst, algebraMap_eq_inl]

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
    simp [algebraMap_eq_inl']
    rw [← Quotient.out_eq x] at hx
    exact hx

lemma tsze_maxideal_sq : maximalIdeal (tsze k M) ^ 2 = 0 := by
  rw [Ideal.zero_eq_bot, eq_bot_iff, sq, Ideal.mul_le]
  intro r hr s hs
  ext <;> simp_all [isUnit_iff_isUnit_fst]

variable [IsNoetherianRing Λ]

instance [Module.Finite Λ M] : IsNoetherianRing (tsze Λ M) := by
  apply isNoetherian_of_tower Λ
  apply isNoetherian_prod

instance [Module.Finite k M] : IsArtinianRing (tsze k M) := by
  apply isArtinian_of_noetherian_nilpotent
  use 2
  apply tsze_maxideal_sq

instance [h : Module.Finite Λ M] : IsArtinianRing (tsze (ResidueField Λ) M) := by
  have := Module.Finite.of_restrictScalars_finite Λ (ResidueField Λ) M
  infer_instance

-- alternatively have this somewhere
/-
instance [h : Module.Finite Λ M] : Module.Finite (ResidueField Λ) M :=
  Module.Finite.of_restrictScalars_finite Λ (ResidueField Λ) M -/

-- #min_imports
