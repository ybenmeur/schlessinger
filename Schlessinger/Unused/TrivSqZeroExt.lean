import Schlessinger.TrivSqZeroExt
import Schlessinger.Unused.LocalAlg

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

@[simps]
def deriv_equiv_hom_keps_fun (f : Derivation Λ X (ResidueField X)) :
    AlgHom Λ X (tsze (ResidueField X) (ResidueField X)) where
  toFun x := (inl (residue X x)) + (inr (f x))
  map_one' := by aesop
  map_mul' := by
    intro x y
    simp only [map_mul, inl_mul, Derivation.leibniz, inr_eq_smul_eps, add_mul, mul_add, add_smul]
    abel_nf
    congr 1
    rw [smul_mul_smul, eps_mul_eps, smul_zero, add_zero, add_comm]
    congr 1
    all_goals
      ext
      · simp
      · simp
        simp [Algebra.smul_def]
        apply mul_comm
  map_zero' := by aesop
  map_add' := by aesop
  commutes' := by aesop

instance (f : Derivation Λ X (ResidueField X)) : IsLocalHom (deriv_equiv_hom_keps_fun Λ X f) where
  map_nonunit := by intros; simp_all [isUnit_iff_isUnit_fst]

omit [IsLocalRing Λ] in
@[simp]
lemma hom_fst_eq_algmap (f : AlgHom Λ X (tsze (ResidueField X) (ResidueField X))) [IsLocalHom f] (x : X) :
    (f x).fst = (algebraMap X (ResidueField X)) x := by
  obtain ⟨x1, x2, hx2, _, _⟩ := decomposition Λ x
  simp only [map_add, fst_add, ResidueField.algebraMap_eq, AlgHom.map_algebraMap]
  simp at hx2
  rw [(residue_eq_zero_iff _).mpr hx2]
  rw [← isUnit_map_iff f, isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, not_not] at hx2
  rw [hx2]
  rfl

@[simps!]
noncomputable
def deriv_equiv_hom_keps_inv (f : AlgHom Λ X (tsze (ResidueField X) (ResidueField X))) [IsLocalHom f] :
    Derivation Λ X (ResidueField X) where
  __ := ((sndHom _ _).restrictScalars Λ).comp f.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp
    rw [Algebra.smul_def]
    rw [Algebra.smul_def]
    rw [mul_comm (algebraMap X (ResidueField X) b)]
    simp

@[simps]
noncomputable
def deriv_equiv_hom_keps_general :
    Derivation Λ X (ResidueField X) ≃ LocalAlgHom Λ X (tsze (ResidueField X) (ResidueField X)) where
      toFun f := LocalAlgHom.of (deriv_equiv_hom_keps_fun Λ X f)
      invFun f := deriv_equiv_hom_keps_inv Λ X f
      left_inv _ := by ext; simp
      right_inv _ := by ext <;> simp; exact (hom_fst_eq_algmap ..).symm

@[simps]
noncomputable
def deriv_equiv_hom_keps [IsArtinianRing X] :
    Derivation Λ X (ResidueField X) ≃ AlgHom Λ X (tsze (ResidueField X) (ResidueField X)) where
  toFun := deriv_equiv_hom_keps_fun Λ X
  invFun f := deriv_equiv_hom_keps_inv Λ X f
  left_inv _ := by ext; simp
  right_inv _ := by ext <;> simp
