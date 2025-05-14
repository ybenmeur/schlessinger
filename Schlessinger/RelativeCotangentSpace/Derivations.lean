import Schlessinger.RelativeCotangentSpace.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

open IsLocalRing Function Deformation Module

variable (Λ : Type*) [CommRing Λ] -- [IsNoetherianRing Λ]

section cotangentSpace

variable [IsLocalRing Λ] (X : Type*) [CommRing X] [Algebra Λ X] [IsLocalRing X]
  [IsResidueAlgebra Λ X]

instance : SMulCommClass (ResidueField Λ) X (ResidueField X) :=
  SMulCommClass.of_commMonoid (ResidueField Λ) X (ResidueField X)

-- not 100% sure when to use (ResidueField Λ) and (ResidueField X)
-- the direction (ResidueField Λ) → (ResidueField X) should be nicer

variable {X}
noncomputable def decomp_1 (x : X) := (decomposition Λ x).choose

noncomputable def decomp_2 (x : X) : maximalIdeal X :=
  ⟨(decomposition Λ x).choose_spec.choose, (decomposition Λ x).choose_spec.choose_spec.1⟩

omit [IsLocalRing Λ] in
lemma decomp_sum (x : X) : (algebraMap Λ X (decomp_1 Λ x)) + (decomp_2 Λ x) = x :=
  (decomposition Λ x).choose_spec.choose_spec.2

omit [IsLocalRing Λ] in
@[simp]
lemma residue_decomp_1 (x : X) : residue X (algebraMap Λ X (decomp_1 Λ x)) = residue X x := by
  conv_rhs => rw [← decomp_sum Λ x]
  simp

lemma mk_decomps_eq (a1 a2 : Λ) (b1 b2 : maximalIdeal X)
    (h : algebraMap Λ X a1 + b1.1 = algebraMap Λ X a2 + b2) :
    Submodule.Quotient.mk b1 = (Submodule.Quotient.mk b2 : relativeCotangentSpace Λ X) := by
  rw [Submodule.Quotient.eq]
  simp only [Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub]
  apply Ideal.mem_sup_right
  rw [add_comm, ← sub_eq_sub_iff_add_eq_add, ← map_sub] at h
  rw [h]
  apply Ideal.mem_map_of_mem
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  rw [← isUnit_map_iff (algebraMap Λ X), ← h]
  simp only [← mem_maximalIdeal, ← mem_nonunits_iff]
  apply Ideal.sub_mem _ b1.2 b2.2

lemma fun_of_decomp (f : Dual (ResidueField X) (relativeCotangentSpace Λ X)) (x : X) (a : Λ)
    (b : maximalIdeal X) (h : algebraMap Λ X a + b.1 = x) :
    f (Submodule.Quotient.mk (decomp_2 Λ x)) = f (Submodule.Quotient.mk b) := by
  congr 1
  apply mk_decomps_eq _ (decomp_1 Λ x) a
  rw [h, decomp_sum]

variable (X)

@[simps]
noncomputable def dual_relcotan_equiv_deriv_fun_fun
    (f : Dual (ResidueField X) (relativeCotangentSpace Λ X)) : Derivation Λ X (ResidueField X) where
  toFun x := f (Submodule.Quotient.mk (decomp_2 Λ x))
  map_add' x y := by
    rw [← map_add, ← Submodule.Quotient.mk_add]
    apply fun_of_decomp _ _ _ (decomp_1 Λ x + decomp_1 Λ y)
    conv_rhs => rw [← decomp_sum Λ x, ← decomp_sum Λ y]
    simp
    abel
  map_smul' r x := by
    simp
    rw [fun_of_decomp _ _ _ (r • (decomp_1 Λ x)) (r • (decomp_2 Λ x))]
    · simp
    · conv_rhs => rw [← decomp_sum Λ x]
      simp [← Algebra.smul_def]
  map_one_eq_zero' := by
    dsimp
    rw [fun_of_decomp _ _ _ 1 0] <;> simp
  leibniz' a b := by
    simp [Algebra.smul_def]
    rw [fun_of_decomp _ _ _ (decomp_1 Λ a * decomp_1 Λ b) (decomp_1 Λ a • decomp_2 Λ b +
      decomp_1 Λ b • decomp_2 Λ a + decomp_2 Λ a * decomp_2 Λ b)]
    · simp [Algebra.smul_def, IsScalarTower.algebraMap_eq Λ X (ResidueField X)]
      convert map_zero f
      rw [Submodule.Quotient.mk_eq_zero]
      simp
      apply Ideal.mem_sup_left
      rw [sq]
      apply Ideal.mul_mem_mul <;> apply Subtype.property
    · conv_rhs => rw [← decomp_sum Λ a, ← decomp_sum Λ b]
      simp [Algebra.smul_def, add_mul, mul_add]
      ring

noncomputable def dual_relcotan_equiv_deriv_fun :
    Dual (ResidueField X) (relativeCotangentSpace Λ X) →ₗ[ResidueField Λ]
    Derivation Λ X (ResidueField X) where
  toFun := dual_relcotan_equiv_deriv_fun_fun Λ X
  map_add' := by aesop
  map_smul' := by aesop

omit [IsLocalRing Λ] [IsResidueAlgebra Λ X] in
lemma deriv_max_sq_zero (f : Derivation Λ X (ResidueField X)) (x : ((maximalIdeal X) ^ 2 : Ideal X)) :
    f x = 0 := by
  obtain ⟨x, hx⟩ := x
  rw [sq] at hx
  simp
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul, Derivation.leibniz]
    simp_all [Algebra.smul_def, (residue_eq_zero_iff _).mpr]
  · aesop

-- omit [IsResidueAlgebra Λ X] in -- could use isloalhom probably
lemma deriv_map_zero (f : Derivation Λ X (ResidueField X)) (x : Ideal.map (algebraMap Λ X) (maximalIdeal Λ)) :
    f x = 0 := by
  obtain ⟨x, hx⟩ := x
  replace hx : x ∈ ((maximalIdeal Λ) • ⊤ : Submodule Λ X) := by aesop
  simp
  refine Submodule.smul_induction_on hx ?_ ?_
  · rintro r hr x -
    erw [map_smul f.toLinearMap]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_eq _ (ResidueField Λ)] -- here we use localhom...
    simp_all [(residue_eq_zero_iff _).mpr]
  · aesop

lemma denom_in_ker (f : Derivation Λ X (ResidueField X)) :
    (denom_ideal Λ X).restrictScalars Λ ≤ LinearMap.ker f.toLinearMap := by
  intro x hx
  simp at hx
  rw [denom_ideal, Submodule.mem_sup'] at hx
  obtain ⟨a, b, _, _⟩ := hx
  apply add_mem
  · simp only [LinearMap.mem_ker, Derivation.coeFn_coe]
    exact deriv_max_sq_zero Λ X f a
  · simp only [LinearMap.mem_ker, Derivation.coeFn_coe]
    exact deriv_map_zero Λ X f b

@[simps]
noncomputable def dual_relcotan_equiv_deriv_inv (f : Derivation Λ X (ResidueField X)) :
    Dual (ResidueField X) (relativeCotangentSpace Λ X) where
    toFun x := f x.out
    map_add' x y := by
      suffices f ((x+y).out - x.out -y.out) = 0 by
        rw [map_sub] at this
        rw [map_sub] at this
        rw [sub_eq_iff_eq_add] at this
        rw [sub_eq_iff_eq_add] at this
        rwa [zero_add, add_comm (f _)] at this
      apply denom_in_ker
      simp_all
      have : (Quotient.out (x + y)) - (Quotient.out x) - (Quotient.out y) ∈ denom Λ X := by
        simp [← Submodule.Quotient.mk_eq_zero]
        simp [← Submodule.Quotient.mk''_eq_mk, Quotient.out_eq']
      simp_all
    map_smul' r x := by
      obtain ⟨r, _, _⟩ := IsResidueAlgebra.isSurjective Λ X r
      simp
      rw [← Algebra.smul_def]
      erw [← LinearMap.map_smul]
      rw [← sub_eq_zero]
      erw [← map_sub]
      apply denom_in_ker
      simp_all
      have : (Quotient.out ((algebraMap Λ (ResidueField X)) r • x)) - r • (Quotient.out x) ∈ denom Λ X := by
        simp [← Submodule.Quotient.mk_eq_zero]
        simp [← Submodule.Quotient.mk''_eq_mk, Quotient.out_eq']
      simp_all

noncomputable def dual_relcotan_equiv_deriv :
    Dual (ResidueField X) (relativeCotangentSpace Λ X) ≃ₗ[ResidueField Λ]
    Derivation Λ X (ResidueField X) where
      toFun := dual_relcotan_equiv_deriv_fun_fun Λ X
      map_add' := by aesop
      map_smul' := by aesop
      invFun := dual_relcotan_equiv_deriv_inv Λ X
      left_inv := by
        intro f
        apply LinearMap.ext
        intro x
        simp
        rw [fun_of_decomp _ _ _ 0 (x.out)]
        · rw [← Submodule.Quotient.mk''_eq_mk, Quotient.out_eq']
        · simp
      right_inv := by
        intro f
        ext x
        conv_rhs => rw [← decomp_sum Λ x]
        simp
        erw [← LinearMap.sub_mem_ker_iff (f := f.toLinearMap)]
        apply denom_in_ker
        suffices (Submodule.Quotient.mk (decomp_2 Λ x) : relativeCotangentSpace Λ X).out -
            (decomp_2 Λ x) ∈ denom Λ X by
          simpa using this
        rw [← Submodule.Quotient.eq]
        rw [← Submodule.Quotient.mk''_eq_mk, Quotient.out_eq']
