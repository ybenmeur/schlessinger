import Schlessinger.RelativeCotangentSpace.Defs
import Schlessinger.TrivSqZeroExt
import Schlessinger.Theorem.Lemmas
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Schlessinger.Mathlib.Algebra.Module.Commutative

-- set_option profiler true

open IsLocalRing TrivSqZeroExt MvPowerSeries Finsupp

variable {Λ : Type*} [CommRing Λ] [IsLocalRing Λ]
variable {r : ℕ} -- this should works for σ instead of Fin r but it needs slight adjustment
section test

local notation "MPS" => MvPowerSeries (Fin r) Λ
local notation "𝓴" => ResidueField Λ
local notation "tsze" => TrivSqZeroExt 𝓴 (Fin r → 𝓴)
local notation "t" => denom_ideal Λ MPS

-- this instance makes a bad diamond
attribute [-instance] Semiring.toOppositeModule
attribute [instance] Commutative.RightModule.instIsCentralScalar_schlessinger
  Commutative.RightModule.instModuleMulOpposite_schlessinger
-- open Commutative.RightModule in
-- noncomputable instance : Module 𝓴ᵐᵒᵖ 𝓴 := inferInstance
-- open Commutative.RightModule in
-- instance : IsCentralScalar 𝓴 𝓴 := Commutative.RightModule.instIsCentralScalar_schlessinger _ _

lemma mem_maxideal_sq1 (x : MPS) : x ∈ maximalIdeal MPS ^ 2 →
    constantCoeff _ _ x ∈ maximalIdeal Λ ^ 2 ∧ ∀ i, coeff _ (single i 1) x ∈ maximalIdeal Λ := by
  rw [mem_maximalideal_pow]
  intro h
  constructor
  · have := h (0 : Fin r →₀ ℕ)
    simp_all
  · intro i
    have := h (single i 1)
    simp_all
  -- intro hx
  -- rw [sq, ← smul_eq_mul] at hx
  -- refine Submodule.smul_induction_on hx ?_ ?_
  -- · intro a ha b hb
  --   simp only [smul_eq_mul, map_mul]
  --   constructor
  --   · rw [sq]
  --     apply Ideal.mul_mem_mul <;> simp_all [isUnit_iff_constantCoeff]
  --   · simp [coeff_mul, - mem_maximalIdeal]
  --     intro i
  --     apply sum_mem
  --     intro
  --     | (0, 1), hc => simp_all [isUnit_iff_constantCoeff]
  --     | (1, 0), hc => simp_all [isUnit_iff_constantCoeff]
  -- · intro x y hx hy
  --   simp only [map_add]
  --   constructor
  --   · apply add_mem <;> simp_all
  --   · intro i
  --     apply add_mem <;> simp_all

lemma mem_maxideal_sq2 (x : MPS) :
    (constantCoeff _ _ x = 0 ∧ ∀ i, coeff _ (single i 1) x = 0)
    → x ∈ maximalIdeal MPS ^ 2 := by
  rw [mem_maximalideal_pow]
  intro h n
  generalize hy : n.degree = y
  match y with
  | 0 =>
    convert Ideal.zero_mem _
    rw [degree_eq_zero_iff] at hy
    rw [hy]
    exact h.1
  | 1 =>
    convert Ideal.zero_mem _
    obtain ⟨i, rfl⟩ : ∃ i, n = single i 1 := by
      obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
        by_contra h
        rw [Finsupp.degree_eq_sum] at hy
        simp_all
      have hle := hy ▸ Finsupp.le_degree i n
      use i
      ext j
      replace hi : n i = 1 := by omega
      by_cases hij : j = i
      · simp_all
      · rw [degree_eq_sum, ← hi] at hy
        rw [single_eq_of_ne (Ne.intro hij).symm]
        rw [Fintype.sum_eq_add_sum_compl i] at hy
        simp_all
    exact h.2 i
  | _ + 2 => simp

lemma mem_t (x : MPS) : x ∈ t ↔
    constantCoeff _ _ x ∈ maximalIdeal Λ ∧ ∀ i, coeff _ (single i 1) x ∈ maximalIdeal Λ := by
  simp [denom_ideal, - mem_maximalIdeal]
  constructor
  · rw [Submodule.mem_sup]
    rintro ⟨a, b, c, d, rfl⟩
    apply mem_maxideal_sq1 at b
    simp_all [- mem_maximalIdeal]
    suffices (constantCoeff (Fin r) Λ) c ∈ maximalIdeal Λ ∧
      ∀ (i : Fin r), (coeff Λ (single i 1)) c ∈ maximalIdeal Λ by
      constructor
      · apply add_mem _ this.1
        apply Ideal.pow_le_self _ b.1
        decide
      · intro i
        apply add_mem (b.2 i) (this.2 i)
    clear* -d
    rw [Ideal.map, Ideal.span] at d
    refine Submodule.span_induction ?_ ?_ ?_ ?_ d
    · simp_all [algebraMap_apply, coeff_C]
    · simp
    · intro x y _ _ hx hy
      simp_all only [map_add, add_mem, implies_true, and_self]
    · intro a x _ hx
      simp_all [coeff_mul]
      simp only [← mem_nonunits_iff, ← mem_maximalIdeal]
      intro i
      apply sum_mem
      intro -- wow
      | ⟨0, 1⟩, _ => simp_all
      | ⟨1, 0⟩, _ => simp_all
  · intro h
    let c := C _ _ (constantCoeff _ _ x) + ∑ i : Fin r, (coeff _ (single i 1) x) • (X i)
    have : x = (x - c) + c := by group
    rw [this]
    clear this
    apply Submodule.add_mem_sup
    · apply mem_maxideal_sq2
      simp [c, coeff_C, coeff_X]
      intro i
      rw [Finset.sum_eq_single i] <;> simp
      intro b hb
      have : single i 1 ≠ single b 1 := by
        symm
        simpa [single_eq_single_iff]
      simp_all
    · apply add_mem
      · apply Ideal.mem_map_of_mem
        simpa using h.1
      · apply sum_mem
        intro i _
        rw [Algebra.smul_def]
        apply Ideal.mul_mem_right
        apply Ideal.mem_map_of_mem
        simpa using h.2 i


lemma coeff_0_out (x y : MPS) (h : Ideal.Quotient.mk t x = Ideal.Quotient.mk t y) :
    residue _ (constantCoeff _ _ x) = residue _ (constantCoeff _ _ y) := by
  rw [Ideal.Quotient.eq, mem_t] at h
  replace h := h.1
  rwa [map_sub, ← Ideal.Quotient.eq] at h

lemma coeff_single_out (x y : MPS) (i : Fin r) (h : Ideal.Quotient.mk t x = Ideal.Quotient.mk t y) :
    residue _ (coeff _ (single i 1) x) = residue _ (coeff _ (single i 1) y) := by
  rw [Ideal.Quotient.eq, mem_t] at h
  replace h := h.2 i
  rwa [map_sub, ← Ideal.Quotient.eq] at h

@[simps]
noncomputable def R2_algEquiv_fwd : (MPS ⧸ denom_ideal Λ MPS) →ₐ[Λ] tsze where
  toFun x := inl (residue _ (constantCoeff _ _ x.out)) + inr (fun i ↦ (residue _ (coeff _ (single i 1) x.out)))
  map_one' := by
    ext
    · rw [coeff_0_out _ 1]
      · simp
      · simp
    · simp only [snd_add, snd_inl, snd_inr, Pi.add_apply,
        Pi.zero_apply, zero_add, snd_one]
      next i =>
      rw [coeff_single_out _ 1]
      · have : ¬ (single i 1 = 0) := by simp_all only [single_eq_zero, one_ne_zero, not_false_eq_true]
        simp_all only [coeff_one, ite_false, map_zero]
      · simp
  map_mul' := by
    intro x y
    ext
    · simp
      rw [← map_mul, ← map_mul]
      apply coeff_0_out
      simp
    · simp
      rw [coeff_single_out _ (x.out * y.out)]
      · rw [coeff_mul, map_sum]
        simp
        conv_rhs => rhs; rw [mul_comm]
        convert Finset.sum_eq_add (0, 1) (1, 0) ?_ ?_ ?_ ?_ <;> simp
        intro a b
        cases b with
        | zero => simp_all
        | succ n =>
          cases n with
          | zero => simp_all
          | succ n => simp [← add_assoc]
      · simp
  map_zero' := by
    ext
    · rw [coeff_0_out _ 0]
      · simp
      · simp
    · simp only [snd_add, snd_inl, snd_inr, Pi.add_apply,
        Pi.zero_apply, zero_add, snd_zero]
      next i =>
      rw [coeff_single_out _ 0]
      · have : ¬ (single i 1 = 0) := by simp_all only [single_eq_zero, one_ne_zero, not_false_eq_true]
        simp_all only [map_zero]
      · simp
  map_add' := by
    intro x y
    ext
    · simp
      rw [← map_add, ← map_add]
      apply coeff_0_out
      simp
    · simp
      rw [coeff_single_out _ (x.out + y.out)]
      · simp
      · simp
  commutes' := by
    intro a
    ext
    · rw [coeff_0_out _ (algebraMap _ _ a)]
      · simp [constantCoeff_C, algebraMap_apply, algebraMap_eq_inl']
      · simp
    · simp only [snd_add, snd_inl, snd_inr, Pi.add_apply, Pi.zero_apply, zero_add]
      next i =>
      rw [coeff_single_out _ (algebraMap _ _ a)]
      · simp [coeff_C, algebraMap_apply, algebraMap_eq_inl']
      · simp

@[simp]
noncomputable def R2_algEquiv_bwd : tsze → (MPS ⧸ denom_ideal Λ MPS) :=
  fun x ↦ Submodule.Quotient.mk (C _ _ x.fst.out + ∑ i : Fin r, (x.snd i).out • (X i))

-- set_option profiler true
noncomputable def R2_algEquiv : (MPS ⧸ denom_ideal Λ MPS) ≃ₐ[Λ] tsze where
  __ := R2_algEquiv_fwd
  invFun := R2_algEquiv_bwd
  left_inv := by
    intro x
    induction' x using Submodule.Quotient.induction_on with x
    simp only [R2_algEquiv_bwd, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
      AlgHom.toRingHom_toMonoidHom, Ideal.Quotient.mk_eq_mk, OneHom.toFun_eq_coe,
      MonoidHom.toOneHom_coe, MonoidHom.coe_coe, R2_algEquiv_fwd_apply, fst_add, fst_inl, fst_inr,
      add_zero, snd_add, snd_inl, snd_inr, Pi.add_apply, Pi.zero_apply, zero_add, map_add, map_sum]
    rw [← map_sum, ← map_add]
    rw [Ideal.Quotient.eq]
    rw [mem_t]
    constructor
    · simp only [map_sub, map_add, constantCoeff_C, map_sum, constantCoeff_smul, constantCoeff_X,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Ideal.Quotient.eq]
      rw [coeff_0_out _ x]
      · simp [residue_def]
      · simp
    · intro i
      simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul]
      rw [← Ideal.Quotient.eq]
      simp only [coeff_C, single_eq_zero, one_ne_zero, ↓reduceIte, coeff_X, mul_ite, mul_one,
        mul_zero, zero_add, map_sum]
      next i =>
        rw [Finset.sum_eq_single i]
        · rw [coeff_single_out _ x]
          · simp [residue_def]
          · simp
        · intro b _ hb
          have : single i 1 ≠ single b 1 := by
            simp [hb.symm, single_eq_single_iff]
          simp_all
        · simp
  right_inv := by
    intro x
    ext
    · simp
      rw [coeff_0_out _]
      case h1.y =>
        exact (C (Fin r) Λ) (Quotient.out x.fst) +
        ∑ x_1, (Quotient.out (x.snd x_1) • X x_1)
      · simp [residue_def]
      · simp
    · simp
      rw [coeff_single_out _]
      case h2.h.y =>
        exact (C (Fin r) Λ) (Quotient.out x.fst) +
        ∑ x_1, (Quotient.out (x.snd x_1) • X x_1)
      · simp only [map_add, coeff_C, single_eq_zero, one_ne_zero, ↓reduceIte, map_sum, map_smul,
        coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero, zero_add, residue_def]
        next i =>
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have : single i 1 ≠ single b 1 := by
            simp [hb.symm, single_eq_single_iff]
          simp_all
        · simp
      · simp

end test

-- #check R2_algEquiv
