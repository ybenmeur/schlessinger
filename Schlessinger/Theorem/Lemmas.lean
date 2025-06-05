import Schlessinger.Mathlib.RingTheory.MvPowerSeries.Noetherian
import Schlessinger.Categories.ProArtinResAlg
import Mathlib.RingTheory.MvPowerSeries.Inverse

section mps

open IsLocalRing MvPowerSeries Finsupp Deformation IsResidueAlgebra

variable (Λ : Type*) [CommRing Λ] [IsLocalRing Λ] [IsComplete Λ] (r : ℕ)

local notation "MPS" => MvPowerSeries (Fin r) Λ

theorem mem_maximalideal_pow (k : ℕ) (x : MPS) :
    x ∈ maximalIdeal MPS ^ k ↔
    ∀ (n : Fin r →₀ ℕ), coeff _ n x ∈ maximalIdeal Λ ^ (k - degree n) := sorry

instance : IsComplete MPS where
  prec' := by
    intro f hf
    let g (v : Fin r →₀ ℕ) (n : ℕ) := coeff _ v (f (n + degree v))
    have : ∀ (v : Fin r →₀ ℕ), ∀ {m n : ℕ},
        m ≤ n → g v m ≡ g v n [SMOD (maximalIdeal Λ ^ m • ⊤ : Ideal Λ)] := by
      intro v m n hmn
      rw [SModEq.sub_mem]
      simp only [smul_eq_mul, Ideal.mul_top, g, ← map_sub]
      have : m = m + v.degree - v.degree := by omega
      conv => lhs; rw [this]
      apply (mem_maximalideal_pow _ _ _ _).mp _
      specialize hf (Nat.add_le_add_right hmn v.degree)
      rw [SModEq.sub_mem] at hf
      simpa using hf
    replace (v : Fin r →₀ ℕ) := IsPrecomplete.prec inferInstance (this v)
    set L := fun v ↦ (this v).choose
    refine ⟨L, ?_⟩
    intro n
    rw [SModEq.sub_mem]
    simp only [smul_eq_mul, Ideal.mul_top]
    rw [mem_maximalideal_pow]
    intro v
    by_cases hv : v.degree ≤ n
    · have this := (this v).choose_spec (n - v.degree)
      rw [SModEq.sub_mem] at this
      change coeff _ _ _ - L v ∈ _ at this
      simp_all [map_sub, coeff_apply]
    · have : n - v.degree = 0 := Nat.sub_eq_zero_of_le (not_le.mp hv).le
      simp_all

instance : IsResidueAlgebra Λ MPS where
  isSurjective' y := by
    refine Submodule.Quotient.induction_on _ y (fun y ↦ ?_)
    use constantCoeff _ _ y
    rw [IsScalarTower.algebraMap_apply _ MPS, ResidueField.algebraMap_eq, residue_def]
    rw [← Ideal.Quotient.mk_eq_mk]
    rw [Submodule.Quotient.eq]
    simp [isUnit_iff_constantCoeff, algebraMap_apply]

end mps

section topo

open IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsComplete R]

theorem sametopo (J : ℕ → Ideal R) (hJ : Antitone J) (hmJ : ∀ n, (maximalIdeal R) ^ n ≤ J n) :
    ∀ n, ∃ N, J N ≤ (maximalIdeal R) ^ n + iInf J := sorry

end topo
