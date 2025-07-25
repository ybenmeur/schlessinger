import Schlessinger.Mathlib.RingTheory.MvPowerSeries.Noetherian
import Schlessinger.Categories.Quotient
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.PiTopology

open Deformation

section mps

open IsLocalRing MvPowerSeries Finsupp Deformation IsResidueAlgebra

variable (Λ : Type*) [CommRing Λ] [IsLocalRing Λ] (r : ℕ)

local notation "MPS" => MvPowerSeries (Fin r) Λ

theorem mem_maximalideal_pow (k : ℕ) (x : MPS) :
    x ∈ maximalIdeal MPS ^ k ↔
    ∀ (n : Fin r →₀ ℕ), coeff _ n x ∈ maximalIdeal Λ ^ (k - degree n) := by
  sorry

open MvPowerSeries.WithPiTopology in
lemma eventually_in_maxideal_pow [TopologicalSpace Λ]
    (h : ∀ k : ℕ, (maximalIdeal Λ ^ k).carrier ∈ nhds 0) (N : ℕ):
    ∀ᶠ x in nhds 0, x ∈ maximalIdeal MPS ^ N := by
  simp_rw [mem_maximalideal_pow, Filter.eventually_iff]
  have h1 := Finsupp.finite_of_degree_le (σ := Fin r) N
  have h2 : ∀ a ∈ {f : Fin r →₀ ℕ| f.degree ≤ N}, (maximalIdeal Λ ^ (N - a.degree)).carrier ∈ nhds 0 :=
    fun a a_1 ↦ h (N - a.degree)
  convert set_pi_mem_nhds h1 h2
  ext
  constructor
  · intro h a ha
    apply h
  · intro h n
    by_cases hn : n.degree ≤ N
    · apply h
      apply hn
    · have : N - n.degree = 0 := by omega
      rw [this, pow_zero, Ideal.one_eq_top]
      trivial

instance [IsComplete Λ] : IsComplete MPS where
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

variable {R : Type*} [CommRing R] [IsLocalRing R]
variable (J : ℕ → Ideal R) (hJ : Antitone J) (hmJ : ∀ n, (maximalIdeal R) ^ n ≤ J n)

def seq (k : ℕ) : ℕᵒᵈ →o { p // maximalIdeal R ^ k ≤ p } where
  toFun l := ⟨J l ⊔ maximalIdeal R ^ k, le_sup_right⟩
  monotone' := by
    intro i j hij
    simp
    apply le_sup_of_le_left (hJ hij)

instance [IsNoetherianRing R] (k : ℕ) : IsArtinianRing (R ⧸ maximalIdeal R ^ k) := by
  cases k with
  | zero => rw [pow_zero, Ideal.one_eq_top]; infer_instance
  | succ n => infer_instance

variable [IsNoetherianRing R]

theorem WellFoundedLT.antitone_chain_condition {α : Type*} [PartialOrder α] [h : WellFoundedLT α]
    (a : ℕᵒᵈ →o α) : ∃ n, ∀ m, m ≤ n → a n = a m := by
  have : WellFoundedGT αᵒᵈ := h
  obtain ⟨n, hn⟩ := this.monotone_chain_condition a.dual
  aesop

local notation "N" => Exists.choose (Classical.axiomOfChoice (fun k ↦ WellFoundedLT.antitone_chain_condition (seq J hJ k)))

lemma N_def (k : ℕ) (i : ℕ) : seq J hJ k (N k) ≤ seq J hJ k i := by
  by_cases h : i ≤ N k
  · apply OrderHom.monotone (seq J hJ k) h
  · convert le_refl _ using 1
    symm
    exact (Classical.axiomOfChoice
      (fun k ↦ WellFoundedLT.antitone_chain_condition (seq J hJ k))).choose_spec
      _ _ (le_of_not_ge h)

include hmJ in
lemma JN_le (k : ℕ) :
    J (N k) ⊔ maximalIdeal R ^ k ≤ J k := by
  rw [← sup_of_le_left (hmJ k)]
  apply N_def

lemma indstep {k : ℕ} (x₀ : J (N k)) :
    ∃ x : J (N (k + 1)), x₀.val - x ∈ maximalIdeal R ^ k := by
  have : x₀.val ∈ J (N (k + 1)) ⊔ maximalIdeal R ^ k := by
    apply N_def J hJ
    apply Ideal.mem_sup_left
    exact x₀.2
  rw [Submodule.mem_sup'] at this
  obtain ⟨x, y, hxy⟩ := this
  symm at hxy
  apply sub_eq_of_eq_add' at hxy
  use x
  rw [hxy]
  exact y.2

noncomputable
def seqx_aux (i : ℕ) (x : J (N i)) : (n : ℕ) → J (N (i + n))
| .zero => x
| .succ n => (indstep J hJ (seqx_aux i x n)).choose

lemma seqx_aux_prop (i : ℕ) (x : J (N i)) (n : ℕ) :
    (seqx_aux J hJ i x n).val - (seqx_aux J hJ i x (n + 1)).val ∈ maximalIdeal R ^ (i + n) :=
  (indstep J hJ _).choose_spec

noncomputable
def seqx (i : ℕ) (x : J (N i)) : ℕ → R :=
  fun n ↦ if i ≤ n then seqx_aux J hJ i x (n - i) else x

include hmJ in
lemma seqx_mem (i : ℕ) (x : J (N i)) (k : ℕ) : seqx J hJ i x k ∈ J k := by
  by_cases h : i ≤ k <;> simp [seqx, h]
  · apply JN_le J hJ hmJ
    apply Ideal.mem_sup_left
    grind -- yay
  · simp_all
    apply (hJ h.le)
    apply JN_le J hJ hmJ
    apply Ideal.mem_sup_left
    apply x.2

lemma adiccauchy (i : ℕ) (x : J (N i)) :
    AdicCompletion.IsAdicCauchy (maximalIdeal R) R (seqx J hJ i x) := by
  rw [AdicCompletion.isAdicCauchy_iff]
  intro n
  simp
  by_cases h : i ≤ n
  · rw [SModEq.sub_mem]
    have : i ≤ n + 1 := by omega
    simp_all [seqx]
    have := seqx_aux_prop J hJ i x (n - i)
    convert seqx_aux_prop J hJ i x (n - i) using 2
    · omega
    · rw [add_comm n 1]
      rw [Nat.add_sub_assoc h]
      rw [add_comm 1]
  · simp [seqx]
    by_cases h' : i = n + 1
    · subst h'
      rw [Nat.sub_self]
      simp [seqx_aux]
      rfl
    · replace h' : ¬ i ≤ n + 1 := by omega
      simp [h, h']
      rfl

include hJ hmJ in
theorem sametopo' [IsComplete R] (n : ℕ) :
    ∃ k, J k ≤ (maximalIdeal R) ^ n ⊔ iInf J := by
  use N n
  intro x hx
  obtain ⟨l, hl⟩ := IsPrecomplete.prec ‹_› (adiccauchy J hJ n ⟨x, hx⟩)
  have : l ∈ iInf J := by
    rw [Ideal.mem_iInf]
    intro i
    specialize hl i
    symm at hl
    simp [SModEq.sub_mem] at hl
    rw [← sup_of_le_left (hmJ i), ← sub_add_cancel l (seqx J hJ n ⟨x, hx⟩ i)]
    apply Ideal.add_mem
    · apply Ideal.mem_sup_right hl
    · apply Ideal.mem_sup_left
      apply seqx_mem _ _ hmJ
  specialize hl n
  rw [seqx, Nat.sub_self, SModEq.sub_mem] at hl
  simp [seqx_aux] at hl
  rw [← sub_add_cancel x l]
  apply Ideal.add_mem
  · apply Ideal.mem_sup_left hl
  · apply Ideal.mem_sup_right this

def J_aux : ℕ → Ideal R
| 0 => ⊤
| 1 => maximalIdeal R ⊔ J 0
| n + 2 => J n

omit [IsNoetherianRing R] in
include hJ in
lemma J_aux_anti : Antitone (J_aux J) := by
  intro i j hij
  simp [J_aux]
  have (n : ℕ) : J n ≤ maximalIdeal R ⊔ J 0 := by
    apply le_sup_of_le_right
    apply hJ
    omega
  split <;> split <;> aesop

omit [IsNoetherianRing R] in
lemma J_aux_hmJ (hmJ : ∀ n, (maximalIdeal R) ^ (n + 2) ≤ J n) (n : ℕ) :
    (maximalIdeal R) ^ n ≤ (J_aux J) n := by
  simp [J_aux]
  split <;> simp_all

omit [IsNoetherianRing R] in
@[simp]
lemma J_aux_iInf : iInf (J_aux J) = iInf J := by
  apply le_antisymm
  · apply le_iInf
    intro i
    apply iInf_le _ (i + 2)
  · apply le_iInf
    intro i
    simp [J_aux]
    split
    · simp
    · apply le_sup_of_le_right (iInf_le _ 0)
    · next i => apply iInf_le _ i

omit [IsNoetherianRing R] in
include hJ in
@[simp]
lemma J_le_aux_max_2 (k : ℕ) : J (max k 2) ≤ J_aux J k := by
  simp [J_aux]
  split
  · simp
  · apply le_sup_of_le_right (hJ (by omega))
  · apply hJ (by omega)

include hJ in
theorem sametopo [IsComplete R] (hmJ : ∀ n, (maximalIdeal R) ^ (n + 2) ≤ J n) (n : ℕ) :
    ∃ k, J k ≤ (maximalIdeal R) ^ n ⊔ iInf J := by
  obtain ⟨k, hk⟩ := sametopo' (J_aux J) (J_aux_anti J hJ) (J_aux_hmJ J hmJ) n
  use max k 2
  rw [J_aux_iInf] at hk
  apply le_trans (J_le_aux_max_2 _ hJ _) hk

end topo
