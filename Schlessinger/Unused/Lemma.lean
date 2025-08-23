import Schlessinger.Categories.Lemma
import Mathlib.RingTheory.AdicCompletion.Basic


open IsLocalRing Submodule

namespace Deformation

variable (Λ A : Type*) [CommRing Λ] [CommRing A] [Algebra Λ A] [IsLocalRing A]

-- maybe use span instead?
/-- A residue algebra `A` is generated as a `Λ`-module by the image of `Λ` and `𝔪 A`. -/
lemma range_sup_maximalIdeal_eq_top [IsResidueAlgebra Λ A] :
    (LinearMap.range (Algebra.linearMap Λ A)) ⊔ ((maximalIdeal A).restrictScalars Λ) = ⊤ := by
  rw [← top_le_iff]
  intro y _
  obtain ⟨x, hx⟩ := IsResidueAlgebra.isSurjective Λ A (residue A y)
  let z := (algebraMap Λ A x)
  have : y = z + (y - z) := by abel
  rw [this]
  apply add_mem_sup
  · simp only [LinearMap.mem_range, Algebra.linearMap_apply]
    use x
  · rw [restrictScalars_mem, ← residue_eq_zero_iff, map_sub, ← hx]
    exact sub_self ((algebraMap Λ (ResidueField A)) x)

open Function

lemma surjective_iff_maximalIdeal_map [IsResidueAlgebra Λ B] :
    Surjective f ↔ Surjective (maximalIdeal_map f) := by
  constructor <;> intro h
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h y
    refine ⟨⟨x, ?_⟩, ?_⟩
    · subst hx
      simp_all
    · subst hx
      rfl
  · intro y
    obtain ⟨a, b, c, _⟩ := decomposition Λ y
    obtain ⟨⟨x₂, _⟩, _⟩ := h ⟨b, c⟩
    use (algebraMap Λ A a) + x₂
    simp_all [Subtype.ext_iff]

section bourbakilemma

variable {Λ} {A} {B : Type*} [CommRing B] [Algebra Λ B] [IsLocalRing B]
  (f : A →ₐ[Λ] B) {F : Type*} [FunLike F A B] [RingHomClass F A B] (g : F)

/- This lemma holds in much more generality. One should define filtrations on groups
and addgroups, graded module associated with a filtrations, topology, maps compatible
with filtrations and maybe show that the AdicCompletion properties are actually
property of the topology defined by the filtration {I ^ n • ⊤}. This proof should adapt easily. -/

variable (A) in
abbrev filter (n) := (maximalIdeal A) ^ n

lemma filter_eq_smul_top (n) : filter A n = ((maximalIdeal A) ^ n • ⊤ : Submodule A A) := by
  simp only [smul_eq_mul, Ideal.mul_top]

variable [IsPrecomplete (maximalIdeal A) A] [IsHausdorff (maximalIdeal B) B]
    (h : ∀ n, (filter B n).toAddSubgroup ≤
      (AddSubgroup.map f (filter A n).toAddSubgroup) ⊔ (filter B (n + 1)).toAddSubgroup)

/- In each step, a preimage is constructed from the preimage of the previous step by
subtracting this delta. -/
private noncomputable def induction_step (y : B)
    {n : ℕ} {xₙ : A} (hk : f xₙ ≡ y [SMOD (filter B n)]) :
    ∃ d, f d ≡ y [SMOD (filter B (n + 1))] ∧ d ≡ xₙ [SMOD (filter A n)] := by
  have h' : y - f (xₙ) ∈
      (AddSubgroup.map f (filter A n).toAddSubgroup) ⊔ (filter B (n + 1)).toAddSubgroup := by
    apply h
    rw [mem_toAddSubgroup, ← SModEq.sub_mem]
    exact hk.symm
  rw [AddSubgroup.mem_sup] at h'
  obtain ⟨a, ⟨t, ht, rfl⟩, c, d , e⟩ := h'
  refine ⟨xₙ + t, ?_, ?_⟩
  · rw [SModEq.sub_mem, ← Ideal.neg_mem_iff]
    convert d
    symm at e
    rw [sub_eq_iff_eq_add] at e
    simp only [map_add, e, AddMonoidHom.coe_coe, neg_sub]
    group
  · rw [SModEq.sub_mem, add_sub_cancel_left]
    exact ht

include h in
private noncomputable def preimage_sequence' (y : B) :
  (n : ℕ) → {xₙ : A | f xₙ ≡ y [SMOD (filter B n)]}
  | .zero => ⟨0, by simp⟩
  | .succ n =>
    let ⟨xₙ, hxₙ⟩ := preimage_sequence' y n
    let x := (induction_step f h y hxₙ).choose
    let hx := (induction_step f h y hxₙ).choose_spec
    ⟨x, hx.1⟩

omit [IsPrecomplete (maximalIdeal A) A] [IsHausdorff (maximalIdeal B) B] in
lemma adiccauchy (y) (n) :
    preimage_sequence' f h y (n + 1) ≡ preimage_sequence' f h y n [SMOD (filter A n)] :=
  (induction_step f h y (preimage_sequence' f h y n).property).choose_spec.2

/- Inductively construct preimage of cauchy sequence. -/
private noncomputable def preimage_sequence (y : B) :
  ∃ x : ℕ → A, (∀ n, f (x n) ≡ y [SMOD (filter B n)]) ∧
    AdicCompletion.IsAdicCauchy (maximalIdeal A) _ x := by
  refine ⟨fun n ↦ (preimage_sequence' f h y n).1, ?_, ?_⟩
  · exact fun n ↦ (preimage_sequence' f h y n).property
  · rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [← filter_eq_smul_top]
    apply SModEq.symm
    apply adiccauchy

include h in
theorem surj_of_gr_surj [IsLocalHom f] : Function.Surjective f := by
  intro y
  obtain ⟨x, hy, hx⟩ := preimage_sequence f h y
  obtain ⟨l, hl⟩ := IsPrecomplete.prec ‹_› hx
  use l
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)]
  intro n
  specialize hl n
  specialize hy n
  simp_all only [SModEq.sub_mem, ← filter_eq_smul_top]
  apply comap_maximalIdeal_pow f at hl
  rw [Ideal.mem_comap, ← Ideal.neg_mem_iff, map_sub, neg_sub] at hl
  convert add_mem hl hy using 1
  group

end bourbakilemma
