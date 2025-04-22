import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Finiteness.Subalgebra

universe u v w t

open LinearMap

namespace AdicCompletion

variable {R : Type u} [CommRing R] {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M]


variable (I M) in
/-- Adic completion of `M^n` is `(AdicCompletion I M)^n`. -/
noncomputable def piEquivFin' (n : ℕ) :
    AdicCompletion I (Fin n → M) ≃ₗ[AdicCompletion I R] Fin n → AdicCompletion I M :=
  piEquivOfFintype I (ι := Fin n) (fun _ : Fin n ↦ M)

@[simp]
theorem piEquivFin_apply' (n : ℕ) (x : AdicCompletion I (Fin n → M)) :
    piEquivFin' I M n x = pi I (fun _ : Fin n ↦ M) x := by
  simp only [piEquivFin', piEquivOfFintype_apply]

section lem
variable {n : ℕ} (s : Fin n ↪ R)

variable (M) in
def f' : (Fin n → M) →ₗ[R] M := by
    apply (LinearMap.lsum R (fun _ : Fin n ↦ M) R).toFun
    intro k
    exact lsmul R M (s k)

@[simp]
lemma f'_apply (x : Fin n → M) : (f' M s) x = ∑ i, s i • x i := by simp [f']

variable {s} in
@[simp]
lemma range_f' (h : Submodule.span R (Set.range s) = I) :
    range (f' M s) = I • (⊤ : Submodule R M) := by
  rw [← h]
  clear h
  simp_all [f']
  ext m
  simp_all
  constructor <;> intro h
  · obtain ⟨y, x, h⟩ := h
    apply Submodule.sum_mem
    intro c _
    apply Submodule.smul_mem_smul
    · apply Submodule.subset_span
      exact Set.mem_range_self _
    · trivial
  · rw [@Submodule.span_smul_eq, @Submodule.mem_set_smul] at h
    obtain ⟨c, hc, hc'⟩ := h
    set y := (fun x ↦ (c (s x)).1)
    use y
    subst hc'
    set thing : Fin n →₀ M := Finsupp.equivFunOnFinite.symm y
    simp_all only [y]
    have : c.support ⊆ (Finset.univ).map s := by
      intro x hx
      have := hc hx
      simp_all
    rw [Finsupp.sum_of_support_subset _ this]
    · rw [Finset.sum_map]
      simp_all
    · intro i a
      simp_all

variable (M) in
def f'' (h : Submodule.span R (Set.range s) = I) : (Fin n → M) →ₗ[R] (I • ⊤ : Submodule R M) := by
    apply LinearMap.codRestrict _ (f' M s)
    rw [← range_f' h]
    exact fun c ↦ mem_range_self (f' M s) c

@[simp]
lemma f''_apply (h : Submodule.span R (Set.range s) = I) (x : Fin n → M) :
    ((f'' M s h) x).1 = ∑ i, s i • x i := by simp [f'']

variable (M) in
lemma f''_surjective (h : Submodule.span R (Set.range s) = I) :
    Function.Surjective (f'' M s h) := by
  rw [Function.Surjective]
  rintro ⟨y, hy⟩
  rw [← range_f' h] at hy
  obtain ⟨x, hx⟩ := hy
  use x
  ext
  simpa using hx

open Submodule Set in
theorem fg_iff_exists_fin_generating_family_emb {N : Submodule R M} :
    N.FG ↔ ∃ (n : ℕ) (s : Fin n ↪ M), span R (range s) = N := by
  rw [fg_def]
  constructor
  · rintro ⟨S, Sfin, hS⟩
    obtain ⟨n, f, rfl⟩ := Sfin.fin_embedding
    exact ⟨n, f, hS⟩
  · rintro ⟨n, s, hs⟩
    exact ⟨range s, finite_range s, hs⟩

@[simp]
noncomputable def map_subtype (A : Submodule R M) :
    (AdicCompletion I A) →ₗ[R] (AdicCompletion I M) := (map I A.subtype).restrictScalars _

lemma mem_submodule_submodule (A : Submodule R M) (J : Submodule R A) (x : A) :
    x ∈ J ↔ x.1 ∈ J.map A.subtype := by
  simp_all

lemma range_eq_ker_eval (n) :
    range (map_subtype (I ^ n • ⊤ : Submodule R M)) = ker (eval I M n) := by
  ext x
  apply induction_on I M x
  intro x
  simp_all
  constructor <;> intro h
  · obtain ⟨y, hy⟩ := h
    induction' y using induction_on with y
    apply_fun eval I M n at hy
    simp_all only [map_mk, coe_eval, mk_apply_coe, AdicCauchySequence.map_apply_coe,
      Submodule.subtype_apply, Submodule.mkQ_apply]
    have := (y n).2
    simp_all only [← Submodule.Quotient.mk_eq_zero]
  · refine ⟨mk I _ (AdicCauchySequence.mk I _ (fun k ↦ ⟨x (n + k), ?_⟩) ?_), ?_⟩
    · have := AdicCauchySequence.mk_eq_mk (m := n) (n := n + k) (by linarith) x
      simp_all only [← Submodule.Quotient.mk_eq_zero]
    · simp_all
      intro k
      have := (isAdicCauchy_iff _ _ _).mp (x.2) (n + k)
      rw [SModEq.sub_mem] at this ⊢
      rw [mem_submodule_submodule]
      simp_all
      suffices (I ^ k • I ^ n • ⊤ : Submodule R M) = I ^ (n + k) • ⊤ by
        rw [this]
        assumption
      clear *-
      rw [add_comm]
      simp only [Submodule.smul_eq_map₂, pow_add, mul_smul]
    · ext k
      have := AdicCauchySequence.mk_eq_mk (m := k) (n := n + k) (by linarith) x
      simp_all

variable (J : Ideal R)

variable (M) in
lemma equal (h : Submodule.span R (Set.range s) = I) :
    (f' (AdicCompletion J M) s).comp ((piEquivFin' J M n).restrictScalars R).toLinearMap =
    (map_subtype (I • ⊤ : Submodule R M)).comp ((map J (f'' M s h)).restrictScalars R) := by
  ext ⟨x, hx⟩ k
  simp_all only [coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.restrictScalars_apply, piEquivFin_apply', f'_apply, val_sum, Finset.sum_apply,
    map_subtype, coe_restrictScalars, map_mk, mk_apply_coe, AdicCauchySequence.map_apply_coe,
    Submodule.subtype_apply, f''_apply, map_sum, map_smul, Submodule.mkQ_apply]
  apply Finset.sum_congr rfl
  intro x_1 a
  subst h
  simp_all only [Finset.mem_univ, Ideal.submodule_span_eq]
  rfl

end lem

variable (R I M) in
lemma eq_ker_eval (h : I.FG) (n) :
    (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) = ker (eval I M n) := by
  obtain ⟨r, ⟨f, hf⟩⟩ := fg_iff_exists_fin_generating_family_emb.mp (Submodule.FG.pow h n)
  have := map_surjective I (f''_surjective M f hf)
  have : Function.Surjective ((map I (f'' M f hf)).restrictScalars R) := this
  have := equal M f I hf
  apply_fun range at this
  simp_all [range_comp, range_eq_top_of_surjective, ← range_eq_ker_eval, ← range_f' hf]

noncomputable def aux_iso (h : I.FG) (n) :
    ((AdicCompletion I M) ⧸ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)))
    ≃ₗ[R] (M ⧸ (I ^ n • ⊤ : Submodule R M)) := by
  apply (Submodule.quotEquivOfEq _ _ (eq_ker_eval R I M h n)) ≪≫ₗ _
  apply (eval I M n).quotKerEquivRange ≪≫ₗ _
  apply (LinearEquiv.ofEq _ _ (range_eval I M n)) ≪≫ₗ _
  apply Submodule.topEquiv ≪≫ₗ _
  exact LinearEquiv.refl R _

@[simp]
lemma aux_iso_apply (h : I.FG) (n) (x : AdicCompletion I M) :
    (aux_iso h n (Submodule.Quotient.mk x)) = eval I M n x := rfl

lemma isprecomplete (h : I.FG) : Function.Surjective (of I (AdicCompletion I M)) := by
  intro y
  refine ⟨⟨fun n ↦ aux_iso h n (eval _ _ n y), ?_⟩, ?_⟩
  · intro m n hmn
    apply AdicCompletion.induction_on I _ y (fun b ↦ ?_)
    have a1 := b.property hmn
    rw [@SModEq.def] at a1
    apply_fun (aux_iso h m) at a1
    simp_all
  · ext n
    apply_fun (aux_iso h n)
    · simp_all
    · exact LinearEquiv.injective (aux_iso h n)

end AdicCompletion
