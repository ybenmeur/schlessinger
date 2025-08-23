import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Finiteness.Subalgebra
import Schlessinger.Unused.Mathlib.RingTheory.AdicCompletion.Basic

-- i will probably have to make a lemma with a family of maps M/I^n M -> N/I^n N that gives
-- surjective lift or something like that

universe u v

suppress_compilation

open LinearMap Submodule Function LinearMap

namespace AdicCompletion

variable {R : Type u} [CommRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]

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
variable {n : ℕ} (s : Fin n ↪ R) (h : span R (Set.range s) = I)

variable (M) in
def f' : (Fin n → M) →ₗ[R] M :=
  ((lsum R (fun _ ↦ M) R)).toFun fun k ↦ (lsmul R M) (s k)

@[simp]
lemma f'_apply (x : Fin n → M) : (f' M s) x = ∑ i, s i • x i := by simp [f']

variable {s} in
@[simp]
lemma range_f' (h : span R (Set.range s) = I) :
    range (f' M s) = I • (⊤ : Submodule R M) := by
  subst h
  ext m
  simp
  constructor <;> intro h
  · obtain ⟨y, _, _⟩ := h
    refine sum_mem fun c _ ↦ ?_
    apply smul_mem_smul (subset_span (Set.mem_range_self _))
    trivial
  · rw [@span_smul_eq, @mem_set_smul] at h
    obtain ⟨c, hc, hc'⟩ := h
    use fun x ↦ (c (s x)).1
    have : c.support ⊆ (Finset.univ).map s := by
      intro x hx
      have := hc hx
      simp_all
    rw [hc', Finsupp.sum_of_support_subset _ this, Finset.sum_map]
    all_goals simp

variable (M) in
def f'' : (Fin n → M) →ₗ[R] (I • ⊤ : Submodule R M) := by
  apply _ ∘ₗ rangeRestrict (f' M s)
  exact (LinearEquiv.ofEq _ _ (range_f' h)).toLinearMap

@[simp]
lemma f''_apply (x : Fin n → M) :
    ((f'' M s h) x).1 = ∑ i, s i • x i := by simp [f'']

variable (M) in
lemma f''_surjective : Surjective (f'' M s h) := by
  rw [← range_eq_top]
  simp [f'', range_rangeRestrict, range_comp]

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
  induction' x using induction_on with x
  constructor <;> intro h
  · obtain ⟨y, hy⟩ := h
    induction' y using induction_on with y
    apply_fun eval I M n at hy
    simp at hy
    have := (y n).2
    rwa [← Quotient.mk_eq_zero, hy] at this
  · refine ⟨mk I _ (.mk I _ (fun k ↦ ⟨x (n + k), ?_⟩) ?_), ?_⟩
    · have := AdicCauchySequence.mk_eq_mk (m := n) (n := n + k) (by linarith) x
      rwa [← Quotient.mk_eq_zero, this]
    · intro k
      have := (isAdicCauchy_iff _ _ _).mp (x.2) (n + k)
      rw [SModEq.sub_mem] at *
      rw [mem_submodule_submodule]
      simp only [map_smul'', Submodule.map_top, range_subtype, AddSubgroupClass.coe_sub]
      suffices (I ^ k • I ^ n • ⊤ : Submodule R M) = I ^ (n + k) • ⊤ by
        rwa [this]
      clear *-
      rw [add_comm]
      simp only [smul_eq_map₂, pow_add, mul_smul]
    · ext k
      have := AdicCauchySequence.mk_eq_mk (m := k) (n := n + k) (by linarith) x
      simpa only [map_subtype, LinearMap.coe_restrictScalars, map_mk, mk_apply_coe,
        AdicCauchySequence.map_apply_coe, AdicCauchySequence.mk_coe, subtype_apply, mkQ_apply]

variable (J : Ideal R)

variable (M) in
lemma equal (h : span R (Set.range s) = I) :
    (f' (AdicCompletion J M) s).comp ((piEquivFin' J M n).restrictScalars R).toLinearMap =
    (map_subtype (I • ⊤ : Submodule R M)).comp ((map J (f'' M s h)).restrictScalars R) := by
  ext ⟨x, hx⟩ k
  simp only [coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.restrictScalars_apply,
    piEquivFin_apply', f'_apply, val_sum, Finset.sum_apply, map_subtype,
    LinearMap.coe_restrictScalars, map_mk, mk_apply_coe, AdicCauchySequence.map_apply_coe,
    subtype_apply, f''_apply, map_sum, map_smul, mkQ_apply]
  apply Finset.sum_congr rfl
  intro _ _
  rfl

end lem

variable (R I M) in
lemma eq_ker_eval (h : I.FG) (n) :
    (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) = ker (eval I M n) := by
  obtain ⟨r, ⟨f, hf⟩⟩ := fg_iff_exists_fin_generating_family_emb.mp (FG.pow h n)
  have := map_surjective I (f''_surjective M f hf)
  have := equal M f I hf
  apply_fun range at this
  simp_all only [range_comp, LinearEquiv.range, Submodule.map_top, Ideal.submodule_span_eq,
    range_f', map_subtype, LinearMap.coe_restrictScalars, range_eq_top_of_surjective, ← range_f' hf,
    ← range_eq_ker_eval]

noncomputable def aux_iso (h : I.FG) (n) :
    ((AdicCompletion I M) ⧸ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)))
    ≃ₗ[R] (M ⧸ (I ^ n • ⊤ : Submodule R M)) := by
  apply (quotEquivOfEq _ _ (eq_ker_eval R I M h n)) ≪≫ₗ _
  apply (eval I M n).quotKerEquivRange ≪≫ₗ _
  apply (LinearEquiv.ofEq _ _ (range_eval I M n)) ≪≫ₗ _
  apply topEquiv ≪≫ₗ _
  exact LinearEquiv.refl R _

@[simp]
lemma aux_iso_apply (h : I.FG) (n) (x : AdicCompletion I M) :
    (aux_iso h n (Submodule.Quotient.mk x)) = eval I M n x := rfl

@[stacks 05GG]
lemma of_adicCompletion_surjective (h : I.FG) : Surjective (of I (AdicCompletion I M)) := by
  intro y
  refine ⟨⟨fun n ↦ aux_iso h n (eval _ _ n y), ?_⟩, ?_⟩
  · intro m n hmn
    induction' y using induction_on with b
    have a1 := b.property hmn
    rw [@SModEq.def] at a1
    apply_fun (aux_iso h m) at a1
    simpa only [coe_eval, mk_apply_coe, mkQ_apply, aux_iso_apply,
      transitionMap_comp_eval_apply] using a1.symm
  · ext n
    apply_fun (aux_iso h n)
    · simp only [coe_eval, of_apply, mkQ_apply, aux_iso_apply]
    · exact LinearEquiv.injective (aux_iso h n)

variable (I M) in
@[stacks 05GG]
instance isPrecomplete_of_fg [h : Module.Finite R I] : IsPrecomplete I (AdicCompletion I M) := by
  rw [isPrecomplete_iff_of_surjective]
  rw [@Module.Finite.iff_fg] at h
  exact of_adicCompletion_surjective h

variable (I M) in
@[stacks 05GG]
instance isAdicComplete_of_fg [Module.Finite R I] : IsAdicComplete I (AdicCompletion I M) := ⟨⟩

end AdicCompletion
