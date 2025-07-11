-- import Schlessinger.Defs
import Schlessinger.Lemmas.Lemma11
import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.Categories.Quotient

/-! def of IsEssential and lemma 1.4 -/

-- set_option profiler true

universe u

open CategoryTheory IsLocalRing Deformation Function IsSmallExtension

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

section surjectionprops

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} {p : B ⟶ A} (h : Surjective p.hom)

variable (p) in
def IsEssential : Prop :=
  ∀ (C : ArtinResAlg Λ) (q : C ⟶ B), Surjective (q ≫ p).hom → Surjective q.hom

variable {r : Set (relativeCotangentSpace Λ A)} (t : Basis r (ResidueField Λ) (relativeCotangentSpace Λ A))

noncomputable def lift_t (k : r) := (h (t k).out).choose

lemma lift_t_choose_spec' (k : r) : (p.hom (lift_t h t k)) = (t k).out := (h (t k).out).choose_spec

lemma lift_t_in_maxideal (k : r) : (lift_t h t k) ∈ maximalIdeal B := by
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  rw [← isUnit_map_iff p.hom, lift_t_choose_spec']
  simpa only [mem_maximalIdeal, mem_nonunits_iff] using (Quotient.out (t k)).2

abbrev C : Subalgebra Λ B := Algebra.adjoin Λ (Set.range (lift_t h t))

lemma lift_t_in_C {i} : (lift_t h t) i ∈ C h t := by
  apply Algebra.subset_adjoin
  simp

instance : IsLocalHom (C h t).val where
  map_nonunit := by
    intro a hfa
    obtain ⟨a1, ada, djpo, da⟩ := decomposition Λ a.1
    have ha1 : (algebraMap Λ B) a1 ∈ C h t := Subalgebra.algebraMap_mem _ _
    have hada : ada ∈ C h t := by
      apply eq_sub_of_add_eq' at da
      rw [da]
      apply Subalgebra.sub_mem
      exact a.2
      exact ha1
    have : a = ⟨(algebraMap Λ B a1), ha1⟩ + ⟨ada, hada⟩ := by ext; simp_all
    rw [this]
    clear this
    suffices IsNilpotent (⟨ada, hada⟩ : C h t) by
      apply IsNilpotent.isUnit_add_left_of_commute
      exact this
      suffices IsUnit a1 by
        obtain ⟨a, b⟩ := this.exists_right_inv
        have : (algebraMap Λ B a) ∈ C h t := Subalgebra.algebraMap_mem _ _
        apply isUnit_of_mul_eq_one _ ⟨algebraMap Λ B a, this⟩
        ext
        simp [← map_mul, b]
      apply isUnit_of_map_unit (algebraMap Λ B)
      simp_all only [← notMem_maximalIdeal]
      intro hc
      apply hfa
      simp only [Subalgebra.coe_val, ← da]
      apply Ideal.add_mem _ hc djpo
      apply Commute.all
    suffices IsNilpotent ada by
      obtain ⟨n, hn⟩ := this
      use n
      ext
      simp [hn]
    apply isNilpotent_mem_maximalIdeal djpo

instance : IsLocalRing (C h t) :=
  (C h t).val.domain_isLocalRing

instance : IsResidueAlgebra Λ (C h t) :=
  IsResidueAlgebra.isResidueAlg_of_localHom (C h t).val

lemma length_C_lt_top : length Λ (C h t) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (Module.length_le_of_injective (C h t).val.toLinearMap _)
  · apply length_ne_top
  · exact (Set.injective_codRestrict Subtype.property).mp fun ⦃a₁ a₂⦄ a ↦ a

instance : IsArtinianRing (C h t) := by
  rw [isArtinianRing_iff_isFiniteLength, ← Module.length_ne_top_iff]
  apply ne_top_of_le_ne_top _ (length_le_of_tower Λ _ _)
  apply length_C_lt_top

lemma length_relcotan_le_length : length (ResidueField Λ) (relativeCotangentSpace Λ A) ≤ length Λ A := by -- generalise to A unbundled
  apply le_trans (length_le_of_tower Λ _ _)
  apply le_trans (length_le_of_surjective ((Submodule.mkQ _).restrictScalars Λ) _)
  · apply le_trans (Module.length_le_of_injective ((Submodule.subtype _).restrictScalars Λ) _)
    · apply le_refl
    · simp
  · simp
    apply Submodule.mkQ_surjective

lemma length_relcotan_ne_top : length (ResidueField Λ) (relativeCotangentSpace Λ A) ≠ ⊤ := by -- generalise to A unbundled
  apply ne_top_of_le_ne_top _ length_relcotan_le_length
  apply length_ne_top

instance : Module.Finite (ResidueField Λ) (relativeCotangentSpace Λ A) := by -- move this
  apply Module.finite_of_rank_eq_nat (Cardinal.cast_toNat_of_lt_aleph0 _).symm
  simpa [Module.length_eq_rank] using length_relcotan_ne_top

-- #check Submodule.Quotient.mk_out
-- this exact lemma was added to mathlib (not by me)
-- @[simp]
-- theorem Submodule.Quotient.mk_out {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
--     (p : Submodule R M) (x : M ⧸ p) : mk x.out = x := Quotient.out_eq x

include h t in
lemma surj_p_comp_val : Surjective (p.hom.comp (C h t).val) := by
  apply lemma11.mpr
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← t.span_eq, span_le, Set.range_subset_iff]
  intro i
  use Submodule.Quotient.mk ⟨⟨lift_t h t i, lift_t_in_C h t⟩, ?_⟩
  · simp [lift_t_choose_spec']
  · simpa [← isUnit_map_iff (C h t).val] using (lift_t_in_maxideal h t i)

@[simps]
noncomputable def lift_t_in_C_subtype (i : r) : C h t := ⟨lift_t h t i, lift_t_in_C h t⟩

lemma lift_t_in_maxideal_C {i} : (lift_t_in_C_subtype h t) i ∈ maximalIdeal (C h t) := by
  simp
  rw [← isUnit_map_iff (C h t).val]
  simpa using lift_t_in_maxideal h t i

@[simps]
noncomputable def lift_t_maxideal (i : r) : maximalIdeal (C h t) :=
    ⟨lift_t_in_C_subtype h t i, lift_t_in_maxideal_C h t⟩

variable {h t} in
lemma aux1 {x : B} (h' : x ∈ span Λ ↑(Subsemigroup.closure (Set.range (lift_t h t)))) :
    x ∈ C h t := by
  suffices span Λ ↑(Subsemigroup.closure (Set.range (lift_t h t))) ≤ (C h t).toSubmodule by
    apply this h'
  rw [span_le]
  suffices Subsemigroup.closure (Set.range (lift_t h t)) ≤ (C h t).toSubsemigroup by
    apply this
  rw [Subsemigroup.closure_le]
  rintro _ ⟨i, rfl⟩
  apply lift_t_in_C

variable {h t} in
lemma aux2 {x : B} (h' : x ∈ span Λ ↑(Subsemigroup.closure (Set.range (lift_t h t)))) :
    ⟨x, aux1 h'⟩ ∈ maximalIdeal (C h t) := by
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  rw [← isUnit_map_iff (C h t).val]
  simp only [Subalgebra.coe_val, ← mem_maximalIdeal, ← mem_nonunits_iff]
  suffices span Λ ↑(Subsemigroup.closure (Set.range (lift_t h t))) ≤ (maximalIdeal B).restrictScalars Λ by
    apply this h'
  rw [span_le]
  intro x hx
  refine Subsemigroup.closure_induction ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    apply lift_t_in_maxideal
  · intro x y hx hy hx' hy'
    apply Ideal.mul_mem_left
    trivial

include h t in
lemma aux_relcotan_span :
    Submodule.span (ResidueField Λ) (Set.range (Submodule.Quotient.mk ∘ (lift_t_maxideal h t))) =
    (⊤ : Submodule (ResidueField Λ) (relativeCotangentSpace Λ (C h t))) := by
  rw [← top_le_iff]
  rintro x -
  induction' x using Submodule.Quotient.induction_on with x
  obtain ⟨⟨x, hx''⟩, hx'⟩ := x
  have : x ∈ (C h t).toSubmodule := hx''
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq_one_union, span_union, mem_sup] at this
  obtain ⟨a, b, c, d, rfl⟩ := this
  have : c ∈ maximalIdeal B := by
    simpa only [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (C h t).val,
      Subalgebra.coe_val] using (aux2 d)
  have h' := hx'
  simp only [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (C h t).val,
    Subalgebra.coe_val] at h'
  simp only [← mem_nonunits_iff, ← mem_maximalIdeal] at h'
  rw [Submodule.add_mem_iff_left _ this] at h'
  have ha1 : a ∈ C h t := by
    rwa [← Subalgebra.mem_toSubmodule, Submodule.add_mem_iff_left _ (aux1 d)] at hx''
  have ha2 : ⟨a, ha1⟩ ∈ maximalIdeal (C h t) := by
    simpa only [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (C h t).val,
      Subalgebra.coe_val] using h'
  have : (⟨⟨a + c, hx''⟩, hx'⟩ : maximalIdeal (C h t)) = ⟨⟨a, ha1⟩, ha2⟩ + ⟨⟨c, aux1 d⟩, aux2 d⟩ := rfl
  rw [this]
  rw [Submodule.Quotient.mk_add]
  have : (Submodule.Quotient.mk ⟨⟨a, ha1⟩, ha2⟩ : relativeCotangentSpace Λ (C h t)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [mem_comap, subtype_apply]
    apply mem_sup_right
    rw [mem_span_singleton] at b
    obtain ⟨a, rfl⟩ := b
    have : ⟨a • 1, ha1⟩ = algebraMap Λ (C h t) a := by simp only [Algebra.smul_def, mul_one]; rfl
    rw [this]
    apply Ideal.mem_map_of_mem
    simpa [Algebra.smul_def] using h'
  simp only [this, zero_add]
  clear * - d
  induction d using span_induction with
  | mem x h =>
    induction h using Subsemigroup.closure_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      apply subset_span
      use i
      simp only [Function.comp_apply]
      rfl
    | mul x y hx hy _ _ =>
      suffices Submodule.Quotient.mk ⟨⟨x * y, aux1 (subset_span (mul_mem hx hy))⟩, aux2 (subset_span (mul_mem hx hy))⟩ = (0 : relativeCotangentSpace Λ (C h t)) by
        rw [this]
        apply zero_mem
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [mem_comap, subtype_apply]
      apply mem_sup_left
      simp only [sq]
      have : (⟨x * y, aux1 (subset_span (mul_mem hx hy))⟩ : C h t) = ⟨x, aux1 (subset_span hx)⟩ * ⟨y, aux1 (subset_span hy)⟩ := rfl
      rw [this]
      apply mul_mem_mul <;> apply aux2 <;> apply subset_span <;> trivial
  | zero => apply zero_mem
  | add x y hx hy ix iy => simpa only using (add_mem ix iy)
  | smul a x hx ix => exact smul_mem _ (residue _ a) ix

include h in
lemma lem14i : IsEssential p ↔ Bijective (map_relCotan p.hom) := by
  constructor <;> intro h'
  · apply bijective_of_eq_finite_length_of_surjective _ (lemma11.mp h)
    · apply length_relcotan_ne_top
    · apply le_antisymm
      · obtain ⟨r, ⟨t⟩⟩ := Basis.exists_basis (ResidueField Λ) (relativeCotangentSpace Λ A)
        -- have := Module.Finite.finite_basis t
        -- have := Fintype.ofFinite r
        suffices Surjective (C h t).val by
          apply lemma11.mp at this
          apply le_trans (length_le_of_surjective _ this)
          simp [length_eq_rank, ← Basis.mk_eq_rank'' t]
          apply Cardinal.toENat.monotone'
          rw [← rank_top]
          rw [← aux_relcotan_span]
          apply le_trans (rank_span_le _)
          apply le_trans Cardinal.mk_range_le
          rfl
        apply h' (.of Λ (C h t)) (ArtinResAlg.ofHom (C h t).val)
        apply surj_p_comp_val
      · apply length_le_of_surjective (map_relCotan p.hom) (lemma11.mp h)
  · intro C q hqp
    apply lemma11.mpr
    apply lemma11.mp at hqp
    simp at hqp
    exact (Surjective.of_comp_iff' h' _).mp hqp

omit [IsLocalRing Λ] in
lemma smallextnotinj : IsSmallExtension p → ¬ Injective p.hom := by
  rw [isSmallExtension_iff, injective_iff_ker_eq_bot]
  rintro ⟨⟩
  tauto

include h in
lemma lem14ii [hsmall : IsSmallExtension p] : ¬IsEssential p ↔ IsSplitEpi p := by
  constructor <;> intro h'
  · simp [IsEssential] at h'
    obtain ⟨C, q, h1, h2⟩ := h'
    suffices Bijective (p.hom.restrictDomain q.hom.range) by
      let equiv := (AlgEquiv.ofBijective (p.hom.restrictDomain q.hom.range) this)
      refine IsSplitEpi.mk' ?_
      apply SplitEpi.mk ?_ ?_
      · apply ArtinResAlg.ofHom
          (q.hom.range.val.comp equiv.symm)
      · ext x
        simp
        change equiv (equiv.symm x) = x
        simp only [AlgEquiv.apply_symm_apply]
    have : Surjective (p.hom.restrictDomain q.hom.range) := by
      intro y
      obtain ⟨x, hx⟩ := h1 y
      use ⟨q.hom x, ?_⟩
      · simpa using hx
      · simp
    have le1 : length Λ A ≤ length Λ q.hom.range := length_le_of_surjective
      (p.hom.restrictDomain q.hom.range) this
    apply bijective_of_eq_finite_length_of_surjective (p.hom.restrictDomain q.hom.range).toLinearMap this
    · exact length_ne_top
    · apply le_antisymm _ le1
      have : length Λ q.hom.range < length Λ B := by
        rw [← (Subalgebra.toSubmoduleEquiv _).length_eq]
        apply Submodule.length_lt
        simpa [AlgHom.range_eq_top]
      rw [(isSmallExtension_iff_length _ h).mp hsmall] at this
      rwa [ENat.lt_add_one_iff length_ne_top] at this
  · obtain ⟨s, hs⟩ := h'
    intro hc
    suffices ¬ Surjective s.hom by
      apply this
      apply hc
      rw [hs]
      exact RightInverse.surjective (congrFun rfl)
    intro hc
    apply smallextnotinj hsmall
    have : Injective (s ≫ p).hom := by rw [hs]; exact fun ⦃a₁ a₂⦄ a ↦ a
    exact Injective.of_comp_right this hc

section ProArtin

omit [IsLocalRing Λ] in
lemma proArtin_hom_surj {C : ProArtinResAlg Λ} (essen : IsEssential p)
    (q : C ⟶ inclusionFunctor.obj B) (h : Surjective (q ≫ inclusionFunctor.map p).hom) :
    Surjective q.hom := by
  rw [← proartin_to_artin_fac_comp q] at h ⊢
  simp only [inclusionFunctor_obj_carrier, Category.assoc, ProArtinResAlg.hom_comp,
    inclusionFunctor_map_hom, AlgHom.coe_comp] at h
  apply Surjective.of_comp at h
  rw [← AlgHom.coe_comp, ← ArtinResAlg.hom_comp] at h
  apply essen at h
  simp
  apply Surjective.comp
  · exact h
  · have := quotInC_ker_to_artin q
    apply proartin_quot_mk_surjective

end ProArtin
