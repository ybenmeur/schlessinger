import Schlessinger.Categories.ArtinResAlg

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p.hom)

class IsSmallExtension : Prop where
  principal : IsPrincipal <| ker p.hom
  nonZero : ker p.hom ≠ ⊥
  small : maximalIdeal B * (ker p.hom) = ⊥

namespace IsSmallExtension

lemma lem : IsSmallExtension p → IsAtom (ker p.hom) := by
  rintro ⟨⟨r, hr⟩, b, c⟩
  refine isAtom_iff_le_of_ge.mpr ⟨b, fun I h1 h2 x hx ↦ ?_⟩
  simp_all only [Ideal.submodule_span_eq, ne_eq, Ideal.span_singleton_eq_bot]
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨s, hs⟩ := hx
  subst hs
  obtain ⟨i, hi, hi'⟩ := exists_mem_ne_zero_of_ne_bot h1
  specialize h2 hi
  rw [Ideal.mem_span_singleton] at h2
  obtain ⟨si, hsi⟩ := h2
  subst hsi
  have : IsUnit si := by
    rw [← @IsLocalRing.notMem_maximalIdeal]
    intro h
    rw [mul_comm] at hi'
    apply hi'
    have : si * r ∈ maximalIdeal B * Ideal.span {r} := by
      apply Ideal.mul_mem_mul h
      exact Ideal.mem_span_singleton_self r
    rwa [c] at this
  have : r * s = (r * si) * (this.unit⁻¹ * s) := by field_simp; ring
  rw [this]
  exact Ideal.IsTwoSided.mul_mem_of_left _ hi

lemma lem' : IsAtom (ker p.hom) → IsSmallExtension p := by
  intro h
  constructor
  · obtain ⟨r, hr, hr'⟩ := exists_mem_ne_zero_of_ne_bot h.1
    refine ⟨r, Eq.symm ?_⟩
    rw [← IsAtom.le_iff_eq h]
    · exact (span_singleton_le_iff_mem r (ker p.hom)).mpr hr
    · simp_all
  · exact h.1
  · apply h.2
    by_contra hc
    simp only [lt_iff_le_and_ne, Ideal.mul_le_left, ne_eq, true_and, not_not] at hc
    have (n : ℕ) : maximalIdeal B ^ n * ker p.hom = ker p.hom := by
      induction n
      · simp
      · rwa [pow_add, pow_one, mul_assoc, hc]
    have ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R:=B)
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ top_ne_bot.symm] at hn
    specialize this n
    apply h.1
    symm
    simpa [hn] using this

/-- A morphism is a small extension if and only if its kernel is a minimal nonzero ideal. -/
lemma isSmallExtension_iff : IsSmallExtension p ↔ IsAtom (ker p.hom) := ⟨lem p, lem' p⟩

/-- A morphism in `ArtinResAlg Λ` is a small extension if and only if
its kernel has length `1` over `Λ`. -/
lemma isSmallExtension_iff_length_ker [IsLocalRing Λ] :
    IsSmallExtension p ↔ Module.length Λ (ker p.hom) = 1 := by
  rw [isSmallExtension_iff, ←  isSimpleModule_iff_isAtom, ← Module.length_eq_one_iff, length_eq Λ]

/-- A surjective morphism is a small extension if and only if it reduces length by `1`. -/
lemma isSmallExtension_iff_length [IsLocalRing Λ] (h : Surjective p.hom) :
    IsSmallExtension p ↔ Module.length Λ B = Module.length Λ A + 1 := by
  rw [isSmallExtension_iff, ←  isSimpleModule_iff_isAtom, ← Module.length_eq_one_iff, length_eq Λ]
  have : Module.length Λ B = Module.length Λ (ker p.hom) + Module.length Λ A := by
    rw [add_comm]
    exact length_eq_add_of_surjective p.hom.toLinearMap h
  rw [this, add_comm]
  have : Module.length Λ A ≠ ⊤ := Module.length_ne_top
  rw [(ENat.add_right_injective_of_ne_top this).eq_iff]

-- this should be true if we swap q₁ and q₂ in ih but idk how to prove it nicely
/-- If a property is true for isomorphisms and stable by composing on the (categorical) left
by small extensions, then it is true for any surjective morphism. -/
@[elab_as_elim]
theorem smallext_induction [IsLocalRing Λ] {C : ∀ {A₁ A₂ : ArtinResAlg Λ}, (A₁ ⟶ A₂) → Prop}
    (p : B ⟶ A) (h : Surjective p.hom)
    (h0 : ∀ {A₁ A₂ : ArtinResAlg Λ} (q : A₁ ⟶ A₂), IsIso q → C q)
    (ih : ∀ {A₁ A₂ A₃ : ArtinResAlg Λ} (q₁ : A₁ ⟶ A₂) (q₂ : A₂ ⟶ A₃),
      Surjective q₁.hom → IsSmallExtension q₁ → Surjective q₂.hom → C q₂ → C (q₁ ≫ q₂)) : C p := by
  nontriviality B
  nontriviality A
  generalize hn : length Λ B = n
  induction' n using ENat.nat_induction with n ihn generalizing A B
  · exfalso
    rw [length_eq_zero_iff] at hn
    exact false_of_nontrivial_of_subsingleton B
  · by_cases hk : ker p.hom = ⊥
    · apply h0
      rw [← injective_iff_ker_eq_bot] at hk
      apply ArtinResAlg.isIso_of_bijective
      exact ⟨hk, h⟩
    · have ⟨N, ⟨eq, ne⟩, min⟩ := wellFounded_lt.has_min {N | N ≤ ker p.hom ∧ N ≠ ⊥}
        ⟨_, le_refl _, hk⟩
      have nontriv : Nontrivial (B ⧸ N) := by
        apply Ideal.Quotient.nontrivial
        apply ne_top_of_le_ne_top _ eq
        exact ker_ne_top p.hom
      -- have : IsLocalHom (Ideal.Quotient.mkₐ Λ N).toRingHom := by
      --   change IsLocalHom (algebraMap B (B ⧸ N))
      --   infer_instance
      have surj_mk := Ideal.Quotient.mkₐ_surjective Λ N
      set q₁ : B ⟶ ArtinResAlg.of Λ (B ⧸ N) := (ArtinResAlg.ofHom (Ideal.Quotient.mkₐ Λ N))
      have hq₁ : IsSmallExtension (Λ:=Λ) (A:=.of Λ (B ⧸ N)) q₁ := by
        have : (ker q₁.hom) = N := Ideal.Quotient.mkₐ_ker Λ N
        rw [isSmallExtension_iff, this]
        refine ⟨ne, ?_⟩
        intro b hb
        by_contra hc
        exact min b ⟨le_trans hb.le eq, hc⟩ hb
      have lift_cond : ∀ a ∈ N, p.hom a = 0 := (fun _ ha ↦ eq ha)
      -- have : IsLocalHom (Ideal.Quotient.liftₐ N p.hom lift_cond).toRingHom := by
      --   rw [Ideal.Quotient.liftₐ]
      --   infer_instance
      set q₂ : ArtinResAlg.of Λ (B ⧸ N) ⟶ A :=
        (ArtinResAlg.ofHom (Ideal.Quotient.liftₐ N p.hom lift_cond))
      have surj_lift := Ideal.Quotient.lift_surjective_of_surjective N lift_cond h
      change C (q₁ ≫ q₂)
      apply ih _ _ surj_mk hq₁ surj_lift
      apply ihn _ surj_lift ‹_› ‹_›
      rw [(isSmallExtension_iff_length q₁ surj_mk).mp hq₁] at hn
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hn
  · exfalso
    exact Module.length_ne_top hn

    -- one could ask for `[Field X] → C X` instead of hk and hiso
/-- induction principle on objects using small extension  -/
@[elab_as_elim]
lemma induction [IsLocalRing Λ] {C : ArtinResAlg Λ → Prop} (X : ArtinResAlg Λ)
    (hk : C ArtinResAlg.residueField)
    (hiso : ∀ {A B : ArtinResAlg Λ} (_ : A ≅ B), C B → C A)
    (ih : ∀ {A B : ArtinResAlg Λ} (p : A ⟶ B) (_ : IsSmallExtension p), C B → C A) : C X := by
  nontriviality X
  generalize hn : length Λ X = n
  induction' n using ENat.nat_induction with n ihn generalizing X
  · exfalso
    rw [length_eq_zero_iff] at hn
    exact false_of_nontrivial_of_subsingleton X
  · by_cases h : maximalIdeal X = ⊥
    · refine hiso ?_ hk
      apply ArtinResAlg.ofEquiv
      refine AlgEquiv.trans ?_ (IsResidueAlgebra.algEquiv Λ X).symm
      apply AlgEquiv.ofBijective (Ideal.Quotient.mkₐ Λ (maximalIdeal X))
      exact (Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr h
    · have ⟨N, hN, min⟩ := wellFounded_lt.has_min {N : Ideal X | N ≠ ⊥} (Set.nonempty_of_mem h)
      have nontriv : Nontrivial (X ⧸ N) := by
        apply Ideal.Quotient.nontrivial
        rintro rfl
        apply min (maximalIdeal X) h
        apply (maximalIdeal.isMaximal X).ne_top.lt_top
      have surj_mk := Ideal.Quotient.mkₐ_surjective Λ N
      set q₁ : X ⟶ ArtinResAlg.of Λ (X ⧸ N) := (ArtinResAlg.ofHom (Ideal.Quotient.mkₐ Λ N))
      have hq₁ : IsSmallExtension (Λ:=Λ) (A:=.of Λ (X ⧸ N)) q₁ := by
        have : (ker q₁.hom) = N := Ideal.Quotient.mkₐ_ker Λ N
        rw [isSmallExtension_iff, this]
        refine ⟨hN, ?_⟩
        intro b hb
        by_contra hc
        exact min b hc hb
      apply ih q₁ ‹_›
      apply ihn _ nontriv
      rw [(isSmallExtension_iff_length q₁ surj_mk).mp hq₁] at hn
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hn
  · exfalso
    exact Module.length_ne_top hn

variable [IsSmallExtension p] -- [IsLocalRing Λ]

lemma istorsion : Module.IsTorsionBySet B (ker p.hom) (maximalIdeal B) := by
  rintro ⟨x, hx⟩ ⟨r, hr⟩
  simp
  rw [← Ideal.mem_bot]
  rw [← IsSmallExtension.small (p:=p)]
  apply mul_mem_mul
  · simp_all
  · simp_all only [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]

lemma istorsion' [IsLocalRing Λ] : Module.IsTorsionBySet Λ (ker p.hom) (maximalIdeal Λ) := by
  rintro ⟨x, hx⟩ ⟨r, hr⟩
  simp
  rw [← Ideal.mem_bot]
  rw [← IsSmallExtension.small (p:=p)]
  rw [Algebra.smul_def]
  apply mul_mem_mul
  · simp_all
  · simp_all only [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]

end IsSmallExtension

-- #min_imports
