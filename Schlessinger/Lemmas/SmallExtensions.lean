-- import Schlessinger.Categories.ProArtinResAlg
-- import Schlessinger.Categories.HasPullbacks
-- import Mathlib.Algebra.DualNumber
-- import Mathlib.Algebra.Algebra.Prod
-- import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Schlessinger.Categories.ArtinResAlg

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p)

class IsSmallExtension : Prop where
  principal : IsPrincipal <| ker p.hom
  nonZero : ker p.hom ≠ 0
  small : maximalIdeal B * (ker p.hom) = 0

namespace IsSmallExtension

lemma lem : IsSmallExtension p → IsAtom (ker p.hom) := by
  rintro ⟨⟨r, hr⟩, b, c⟩
  refine isAtom_iff_le_of_ge.mpr ⟨b, fun I h1 h2 x hx ↦ ?_⟩
  simp_all only [Ideal.submodule_span_eq, zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨s, hs⟩ := hx
  subst hs
  obtain ⟨i, hi, hi'⟩ := exists_mem_ne_zero_of_ne_bot h1
  specialize h2 hi
  rw [Ideal.mem_span_singleton] at h2
  obtain ⟨si, hsi⟩ := h2
  subst hsi
  have : IsUnit si := by
    rw [← @IsLocalRing.not_mem_maximalIdeal]
    intro h
    rw [mul_comm] at hi'
    apply hi'
    have : si * r ∈ maximalIdeal ↑B.obj * Ideal.span {r} := by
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
    · exact (span_singleton_le_iff_mem r (ker (LocalAlg.Hom.hom p))).mpr hr
    · simp_all
  · exact h.1
  · apply h.2
    by_contra hc
    simp only [lt_iff_le_and_ne, Ideal.mul_le_left, ne_eq, true_and, not_not] at hc
    have (n) : maximalIdeal ↑B.obj ^ n * ker (LocalAlg.Hom.hom p) = ker (LocalAlg.Hom.hom p) := by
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

/-- A surjective morphism is a small extension if and only if it reduces length by `1`. -/
lemma isSmallExtension_iff_length [IsLocalRing Λ] (h : Surjective p) :
    IsSmallExtension p ↔ Module.length Λ B = Module.length Λ A + 1 := by
  rw [isSmallExtension_iff, ←  isSimpleModule_iff_isAtom, ← Module.length_eq_one_iff, length_eq Λ]
  have : Module.length Λ B = Module.length Λ (ker (LocalAlg.Hom.hom p)) + Module.length Λ A := by
    rw [add_comm]
    exact length_eq_add_of_surjective p.toAlgHom.toLinearMap h
  rw [this, add_comm]
  have : Module.length Λ ↑A.obj ≠ ⊤ := Module.length_ne_top
  rw [(ENat.add_right_injective_of_ne_top this).eq_iff]

-- maybe replace Bijective with Iso
-- this should be true if we swap q₁ and q₂ in ih but idk how to prove it nicely
/-- If a property is true for isomorphisms and stable by composing on the (categorical) left
by small extensions, then it is true for any surjective morphism. -/
@[elab_as_elim]
theorem smallext_induction [IsLocalRing Λ] {C : ∀ {A₁ A₂ : ArtinResAlg Λ}, (A₁ ⟶ A₂) → Prop}
    (p : B ⟶ A) (h : Surjective p)
    (h0 : ∀ {A₁ A₂ : ArtinResAlg Λ} (q : A₁ ⟶ A₂), Bijective q → C q)
    (ih : ∀ {A₁ A₂ A₃ : ArtinResAlg Λ} (q₁ : A₁ ⟶ A₂) (q₂ : A₂ ⟶ A₃),
      Surjective q₁ → IsSmallExtension q₁ → Surjective q₂ → C q₂ → C (q₁ ≫ q₂)) : C p := by
  nontriviality B.obj
  nontriviality A.obj
  generalize hn : length Λ B = n
  induction' n using ENat.nat_induction with n ihn generalizing A B
  · exfalso
    rw [length_eq_zero_iff] at hn
    exact false_of_nontrivial_of_subsingleton ↑B.obj
  · by_cases hk : ker p.hom = ⊥
    · apply h0
      rw [← injective_iff_ker_eq_bot] at hk
      exact ⟨hk, h⟩
    · have ⟨N, ⟨eq, ne⟩, min⟩ := wellFounded_lt.has_min {N | N ≤ ker p.hom ∧ N ≠ ⊥}
        ⟨_, le_refl _, hk⟩
      have nontriv : Nontrivial (B ⧸ N) := by
        apply Ideal.Quotient.nontrivial
        apply ne_top_of_le_ne_top _ eq
        exact ker_ne_top (LocalAlg.Hom.hom p)
      -- have : IsLocalHom (Ideal.Quotient.mkₐ Λ N).toRingHom := by
      --   change IsLocalHom (algebraMap B (B ⧸ N))
      --   infer_instance
      have surj_mk := Ideal.Quotient.mkₐ_surjective Λ N
      set q₁ : B ⟶ ArtinResAlg.of Λ (B ⧸ N) := (LocalAlg.ofHom (Ideal.Quotient.mkₐ Λ N))
      have hq₁ : IsSmallExtension (Λ:=Λ) (A:=.of Λ (B ⧸ N)) q₁ := by
        have : (ker (LocalAlg.Hom.hom q₁)) = N := Ideal.Quotient.mkₐ_ker Λ N
        rw [isSmallExtension_iff, this]
        refine ⟨ne, ?_⟩
        intro b hb
        by_contra hc
        exact min b ⟨le_trans hb.le eq, hc⟩ hb
      have lift_cond : ∀ a ∈ N, (LocalAlg.Hom.hom p) a = 0 := (fun _ ha ↦ eq ha)
      -- have : IsLocalHom (Ideal.Quotient.liftₐ N p.hom lift_cond).toRingHom := by
      --   rw [Ideal.Quotient.liftₐ]
      --   infer_instance
      set q₂ : ArtinResAlg.of Λ (B ⧸ N) ⟶ A :=
        (LocalAlg.ofHom (Ideal.Quotient.liftₐ N p.hom lift_cond))
      have surj_lift := Ideal.Quotient.lift_surjective_of_surjective N lift_cond h
      change C (q₁ ≫ q₂)
      apply ih _ _ surj_mk hq₁ surj_lift
      apply ihn _ surj_lift ‹_› ‹_›
      rw [(isSmallExtension_iff_length q₁ surj_mk).mp hq₁] at hn
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hn
  · exfalso
    exact Module.length_ne_top hn

variable [IsSmallExtension p] -- [IsLocalRing Λ]

lemma istorsion : Module.IsTorsionBySet B (ker p.hom) (maximalIdeal B) := by
  rintro ⟨x, hx⟩ ⟨r, hr⟩
  simp
  rw [← Ideal.mem_bot, bot_eq_zero]
  rw [← IsSmallExtension.small (p:=p)]
  apply mul_mem_mul
  · simp_all
  · simp_all only [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, SetLike.coe_mem]

instance : Module (ResidueField B) (ker p.hom) := (istorsion p).module

variable [IsLocalRing Λ]

-- #synth Algebra (ResidueField Λ) (ResidueField B)

-- maybe bad
-- noncomputable instance : Module (ResidueField Λ) (ker p.hom) :=
  -- inferInstanceAs (Module (ResidueField Λ) (RestrictScalars (ResidueField Λ) (ResidueField B) (ker p.hom)))

-- #synth Module (ResidueField Λ) (ker p.hom)

end IsSmallExtension

-- #min_imports
