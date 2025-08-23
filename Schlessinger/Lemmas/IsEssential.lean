-- import Schlessinger.Defs
-- import Schlessinger.Lemmas.Lemma11
import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.Categories.Quotient

/-! def of IsEssential and lemma 1.4 (ii) -/

-- set_option profiler true

universe u

open CategoryTheory IsLocalRing Deformation Function IsSmallExtension

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} {p : B ⟶ A} (h : Surjective p.hom)

variable (p) in
/-- A morphism `p` in `ArtinResAlg Λ` is *essential* if for any morphism `q` such that
`q ≫ p` is surjective, `q` is surjective -/
def IsEssential : Prop :=
  ∀ (C : ArtinResAlg Λ) (q : C ⟶ B), Surjective (q ≫ p).hom → Surjective q.hom

omit [IsLocalRing Λ] in
lemma smallext_not_inj : IsSmallExtension p → ¬ Injective p.hom := by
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
        apply AlgEquiv.apply_symm_apply equiv
    have : Surjective (p.hom.restrictDomain q.hom.range) := by
      intro y
      obtain ⟨x, hx⟩ := h1 y
      use ⟨q.hom x, ?_⟩
      · simpa using hx
      · simp
    have le1 : length Λ A ≤ length Λ q.hom.range := length_le_of_surjective
      (p.hom.restrictDomain q.hom.range) this
    apply bijective_of_eq_finite_length_of_surjective
      (p.hom.restrictDomain q.hom.range).toLinearMap this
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
    apply smallext_not_inj hsmall
    have : Injective (s ≫ p).hom := by rw [hs]; exact fun ⦃a₁ a₂⦄ a ↦ a
    exact Injective.of_comp_right this hc

section ProArtin

omit [IsLocalRing Λ] in
lemma proartin_hom_surj {C : ProArtinResAlg Λ} (essen : IsEssential p)
    (q : C ⟶ inclusionFunctor.obj B) (h : Surjective (q ≫ inclusionFunctor.map p).hom) :
    Surjective q.hom := by
  rw [← proartin_to_artin_fac_comp q] at h ⊢
  simp only [inclusionFunctor_obj_carrier, Category.assoc, ProArtinResAlg.hom_comp,
    inclusionFunctor_map_hom, AlgHom.coe_comp] at h
  apply Surjective.of_comp at h
  rw [← AlgHom.coe_comp, ← ArtinResAlg.hom_comp] at h
  apply essen at h
  apply Surjective.comp h
  apply proartin_quot_mk_surjective

end ProArtin

-- #min_imports
