import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Schlessinger.IsResidueAlgebra
import Schlessinger.Mathlib.Order.Hom.Basic
import Schlessinger.Mathlib.RingTheory.Length

set_option linter.style.header false
-- set_option profiler true

universe u v

open IsLocalRing

namespace Deformation

section

variable (Λ A : Type*) [CommRing Λ] [CommRing A] [Algebra Λ A] [IsLocalRing A]

section length

variable (M : Type*) [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M]

@[stacks 06GG]
lemma length_tower :
    Module.length A M * Module.length Λ (ResidueField A) = Module.length Λ M := by
  generalize h : Module.length A M = n
  induction' n with a
  · have : Module.length Λ (ResidueField A) ≠ 0 := by
      intro h
      rw [Module.length_eq_zero_iff] at h
      nontriviality (ResidueField A)
      exact false_of_nontrivial_of_subsingleton (ResidueField A)
    have := h ▸ Module.length_le_of_tower Λ A M
    simp_all only [ne_eq, top_le_iff, not_false_eq_true, ENat.top_mul]
  · have h'' : Module.length A M ≠ ⊤ := h ▸ ENat.coe_ne_top a
    have := Module.length_ne_top_iff.mp h''
    induction' this with N  _ _ _ M _ _ N h1 h2 h3 generalizing Λ a
    · simp [Module.length_eq_zero, ← h]
    · have h4 := Module.length_eq_add_of_exact N.subtype N.mkQ
        N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      have h4' := Module.length_eq_add_of_exact
        (N.restrictScalars Λ).subtype (N.restrictScalars Λ).mkQ
        (N.restrictScalars Λ).subtype_injective (N.restrictScalars Λ).mkQ_surjective
        (LinearMap.exact_subtype_mkQ (N.restrictScalars Λ))
      simp_all only [(Submodule.Quotient.restrictScalarsEquiv _ _).length_eq,
        Module.length_eq_one]
      rw [← h, ← lt_top_iff_ne_top] at h''
      set b := (Module.length A ↥N).lift (ENat.add_lt_top.mp h'').left
      have h5 := h3 Λ b (ENat.coe_lift _ _).symm (ENat.coe_ne_top b)
      have h6 : Module.length Λ (M ⧸ N) = Module.length Λ (ResidueField A) := by
        obtain ⟨I, hi, hi'⟩ := isSimpleModule_iff_quot_maximal.mp h1
        rw [isMaximal_iff] at hi
        have x := (Classical.choice hi')
        have y := (Submodule.quotEquivOfEq _ _ hi)
        apply LinearEquiv.length_eq
        exact (x ≪≫ₗ y).restrictScalars _
      simp [b] at h5
      rw [← h, add_mul, one_mul, h6, h5]
      rfl

-- it would be enough to have this be ≠ ⊤, which should need less hypotheses
@[simp]
lemma length_residue [IsLocalRing Λ] [IsResidueAlgebra Λ A] :
    Module.length Λ (ResidueField A) = 1 := by
  rw [← (IsResidueAlgebra.algEquiv Λ A).toLinearEquiv.length_eq]
  rw [Module.length_eq_one_iff]
  unfold ResidueField
  rw [isSimpleModule_iff_isCoatom]
  exact Ideal.IsMaximal.out

lemma length_eq [IsLocalRing Λ] [IsResidueAlgebra Λ A] :
    Module.length A M = Module.length Λ M := by
  have := length_tower Λ A M
  simpa using this

end length

open Submodule

variable {A} in
lemma decomposition [IsResidueAlgebra Λ A] (a : A) : ∃ a₁ : Λ,
    ∃ a₂ ∈ maximalIdeal A, (algebraMap Λ A) a₁ + a₂ = a := by
  obtain ⟨x, hx⟩ := IsResidueAlgebra.isSurjective Λ A (residue A a)
  let z := (algebraMap Λ A x)
  refine ⟨x, (a - z), ?_, ?_⟩
  · rw [← residue_eq_zero_iff, map_sub, ← hx]
    exact sub_self ((algebraMap Λ (ResidueField A)) x)
  · abel

lemma isNilpotent_maximalIdeal [IsArtinianRing A] : IsNilpotent (maximalIdeal A) := by
  rw [← jacobson_eq_maximalIdeal ⊥ top_ne_bot.symm]
  apply IsArtinianRing.isNilpotent_jacobson_bot

variable {Λ} {A} {B : Type*} [CommRing B] [Algebra Λ B] [IsLocalRing B]
  (f : A →ₐ[Λ] B) {F : Type*} [FunLike F A B] [RingHomClass F A B] (g : F)

lemma isNilpotent_mem_maximalIdeal [IsArtinianRing A] {x : A} (h : x ∈ maximalIdeal A) :
    IsNilpotent x := by
  obtain ⟨n, hn⟩ := isNilpotent_maximalIdeal A
  use n
  suffices x ^ n ∈ maximalIdeal A ^ n by
    rwa [hn] at this
  apply pow_mem_pow _ h

-- because `𝔪 A` is the nilpotent elements
instance [IsArtinianRing A] : IsLocalHom f := by
  suffices IsLocalHom f.toRingHom by apply AlgHom.isLocalHom_of_isLocalHom_toRingHom
  apply ((IsLocalRing.local_hom_TFAE _).out 0 3).mpr
  rw [← jacobson_eq_maximalIdeal ⊥ top_ne_bot.symm, IsArtinianRing.jacobson_eq_radical]
  intro _ hx
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact fun h ↦ h.not_isNilpotent (IsNilpotent.map hx f)

variable [IsLocalHom f] [IsLocalHom g]

/-- If `f` is a local homomorphism, then `f (𝔪 X) ≤ 𝔪 Y`. -/
lemma comap_maximalIdeal : (maximalIdeal A) ≤ (maximalIdeal B).comap f := by
  intro x hx
  simp_all

def maximalIdeal_map :
    (maximalIdeal A) →ₗ[Λ] (maximalIdeal B) :=
  f.toLinearMap.restrict (p:=(maximalIdeal A).restrictScalars Λ)
    (q:=(maximalIdeal B).restrictScalars Λ) (comap_maximalIdeal f)

@[simp]
lemma maximalIdeal_map_apply (x : maximalIdeal A) : (maximalIdeal_map f x).1 = f x := rfl

/-- If `f` is a local homomorphism, then `f (𝔪 X ^ n) ≤ 𝔪 Y ^ n`. -/
lemma comap_maximalIdeal_pow (n) : (maximalIdeal A) ^ n ≤ ((maximalIdeal B) ^ n).comap f := by
  apply le_trans _ (Ideal.le_comap_pow f n)
  apply pow_left_mono
  apply comap_maximalIdeal

/-- if needed `n` is such that (`maximalIdeal B ^ n = 0`) -/
lemma maxideal_pow_le_ker_of_artinian [IsArtinianRing B] :
    ∃ n, (maximalIdeal A) ^ n ≤ RingHom.ker f := by
  obtain ⟨n, hn⟩ := isNilpotent_maximalIdeal B
  rw [RingHom.ker_eq_comap_bot, bot_eq_zero, ← hn]
  use n
  exact comap_maximalIdeal_pow f n

end

section ideals

def relIsoQuotient {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] : Ideal (R ⧸ I) ≃o { J : Ideal R // I ≤ J } :=
  OrderIso.trans (Ideal.relIsoOfSurjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
    (OrderIso.setCongr _ _ (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]))

lemma isartinianring_quotient_iff_wellfounded_subtype (R : Type*) [Ring R] (I : Ideal R)
    [I.IsTwoSided] : IsArtinianRing (R ⧸ I) ↔ WellFoundedLT { p // I ≤ p } := by
  rw [isArtinianRing_iff, IsArtinian]
  -- have e := Ideal.relIsoOfSurjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have e := relIsoQuotient I
  -- exact ⟨fun _ ↦ e.symm.toOrderEmbedding.wellFoundedLT, fun _ ↦ e.toOrderEmbedding.wellFoundedLT⟩
  exact e.wellFoundedLT_congr

instance (R : Type*) [Ring R] (I : Ideal R)
    [I.IsTwoSided] [IsArtinianRing (R ⧸ I)] : WellFoundedLT { p // I ≤ p } := by
  rwa [← isartinianring_quotient_iff_wellfounded_subtype]

end ideals

lemma isArtinian_of_noetherian_nilpotent (X : Type*) [CommRing X] [IsLocalRing X]
    [IsNoetherianRing X] (h : IsNilpotent (maximalIdeal X)) : IsArtinianRing X := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨inferInstance, ?_⟩
  rw [Ring.krullDimLE_zero_iff]
  intro I hI
  rw [IsLocalRing.isMaximal_iff]
  apply le_antisymm
  · apply IsLocalRing.le_maximalIdeal
    exact Ideal.IsPrime.ne_top hI
  · intro x hx
    rw [← hI.radical]
    apply Ideal.radical_mono bot_le
    obtain ⟨n, hn⟩ := h
    use n
    have : x ^ n ∈ (maximalIdeal X) ^ n := Ideal.pow_mem_pow hx _
    simpa [hn] using this

-- #min_imports
