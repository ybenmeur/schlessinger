/- from FLT -/

import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Schlessinger.Mathlib.RingTheory.LocalRing.AlgHom.Basic
import Mathlib.Logic.Function.Defs
import Schlessinger.Mathlib.RingTheory.LocalRing.FLTDefs

set_option linter.style.header false

open Function

variable (𝓞 : Type*)
  [CommRing 𝓞]

local notation3:max "𝓴" 𝓞 => (IsLocalRing.ResidueField 𝓞)

variable (A : Type*) [CommRing A] [Algebra 𝓞 A] [IsLocalRing A]

/--
`IsResidueAlgebra 𝓞` indicates that `A` `[Algebra 𝓞 A]` has the same residue field as `𝓞`.
It is sufficient for the natural map 𝓞 to 𝓴 A to be surjective. The actual `≃+*` between residue
fields is given in `IsResidueAlgebra.ringEquiv`.
-/
class IsResidueAlgebra : Prop where
  isSurjective' : Surjective (algebraMap 𝓞 (𝓴 A))

namespace IsResidueAlgebra

variable [IsResidueAlgebra 𝓞 A]

lemma isSurjective : Surjective (algebraMap 𝓞 (𝓴 A)) := isSurjective'

lemma algebraMap_surjective : Surjective (algebraMap 𝓞 (𝓴 A)) := isSurjective'

instance [IsLocalRing 𝓞] : IsResidueAlgebra 𝓞 𝓞 where
  isSurjective' := IsLocalRing.residue_surjective

instance [IsLocalRing 𝓞] : IsLocalHom (algebraMap 𝓞 A) := by
  apply ((IsLocalRing.local_hom_TFAE _).out 0 4).mpr
  have : RingHom.ker (algebraMap 𝓞 (𝓴 A)) = IsLocalRing.maximalIdeal 𝓞 := by
    apply IsLocalRing.eq_maximalIdeal
    exact RingHom.ker_isMaximal_of_surjective _ (isSurjective _ _)
  rw [← this]
  have : RingHom.ker (algebraMap A (𝓴 A)) = IsLocalRing.maximalIdeal A := by
    apply IsLocalRing.eq_maximalIdeal
    apply RingHom.ker_isMaximal_of_surjective (algebraMap A (𝓴 A))
    exact Submodule.mkQ_surjective _
  rw [← this]
  rfl

lemma surjective [IsLocalRing 𝓞] : Surjective (algebraMap (𝓴 𝓞) (𝓴 A)) := by
  have hsurj1 := IsLocalRing.residue_surjective (R := 𝓞)
  have hsurj2 := IsResidueAlgebra.isSurjective 𝓞 A
  exact (Function.Surjective.of_comp_iff (algebraMap (𝓴 𝓞) (𝓴 A)) hsurj1).mp hsurj2

lemma algebraMap_bijective [IsLocalRing 𝓞] : Bijective (algebraMap (𝓴 𝓞) (𝓴 A)) := by
  have hsurj1 := IsLocalRing.residue_surjective (R := 𝓞)
  have hsurj2 := IsResidueAlgebra.algebraMap_surjective 𝓞 A
  exact ⟨(algebraMap (𝓴 𝓞) (𝓴 A)).injective,
    (Function.Surjective.of_comp_iff (algebraMap (𝓴 𝓞) (𝓴 A)) hsurj1).mp hsurj2⟩

/--
Ring equivalence between the residue field of `𝓞` and `A`, when `[IsResidueAlgebra 𝓞 A]`
-/
noncomputable def ringEquiv [IsLocalRing 𝓞] : (𝓴 𝓞) ≃+* (𝓴 A) := RingEquiv.ofBijective
  (algebraMap (𝓴 𝓞) (𝓴 A)) ⟨(algebraMap (𝓴 𝓞) (𝓴 A)).injective, surjective 𝓞 A⟩

noncomputable def algEquiv [IsLocalRing 𝓞] : (𝓴 𝓞) ≃ₐ[𝓞] (𝓴 A) where
  __ := ringEquiv 𝓞 A
  map_mul' := by aesop
  map_add' := by aesop
  commutes' := by aesop

variable (B : Type*) [CommRing B] [Algebra 𝓞 B] [IsLocalRing B] [IsLocalHom (algebraMap 𝓞 B)]
  (f : B →ₐ[𝓞] A) [IsLocalHom f]

include f in
omit [IsResidueAlgebra 𝓞 A] [IsLocalHom (algebraMap 𝓞 B)] in
variable {𝓞 A B} in
lemma isResidueAlg_of_localHom [IsResidueAlgebra 𝓞 A] : IsResidueAlgebra 𝓞 B where
  isSurjective' := by
    let g := IsLocalRing.ResidueField.map f.toRingHom
    have a : (algebraMap 𝓞 (𝓴 A)) = g.comp (algebraMap 𝓞 (𝓴 B)) := by
      change (IsLocalRing.residue A).comp (algebraMap 𝓞 A) =
        (g.comp (IsLocalRing.residue B)).comp (algebraMap 𝓞 B)
      simp [g, IsLocalRing.ResidueField.map_comp_residue]
      aesop
    have c := isSurjective 𝓞 A
    rw [a] at c
    simp only [RingHom.coe_comp] at c
    apply Surjective.of_comp_left c (RingHom.injective g)

section Quotient

variable {A} in
omit [IsLocalRing A] in
lemma Ideal.neq_top_of_nontrivial_quotient (I : Ideal A) [nontrivial : Nontrivial (A ⧸ I)]
    : I ≠ ⊤ := Ideal.Quotient.zero_ne_one_iff.mp zero_ne_one

variable {A} in
lemma residue_of_quot_surjective (I : Ideal A) [Nontrivial (A ⧸ I)] :
    Surjective (algebraMap (𝓴 A) (𝓴 (A ⧸ I))) := by
  change Surjective (Ideal.quotientMap _ _ (by
    intro nu hnu
    -- have : ¬IsUnit (Ideal.Quotient.mk I nu) := by
    --   by_contra hfnu
    --   exact hnu ((IsLocalHom.quotient_mk I).map_nonunit nu hfnu)
    simp_all only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, not_false_eq_true,
      Ideal.Quotient.algebraMap_eq, Ideal.mem_comap, map_mem_nonunits_iff]
  ))
  exact Ideal.quotientMap_surjective (Ideal.Quotient.mk_surjective)

instance quotient (I : Ideal A) [Nontrivial (A ⧸ I)] : IsResidueAlgebra 𝓞 (A ⧸ I) where
  isSurjective' := by
    have h : (algebraMap (𝓴 A) (𝓴 (A ⧸ I))) ∘ (algebraMap 𝓞 (𝓴 A)) = algebraMap 𝓞 (𝓴 (A ⧸ I)) := by
      aesop
    rw [← h]
    exact Function.Surjective.comp (residue_of_quot_surjective I)
      (IsResidueAlgebra.isSurjective 𝓞 A)

instance : IsResidueAlgebra 𝓞 (IsLocalRing.ResidueField A) := quotient _ _ _

end Quotient

section Relative

variable {𝓞 A} {B : Type*} [CommRing B] [Algebra 𝓞 B] [IsLocalRing B] [IsResidueAlgebra 𝓞 B]

lemma of_restrictScalars [Algebra A B] [isScalarTower : IsScalarTower 𝓞 A B]
    [isLocalHom : IsLocalHom (algebraMap A B)] : IsResidueAlgebra A B where
  isSurjective' := by
    have h : algebraMap A (𝓴 B) = (algebraMap (𝓴 A) (𝓴 B)) ∘ (IsLocalRing.residue A) := by aesop
    rw [h]
    have hsurj1 : Surjective (algebraMap (𝓴 A) (𝓴 B)) := by
      have hcomp : (algebraMap (𝓴 A) (𝓴 B)) ∘ (algebraMap 𝓞 (𝓴 A)) = (algebraMap 𝓞 (𝓴 B)) := by
        have : (algebraMap A (𝓴 A)) ∘ algebraMap 𝓞 A = algebraMap 𝓞 (𝓴 A) := by aesop
        rw [← this]
        have : (algebraMap A (𝓴 B)) ∘ algebraMap 𝓞 A = algebraMap 𝓞 (𝓴 B) := by
          ext x
          simp [comp_apply, Algebra.algebraMap_eq_smul_one, one_smul]
        aesop
      have hsurj11 : Surjective (algebraMap 𝓞 (𝓴 A)) := IsResidueAlgebra.isSurjective 𝓞 A
      have hsurj12 : Surjective (algebraMap 𝓞 (𝓴 B)) := IsResidueAlgebra.isSurjective 𝓞 B
      rw [← hcomp] at hsurj12
      exact (Surjective.of_comp_iff (algebraMap (𝓴 A) (𝓴 B)) hsurj11).mp hsurj12
    have hsurj2 : Surjective (IsLocalRing.residue A) := (IsLocalRing.residue_surjective (R := A))
    exact Function.Surjective.comp hsurj1 hsurj2

end Relative

end IsResidueAlgebra

namespace IsResidueAlgebra

open IsLocalRing

variable {A} [IsResidueAlgebra 𝓞 A]

lemma exists_sub_mem_maximalIdeal (r : A) : ∃ a, r - algebraMap 𝓞 A a ∈ maximalIdeal _ := by
  obtain ⟨a, ha⟩ := IsResidueAlgebra.algebraMap_surjective 𝓞 _ (residue _ r)
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  exact ha.symm

/-- For an `r : A`, this is an arbitrary choice of `x : 𝓞` such that `r ≡ x (mod 𝔪_A)`. -/
noncomputable
def preimage (r : A) : 𝓞 := (exists_sub_mem_maximalIdeal 𝓞 r).choose

lemma preimage_spec (r : A) : r - algebraMap 𝓞 A (preimage 𝓞 r) ∈ maximalIdeal _ :=
  (exists_sub_mem_maximalIdeal 𝓞 r).choose_spec

lemma residue_preimage (r : A) : residue _ (algebraMap _ _ (preimage 𝓞 r)) = residue _ r :=
  (Ideal.Quotient.eq.mpr (preimage_spec 𝓞 r)).symm

variable [IsLocalRing 𝓞] [IsLocalHom (algebraMap 𝓞 A)] in
lemma residue_preimage_eq_iff {r : A} {a} :
    residue _ (preimage 𝓞 r) = a ↔ residue _ r = ResidueField.map (algebraMap 𝓞 A) a := by
  rw [← (IsResidueAlgebra.algebraMap_bijective 𝓞 A).1.eq_iff]
  erw [ResidueField.map_residue] -- IsLocalRing.ResidueField.instAlgebra needs a def lemma
  rw [residue_preimage]
  rfl

variable [IsLocalRing 𝓞] [IsLocalHom (algebraMap 𝓞 A)] in
lemma residue_preimage_map {B : Type*} [CommRing B] [Algebra 𝓞 B] [IsLocalRing B] [IsResidueAlgebra 𝓞 B]
    (f : A →ₐ[𝓞] B) [IsLocalHom f] (x : A) :
    residue _ (preimage 𝓞 x) = residue _ (preimage 𝓞 (f x)) := by
  rw [residue_def, residue_def, Ideal.Quotient.eq.mpr]
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  rw [← isUnit_map_iff (algebraMap 𝓞 A)]
  rw [← isUnit_map_iff f]
  simp only [← mem_maximalIdeal, ← mem_nonunits_iff]
  have hx := preimage_spec 𝓞 x
  simp only [mem_maximalIdeal, mem_nonunits_iff] at hx
  rw [← isUnit_map_iff f] at hx
  simp only [← mem_maximalIdeal, ← mem_nonunits_iff] at hx
  rw [map_sub] at hx
  have hfx := preimage_spec 𝓞 (f x)
  convert Ideal.sub_mem _ hfx hx
  simp

end IsResidueAlgebra
