import Schlessinger.Theorem.Defs
import Schlessinger.Theorem.Lemmas
import Schlessinger.RelativeCotangentSpace.MvPowerSeries

noncomputable section

set_option linter.style.header false

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]

local notation "tsze" => TrivSqZeroExt
local notation3 "k" => (ResidueField Λ)

variable (F : ArtinResAlg Λ ⥤ Type u) [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

namespace proof1

variable (r : ℕ)

local notation "S" => MvPowerSeries (Fin r) Λ

local notation "J2" => denom_ideal Λ S

instance : QuotInC J2 where
  nontrivial := by
    apply Submodule.Quotient.nontrivial_of_lt_top
    suffices J2 ≤ maximalIdeal S by
      apply lt_of_le_of_lt this
      rw [lt_top_iff_ne_top]
      apply Ideal.IsMaximal.ne_top
      exact maximalIdeal.isMaximal S
    apply sup_le
    · apply Ideal.pow_le_self
      decide
    · rw [Ideal.map_le_iff_le_comap]
      intro x
      simp
  maxideal_le' := ⟨2, by simp⟩

def exists_xi2 : ∃ x : F.obj (quot_C Λ J2), IsIso ((coyonedaEquiv.symm x).app dualNumber_C) := sorry

def indStepSet1 (Jq : QuotCIdeal S) : Set (Ideal S) :=
  {J | (maximalIdeal S) * Jq.ideal ≤ J ∧ J ≤ Jq.ideal}

instance (Jq : QuotCIdeal S) (J : indStepSet1 r Jq) : QuotInC J.val where
  nontrivial := sorry
  maxideal_le' := sorry

def indStepSet2 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) : Set (indStepSet1 r Jq) :=
  {J | ∃ y : F.obj (quot_C Λ J.val), F.map (transitionmap_C Λ J.prop.2) y = x}

#help term "↪o"
#check OrderEmbedding

instance (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) : Nonempty (indStepSet2 F r Jq x) := by
  refine ⟨⟨Jq.ideal, ?_⟩, ?_⟩
  · constructor
    · exact Ideal.mul_le_left
    · rfl
  · refine ⟨x, ?_⟩
    simp only [transitionmap_C_self, CategoryTheory.Functor.map_id, types_id_apply]

lemma indStepExists (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    ∃ J : indStepSet2 F r Jq x, ∀ I : indStepSet2 F r Jq x,
      J.val.val ≤ I.val.val := sorry

def inddef (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    Σ J : QuotCIdeal S, F.obj (quot_C Λ J.ideal) :=
  let J := (indStepExists F r Jq x).choose
  let y := J.prop.choose
  ⟨⟨J, inferInstance⟩, y⟩

lemma inddef_2 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    (inddef F r Jq x).1.ideal ≤ Jq.ideal := (indStepExists F r Jq x).choose.1.2.2

lemma inddef_1 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    (maximalIdeal S) * Jq.ideal ≤ (inddef F r Jq x).1.ideal := (indStepExists F r Jq x).choose.1.2.1

lemma inddef_3 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    F.map (transitionmap_C Λ (inddef_2 _ _ _ _)) (inddef F r Jq x).2 = x :=
  (indStepExists F r Jq x).choose.prop.choose_spec

def pairs : ℕ → Σ J : QuotCIdeal S, F.obj (quot_C Λ J.ideal)
| 0 => ⟨⟨J2, inferInstance⟩, (exists_xi2 F r).choose⟩
| n + 1 => inddef F r (pairs n).1 (pairs n).2

@[simp]
lemma pairs_0_ideal : (pairs F r 0).fst.ideal = J2 := rfl

lemma maxideal_le (n : ℕ) : (maximalIdeal S) ^ (n + 2) ≤ (pairs F r n).1.ideal := by
  induction' n with n hn
  · simp
  · rw [add_assoc, add_comm, add_assoc, pow_add, pow_one, add_comm]
    apply le_trans (Ideal.mul_mono_right hn)
    apply inddef_1

lemma tangentiso : IsIso ((coyonedaEquiv.symm (pairs F r 0).2).app dualNumber_C) :=
  (exists_xi2 F r).choose_spec

def ideal := iInf (fun n ↦ (pairs F r n).1.ideal)

instance : Nontrivial (S ⧸ (ideal F r)) := by
  apply Submodule.Quotient.nontrivial_of_lt_top
  apply lt_of_le_of_lt (iInf_le _ 0)
  rw [lt_top_iff_ne_top]
  apply IsResidueAlgebra.Ideal.neq_top_of_nontrivial_quotient

instance : IsComplete (S ⧸ (ideal F r)) := sorry

abbrev R : ProArtinResAlg Λ := .of Λ (S ⧸ (ideal F r))

def procouple : Procouple F where
  fst := R F r
  snd := by
    apply (Types.limitEquivSections _).invFun
    sorry

end proof1
