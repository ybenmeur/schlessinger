import Schlessinger.Theorem.Defs
import Schlessinger.Theorem.Lemmas
import Schlessinger.RelativeCotangentSpace.MvPowerSeries

noncomputable section

universe u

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
  lt_top := by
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
  lt_top := lt_of_le_of_lt J.prop.2 QuotInC.lt_top
  maxideal_le' := by
    obtain ⟨n, hn⟩ := QuotInC.maxideal_le Jq.ideal
    use n + 1
    apply le_trans _ J.prop.1
    apply le_trans _ (Ideal.mul_mono_right hn)
    rw [pow_add, pow_one, mul_comm]

def indStepSet2 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) : Set (indStepSet1 r Jq) :=
  {J | ∃ y : F.obj (quot_C Λ J.val), F.map (transitionmap_C Λ J.prop.2) y = x}

def embed (Jq : QuotCIdeal S) :
    (indStepSet1 r Jq) ↪o { p // maximalIdeal S * Jq.ideal ≤ p } where
  toFun J := ⟨J.val, J.prop.1⟩
  inj' := by aesop_cat
  map_rel_iff' := by rfl

instance (Jq : QuotCIdeal S) : QuotInC (maximalIdeal S * Jq.ideal) where
  lt_top := lt_of_le_of_lt Ideal.mul_le_left QuotInC.lt_top
  maxideal_le' := by
    obtain ⟨n, hn⟩ := QuotInC.maxideal_le Jq.ideal
    use n + 1
    apply le_trans _ (Ideal.mul_mono_right hn)
    rw [pow_add, pow_one, mul_comm]

instance (Jq : QuotCIdeal S) : WellFoundedLT (indStepSet1 r Jq) :=
  (embed r Jq).wellFoundedLT

omit [PreservesLimit (Functor.empty (ArtinResAlg Λ)) F] in
lemma nonempty (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) : Set.Nonempty (indStepSet2 F r Jq x) := by
  refine ⟨⟨Jq.ideal, ?_⟩, ?_⟩
  · constructor
    · exact Ideal.mul_le_left
    · rfl
  · refine ⟨x, ?_⟩
    simp only [transitionmap_C_self, CategoryTheory.Functor.map_id, types_id_apply]

variable {F r} in
def intersection_stable {Jq : QuotCIdeal S} {x : F.obj (quot_C Λ Jq.ideal)}
    (J K : indStepSet2 F r Jq x) : indStepSet2 F r Jq x where
  val := ⟨J ⊓ K, ⟨le_inf J.val.prop.1 K.val.prop.1, inf_le_of_left_le J.val.prop.2⟩⟩
  property := by
    simp only [indStepSet2, Set.mem_setOf_eq]
    -- simp only [quot_C.eq_1, transitionmap_C.eq_1, transitionmap'_lambda.eq_1, transitionmap'.eq_1,
      -- transitionmap_C, transitionmap'_lambda, transitionmap']
    -- all these are bad simps
    sorry

omit [PreservesLimit (Functor.empty (ArtinResAlg Λ)) F] in
lemma indStepExists (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    ∃ J ∈ indStepSet2 F r Jq x, ∀ I : indStepSet2 F r Jq x,
      J.val ≤ I.val := by
  obtain ⟨J, mem, min⟩ := wellFounded_lt.has_min _ (nonempty F r Jq x)
  refine ⟨J, ⟨mem, fun I ↦ ?_⟩⟩
  apply le_of_inf_eq
  apply eq_of_le_of_not_lt inf_le_left
  let x := intersection_stable ⟨J, mem⟩ I
  convert min x.1 x.2

def inddef (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    Σ J : QuotCIdeal S, F.obj (quot_C Λ J.ideal) :=
  let P := indStepExists F r Jq x
  let J := P.choose
  let y := P.choose_spec.1.choose
  ⟨⟨J, inferInstance⟩, y⟩

omit [PreservesLimit (Functor.empty (ArtinResAlg Λ)) F]
lemma inddef_2 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    (inddef F r Jq x).1.ideal ≤ Jq.ideal := (indStepExists F r Jq x).choose.2.2

lemma inddef_1 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    (maximalIdeal S) * Jq.ideal ≤ (inddef F r Jq x).1.ideal := (indStepExists F r Jq x).choose.2.1

lemma inddef_3 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    F.map (transitionmap_C Λ (inddef_2 _ _ _ _)) (inddef F r Jq x).2 = x :=
  (indStepExists F r Jq x).choose_spec.1.choose_spec

def pairs : ℕ → Σ J : QuotCIdeal S, F.obj (quot_C Λ J.ideal)
| 0 => ⟨⟨J2, inferInstance⟩, (exists_xi2 F r).choose⟩
| n + 1 => inddef F r (pairs n).1 (pairs n).2

@[simp]
lemma pairs_0_ideal : (pairs F r 0).fst.ideal = J2 := rfl

abbrev ideals (n) := (pairs F r n).1.ideal

variable {F r} in
lemma pairs_antitone : Antitone (ideals F r) := by
  intro m n hmn
  rw [@le_iff_exists_add] at hmn
  obtain ⟨c, rfl⟩ := hmn
  induction' c with c hc
  · simp_all only [add_zero, le_refl]
  · apply le_trans _ hc
    apply inddef_2

@[simp]
lemma pairs_compatible (m n : ℕ) (hnm : n ≤ m) :
    F.map (transitionmap_C Λ (pairs_antitone hnm)) (pairs F r m).snd = (pairs F r n).snd := by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hnm
  induction' c with c hc
  · simp only [Nat.add_zero, transitionmap_C_self, FunctorToTypes.map_id_apply]
  · have h1 : n ≤ n + c := by omega
    have h2 : n + c ≤ n + c + 1 := by omega
    rw [← hc h1]
    simp only [pairs, Nat.add_eq]
    rw [← transitionmap_C_comp _ (pairs_antitone h2) (pairs_antitone h1),
      FunctorToTypes.map_comp_apply, inddef_3]

lemma maxideal_le (n : ℕ) : (maximalIdeal S) ^ (n + 2) ≤ (pairs F r n).1.ideal := by
  induction' n with n hn
  · simp
  · rw [add_assoc, add_comm, add_assoc, pow_add, pow_one, add_comm]
    apply le_trans (Ideal.mul_mono_right hn)
    apply inddef_1

instance tangentiso : IsIso ((coyonedaEquiv.symm (pairs F r 0).2).app dualNumber_C) :=
  (exists_xi2 F r).choose_spec

def ideal := iInf (ideals F r)

instance : Nontrivial (S ⧸ (ideal F r)) := by
  apply Submodule.Quotient.nontrivial_of_lt_top
  apply lt_of_le_of_lt (iInf_le _ 0)
  rw [lt_top_iff_ne_top]
  apply IsResidueAlgebra.Ideal.neq_top_of_nontrivial_quotient

instance : IsComplete (S ⧸ (ideal F r)) := sorry

abbrev R : ProArtinResAlg Λ := .of Λ (S ⧸ (ideal F r))

variable [IsComplete Λ]

def procouple : Procouple F where
  fst := R F r
  snd := by
    -- need another iso
    -- this is `limit (inversediagram (R F r) ⋙ F)`
    -- replace with `limit (inversediagramJ (R F r) (fun n ↦ (pairs F r n).1) ⋙ F)`
    suffices limit (inversediagramJ (.of Λ S) (ideals F r) pairs_antitone ⋙ F) by
      sorry
    apply (Types.limitEquivSections _).invFun
    refine ⟨fun j ↦ (pairs F r j.unop).2, ?_⟩
    simp only [Functor.comp_obj, inversediagramJ_obj, Functor.sections,
      Functor.comp_map, inversediagramJ_map, Set.mem_setOf_eq]
    rintro ⟨m⟩ ⟨n⟩ hnm
    apply pairs_compatible
    exact le_of_op_hom hnm

@[simp]
lemma procouple_fst : (procouple F r).fst = R F r := rfl

local notation3 "ξ" => (procouple F r).snd

instance prop2 : IsIso ((nattrans_of F (procouple F r).snd).app dualNumber_C) := sorry

lemma prop1 : IsSmooth (nattrans_of F (procouple F r).snd) := by
  rw [isSmooth_iff]
  intro A' A p surj small
  rw [smooth_def_map_surj_iff]
  intro u η comm
  simp [hR] at u
  sorry

def hull : Hull F where
  x := procouple F r
  prop := ⟨prop1 F r, prop2 F r⟩

end proof1
