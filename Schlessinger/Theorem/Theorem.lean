import Schlessinger.Theorem.Defs
import Schlessinger.Theorem.Lemmas
import Schlessinger.Theorem.Proof1
import Schlessinger.RelativeCotangentSpace.MvPowerSeries

set_option linter.style.header false

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [IsComplete Λ]

local notation "k" => (ResidueField Λ)

variable {F : ArtinResAlg Λ ⥤ Type u} [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

variable (F) in
theorem Schlessinger1 [H1 F] [H2 F] [H3 F] : ∃ x, IsHull F x :=
  ⟨_, proof1.ishull F⟩

-- -- maybe rephrase things to get an instance?
-- lemma Schlessinger2' (h : ∃ x, IsHull F x) : H2 F := by
--   sorry

theorem Schlessinger2 (h : ∃ x, IsHull F x) :
    -- have := Schlessinger2' h
    H1 F ∧ H2 F ∧ ((_ : H2 F) → H3 F) := by
  sorry

open rk215 in
variable (F) in
theorem Schlessinger3 [H1 F] [H2 F] [H3 F] [H4 F] :
    ∃ x, Prorepresents F x := by
  obtain ⟨x, hx⟩ := Schlessinger1 F
  use x
  rw [Prorepresents, NatTrans.isIso_iff_isIso_app]
  intro X
  refine IsSmallExtension.induction X ?_ ?_ ?_
  · rw [isIso_iff_bijective]
    apply Unique.bijective
  · intro A B i hB
    apply IsIso.of_isIso_fac_right (g:=F.map i.hom) (hh:=?_)
    rw [← NatTrans.naturality]
    infer_instance
  · intro A B p small ih
    rw [isIso_iff_bijective]
    constructor
    · intro x1 x2 h12
      have com : (hR _).map p x1 = (hR _).map p x2 := by
        apply_fun ((nattrans_of F x.snd).app B)
        · simp only [← types_comp_apply ((hR x.fst).map p) ((nattrans_of F x.snd).app B),
          NatTrans.naturality]
          simp_all
        · apply injective_of_mono
      obtain ⟨⟨x1', σ⟩, hσ⟩ := (action_bij p _).2 ⟨(x1, x2), com⟩
      have : x1 = x1' := by
        apply_fun fun y ↦ y.val.1 at hσ
        simpa using hσ.symm
      subst this
      have : σ = 0 := by
        have hcomm := appcomm p (nattrans_of F x.snd) (x1, σ)
        have : app2 p (nattrans_of F x.snd) ⟨(x1, x2), com⟩ =
            action p F ((nattrans_of F x.snd).app A x1, 0) := by
          ext
          · simp
          · rw [action_zero]
            simp_all
        rw [hσ] at hcomm
        rw [this] at hcomm
        apply (action_bij _ _).1 at hcomm
        apply_fun Prod.snd at hcomm
        simp at hcomm
        apply_fun (nattrans_of F x.snd).app _
        · rw [hcomm, (nattrans_isLinear _ _).map_zero]
        · have := hx.2
          apply injective_of_mono
      rw [this] at hσ
      apply_fun fun y ↦ y.val.2 at hσ
      rw [action_zero] at hσ
      simp_all
    · apply surj_of_smooth
      exact hx.1

omit [IsNoetherianRing Λ] [IsComplete Λ] in
theorem Schlessinger4 (h : ∃ x, Prorepresents F x) :
    -- have := Schlessinger2' (h.imp (hull_of_prorepresents F))
    H1 F ∧ H2 F ∧ ((_ : H2 F) → H3 F) ∧ H4 F := by
  obtain ⟨x, hx⟩ := h
  have := asIso (nattrans_of F x.snd)
  apply And.intro
  · apply H1.congr this
  · apply And.intro
    · apply H2.congr this
    · apply And.intro
      · intro
        apply H3.congr this
      · apply H4.congr this
