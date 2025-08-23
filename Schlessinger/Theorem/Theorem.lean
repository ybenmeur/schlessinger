import Schlessinger.Theorem.Proof1

-- set_option linter.style.header false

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


lemma Schlessinger2_H1 (h : ∃ x, IsHull F x) : H1 F where
  cond f g hg _ := by
    rw [← pullbackComparison_spec_surj_iff]
    obtain ⟨ξ, ⟨h1, h2⟩⟩ := h
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨u, hu⟩ := surj_of_smooth h1 _ x
    specialize h1 g hg
    rw [smooth_def_map_surj_iff] at h1
    obtain ⟨v, ⟨hv, hv'⟩⟩ := h1 (u ≫ inclusionFunctor.map f) y (by simp_all)
    -- show that the inclusionFunctor.obj pullback is also pullback in ProArtinResAlg
    have : (hR ξ.fst).obj (pullbackinC f g) := sorry
    have this1 : this ≫ inclusionFunctor.map (fstinC _ _) = u := sorry
    have this2 : this ≫ inclusionFunctor.map (sndinC _ _) = v := sorry
    use (nattrans_of F ξ.snd).app _ this
    ext
    · simp [pullbackComparison_spec_fst]
      rwa [← nattrans_of_comp_artinhom, this1]
    · simp [pullbackComparison_spec_snd]
      rwa [← nattrans_of_comp_artinhom, this2]

lemma h2_from_h1 [H1 F] : (∀ (A : ArtinResAlg Λ),
    Injective (pullbackComparison_spec F (A.toResidueField) (dualNumber_C.toResidueField))) →
    H2 F := sorry


theorem Schlessinger2 (h : ∃ x, IsHull F x) :
    H1 F ∧ H2 F ∧ ((_ : H2 F) → H3 F) := by
  constructor
  · apply Schlessinger2_H1 h
  · constructor
    · have := Schlessinger2_H1 h
      apply h2_from_h1
      intro A x1 x2 h12
      obtain ⟨ξ, ⟨h1, h2⟩⟩ := h
      set a := F.map (fstinC _ _) x1
      set e := F.map (sndinC _ _) x1
      have h12snd := h12
      apply_fun Prod.fst ∘ Subtype.val at h12
      simp [pullbackComparison_spec_fst] at h12
      apply_fun Prod.snd ∘ Subtype.val at h12snd
      simp [pullbackComparison_spec_snd] at h12snd
      obtain ⟨u, hu⟩ := surj_of_smooth h1 _ a
      specialize h1 (fstinC A.toResidueField dualNumber_C.toResidueField) ?_
      · sorry
      · rw [smooth_def_map_surj_iff] at h1
        obtain ⟨v1, ⟨hv1, hv1'⟩⟩ := h1 u x1 (by simp_all [a])
        obtain ⟨v2, ⟨hv2, hv2'⟩⟩ := h1 u x2 ((by simp_all [a]))
        rw [← hv1', ← hv2']
        apply congrArg
        simp [hR]
        suffices v1 ≫ inclusionFunctor.map (fstinC _ _) = v2 ≫ inclusionFunctor.map (fstinC _ _)
          ∧ v1 ≫ inclusionFunctor.map (sndinC _ _) = v2 ≫ inclusionFunctor.map (sndinC _ _) by
          sorry
        simp_all [hR]
        apply injective_of_mono ((nattrans_of F ξ.snd).app _)
        simp_all
    · obtain ⟨x, smooth, isotf⟩ := h
      intro h2
      refine Module.Finite.equiv ?_ (M:=tangentSpace (hR x.1))
      apply LinearEquiv.ofBijective (nattrans_isLinear (nattrans_of F x.2) _).mk'
      dsimp [IsLinearMap.mk']
      constructor
      · apply injective_of_mono
      · apply surjective_of_epi

open rk215 in
variable (F) in
theorem Schlessinger3 [H1 F] [H2 F] [H3 F] [H4 F] :
    ∃ x, Prorepresents F x := by
  obtain ⟨x, hx⟩ := Schlessinger1 F
  use x
  rw [Prorepresents, NatTrans.isIso_iff_isIso_app]
  intro X
  refine IsSmallExtension.obj_induction X ?_ ?_ ?_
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

-- #min_imports
