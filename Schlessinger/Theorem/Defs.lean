-- import Schlessinger.Categories.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Schlessinger.Defs.Completion
import Schlessinger.Defs.IsSmooth
import Schlessinger.RelativeCotangentSpace.Defs
import Schlessinger.Theorem.H2
import Schlessinger.RelativeCotangentSpace.Derivations

-- set_option linter.style.header false
-- set_option profiler true

universe u v w


open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ]

local notation3 "k" => (ResidueField Λ)

/-- functor sending `A : ArtinResAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ coyoneda.obj (Opposite.op R)

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of the `F (A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

structure Procouple.Hom (A B : Procouple F) where
  hom : A.1 ⟶ B.1
  comp : F.completion.map hom A.2 = B.2

/-- `nattrans_of` is the canonical (iso)morphism from `F.completion.obj R`
to natural transformations `(hR R) ⟶ F` -/
noncomputable def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F :=
  Functor.whiskerLeft _ (coyonedaEquiv.symm x) ≫ (natiso_completion _).inv

variable {F} in
@[simp]
lemma nattrans_of_comp_artinhom {R : ProArtinResAlg Λ} (x : F.completion.obj R)
    {A B : ArtinResAlg Λ} (u : R ⟶ inclusionFunctor.obj A) (u' : A ⟶ B) :
    (nattrans_of F x).app B (u ≫ inclusionFunctor.map u') = F.map u' ((nattrans_of F x).app A u) := by
  simp [nattrans_of, hR, natiso_completion]

lemma completion_map_quot_mk_eq_pi {A : ProArtinResAlg Λ} (n : ℕ) :
    F.completion.map (proartin_quot_mk (maximalIdeal A ^ n.succ)) ≫ (completion_iso F _).hom =
    limit.π ((inversediagram A) ⋙ F) (Opposite.op n) := by
  rw [← Iso.eq_comp_inv]
  apply limit.hom_ext
  intro j
  simp only [Functor.completion, Nat.succ_eq_add_one, Functor.comp_obj, Functor.completion_map',
    limMap_π, Functor.whiskerRight_app, inversediagram_map_app, inclusionFunctor_obj_carrier,
    Category.assoc]
  rw [completion_iso_inv_π]
  by_cases h : j.unop ≤ n
  · rw [← limit_π_transitionmap_C F (maxideal A) _ n j.unop (antitone_maxideal _ h),
    Category.assoc, ← Functor.map_comp]
    congr
    ext x
    refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
    rfl
  · rw [← limit_π_transitionmap_C F (maxideal A) _ j.unop n (antitone_maxideal _ (le_of_not_ge h)),
    Category.assoc, ← Functor.map_comp]
    congr
    ext x
    refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
    rfl

lemma nattrans_of_proartin_quot_mk {R : ProArtinResAlg Λ} (x : F.completion.obj R) (n : ℕ) :
    (nattrans_of F x).app _ (proartin_quot_mk (maximalIdeal ↑R ^ (n + 1))) =
    limit.π (inversediagram R ⋙ F) (Opposite.op n) x :=
  congrFun (completion_map_quot_mk_eq_pi F n) x

lemma nattrans_of_fac {R : ProArtinResAlg Λ} (x : F.completion.obj R) (A : ArtinResAlg Λ) (n : ℕ)
    (u' : quot_C Λ (maximalIdeal R ^ n.succ) ⟶ A) :
    (nattrans_of F x).app A (proartin_quot_mk _ ≫ inclusionFunctor.map u') =
    F.map u' (limit.π ((inversediagram R) ⋙ F) _ x) := by
  rw [nattrans_of_comp_artinhom, nattrans_of_proartin_quot_mk]

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
abbrev Prorepresents (x : Procouple F) := IsIso (nattrans_of F x.2)

variable [IsLocalRing Λ]

/-- a procouple is a *hull* of `F` if it induces a smooth natural transformation,
which is an isomorphism of the tangent spaces. -/
def IsHull (x : Procouple F) :=
  IsSmooth (nattrans_of F x.2) ∧ IsIso ((nattrans_of F x.2).app dualNumber_C)

-- instance (x : Procouple F) (h : IsHull F x) : IsIso ((nattrans_of F x.2).app dualNumber_C) := h.2

lemma hull_of_prorepresents (x : Procouple F) (h : Prorepresents F x) : IsHull F x where
  left := by
    intro X Y f hf
    apply surjective_of_epi
  right := NatIso.isIso_app_of_isIso (nattrans_of F x.snd) dualNumber_C

section

variable [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

class H1 : Prop where
  cond : ∀ {A A' A'' : ArtinResAlg Λ} (f : A' ⟶ A) (g : A'' ⟶ A),
    Surjective g.hom → IsSmallExtension g → Surjective (pullbackComparison F f g)

-- noncomputable instance [H2 F] : AddCommMonoid (tangentSpace F) := inferInstance

-- noncomputable instance [H2 F] : Module (ResidueField Λ) (tangentSpace F) := inferInstance

abbrev H3 [H2 F] := Module.Finite (ResidueField Λ) (tangentSpace F)

class H4 : Prop where
  cond : ∀ {A A' : ArtinResAlg Λ} (f : A' ⟶ A),
    [IsSmallExtension f] → PreservesLimit (cospan f f) F

attribute [instance] H4.cond

end

section spec

variable {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z)

noncomputable def pullbackComparison_spec : F.obj (pullbackinC f g) ⟶
    Types.PullbackObj (F.map f) (F.map g) :=
  (F.map (pullbackiso f g).inv ≫ pullbackComparison F f g) ≫
    (PullbackCone.IsLimit.equivPullbackObj (pullback.isLimit (F.map f) (F.map g))).toIso.hom

lemma pullbackComparison_spec_surj_iff : Surjective (pullbackComparison_spec F f g) ↔
    Surjective (pullbackComparison F f g) := by
  rw [pullbackComparison_spec]
  simp only [CategoryTheory.types_comp]
  rw [Surjective.of_comp_iff']
  rw [Surjective.of_comp_iff]
  apply surjective_of_epi
  constructor
  · apply injective_of_mono
  · apply surjective_of_epi

variable {F}

lemma pullbackComparison_spec_fst (x : F.obj (pullbackinC f g)) :
    (pullbackComparison_spec F f g x).val.1 = F.map (fstinC _ _) x := by
  have := PullbackCone.IsLimit.equivPullbackObj_apply_fst (pullback.isLimit (F.map f) (F.map g))
    (pullbackComparison F f g (F.map (pullbackiso f g).inv x))
  simp_all [pullbackComparison_spec]
  have := congrFun (pullbackComparison_comp_fst F f g)
    (F.map (pullbackiso f g).inv x)
  rw [← FunctorToTypes.map_comp_apply, pullbackiso_inv_fst] at this
  simpa using this

lemma pullbackComparison_spec_snd (x : F.obj (pullbackinC f g)) :
    (pullbackComparison_spec F f g x).val.2 = F.map (sndinC _ _) x := by
  have := PullbackCone.IsLimit.equivPullbackObj_apply_snd (pullback.isLimit (F.map f) (F.map g))
    (pullbackComparison F f g (F.map (pullbackiso f g).inv x))
  simp_all [pullbackComparison_spec]
  have := congrFun (pullbackComparison_comp_snd F f g)
    (F.map (pullbackiso f g).inv x)
  rw [← FunctorToTypes.map_comp_apply, pullbackiso_inv_snd] at this
  simpa using this

lemma pullbackComparison_spec_surj_of_small [H1 F] (surj : Surjective g.hom)
    [small : IsSmallExtension g] : Surjective (pullbackComparison_spec F f g) := by
  rw [pullbackComparison_spec_surj_iff]
  apply H1.cond _ _ surj small

lemma pullbackComparison_comp {W : ArtinResAlg Λ} (h : W ⟶ Y) :
    pullbackComparison F f (h ≫ g) =
      F.map (pullbackLeftPullbackSndIso f g h).inv ≫
      pullbackComparison F _ h ≫
      pullback.map _ _ (pullback.snd (F.map f) (F.map g)) (F.map h)
        (pullbackComparison F f g) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
      (pullbackLeftPullbackSndIso (F.map f) (F.map g) (F.map h)).hom ≫
      (pullback.congrHom rfl (F.map_comp _ _)).inv := by
  apply pullback.hom_ext
  · simp [-Functor.map_comp, ← F.map_comp]
  · simp [-Functor.map_comp, ← F.map_comp]

lemma pullbackComparison_surj_of_surj [H1 F] (surj : Surjective g.hom) :
    Surjective (pullbackComparison F f g) := by
  revert f
  refine IsSmallExtension.hom_induction g surj ?_ ?_
  · intro A₁ A₂ q a f
    suffices IsIso (pullbackComparison F f q) by
      apply surjective_of_epi
    rw [pullbackComparison]
    apply IsIso.of_isIso_fac_right (g:=pullback.fst (F.map f) (F.map q)) (h:=F.map (pullback.fst f q))
    simp
  · intro A₁ A₂ A₃ q₁ q₂ a a_1 a_2 a_3 f
    rw [pullbackComparison_comp]
    apply Surjective.comp _ (surjective_of_epi _)
    apply Surjective.comp _ (H1.cond _ _ a a_1)
    apply Surjective.comp _ ?_
    apply Surjective.comp _ (surjective_of_epi _)
    apply surjective_of_epi
    apply Surjective.of_comp (g:=(Types.pullbackIsoPullback _ _).inv)
    apply Surjective.of_comp_left (f:=(Types.pullbackIsoPullback _ _).hom)
    · intro y
      obtain ⟨x, hx⟩ := a_3 f y.val.1
      use ⟨(x, y.val.2), by simp [← y.2, ← hx,
        ← types_comp_apply (pullbackComparison ..), -types_comp_apply]⟩
      apply Subtype.ext
      apply Prod.ext
      · simp [← types_comp_apply (pullback.map ..) (pullback.fst _ _), -types_comp_apply]
        simpa
      · simp [← types_comp_apply (pullback.map ..) (pullback.snd _ _), -types_comp_apply]
    · apply injective_of_mono

lemma pullbackComparison_spec_surj_of_surj [H1 F] (surj : Surjective g.hom) :
    Surjective (pullbackComparison_spec F f g) := by
  rw [pullbackComparison_spec_surj_iff]
  apply pullbackComparison_surj_of_surj _ _ surj

end spec

variable (R : ProArtinResAlg Λ)

-- TODO: move this
lemma preservesterminal_iff : PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F ↔
    Nonempty (Unique (F.obj ArtinResAlg.residueField)) := by
  have := (Types.isTerminalEquivUnique (F.obj ArtinResAlg.residueField))
  rw [Equiv.nonempty_congr this.symm]
  constructor
  · intro h
    apply Nonempty.intro
    apply CategoryTheory.Limits.IsTerminal.isTerminalObj
    exact ArtinResAlg.isTerminalResidueField
  · rintro ⟨h⟩
    apply preservesLimit_of_preserves_limit_cone ArtinResAlg.isTerminalResidueField
    apply (isLimitMapConeEmptyConeEquiv _ _).symm h

-- instance [Unique (F.obj ArtinResAlg.residueField)] :
--     PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F := by
--   rw [preservesterminal_iff]
--   apply nonempty_unique
noncomputable
instance [h : PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F] :
    Unique (F.obj ArtinResAlg.residueField) := by
  rw [preservesterminal_iff] at h
  exact Classical.choice h

instance : PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) (hR R) := by
  simp_all [hR, preservesterminal_iff]
  apply Nonempty.intro
  infer_instance

instance {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) (hR R) := sorry

instance : PreservesLimitsOfShape WalkingCospan (hR R) where
  preservesLimit :=  preservesLimit_of_iso_diagram _ (diagramIsoCospan _).symm

instance : PreservesLimitsOfShape (Discrete WalkingPair) (hR R) := by
  apply preservesBinaryProducts_of_preservesTerminal_and_pullbacks

instance : H1 (hR R) where
  cond _ _ _ _ := surjective_of_epi _
instance : H2 (hR R) where
  cond _ := inferInstance
instance : H3 (hR R) := by
  simp [hR, H3, tsze_C, inclusionFunctor]
  sorry
instance : H4 (hR R) where
  cond _ _ := inferInstance

variable {F} {G : ArtinResAlg Λ ⥤ Type u}

lemma H1.congr [H1 F] (i : F ≅ G) : H1 G where
  cond := by
    intro X Y Z f g hs hg
    suffices pullbackComparison G f g = i.inv.app _ ≫ pullbackComparison F f g ≫
        pullback.map _ _ _ _ (i.hom.app _) (i.hom.app _) (i.hom.app _) (by simp) (by simp) by
      rw [this]
      apply Surjective.comp
      · apply Surjective.comp
        · apply surjective_of_epi
        · apply H1.cond _ _ hs hg
      · apply surjective_of_epi
    apply pullback.hom_ext
    · simp
    · simp

lemma H2.congr [H2 F] (i : F ≅ G) : H2 G where
  cond _ := preservesLimit_of_natIso _ i
lemma H3.congr [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F] [H2 F]
    [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) G] [H2 G] [H3 F] (i : F ≅ G) : H3 G := by
  refine Module.Finite.equiv ?_ (M:=tangentSpace F)
  apply LinearEquiv.ofBijective (nattrans_isLinear i.hom _).mk'
  dsimp [IsLinearMap.mk']
  constructor
  · apply injective_of_mono
  · apply surjective_of_epi
omit [IsLocalRing Λ] in
lemma H4.congr [H4 F] (i : F ≅ G) : H4 G where
  cond _ := preservesLimit_of_natIso _ i

variable (η : G ⟶ F) [PreservesFiniteProducts (tsze_functor ⋙ F)]
  [PreservesFiniteProducts (tsze_functor ⋙ G)]
instance [h : IsIso (η.app dualNumber_C)] (M : FGModuleCat k) : IsIso (η.app (tsze_C Λ M)) :=
  have := vs.isIso_natTrans_of_isIso_dim1 (Functor.whiskerLeft tsze_functor η) (h:=h)
  NatIso.isIso_app_of_isIso (Functor.whiskerLeft tsze_functor η) M

instance {X : Type u} [CommRing X] [IsLocalRing X] [Algebra Λ X] [IsLocalHom (algebraMap Λ X)] :
    QuotInC (denom_ideal Λ X) where
  lt_top := by
    suffices (denom_ideal Λ X) ≤ maximalIdeal X by
      apply lt_of_le_of_lt this
      rw [lt_top_iff_ne_top]
      apply Ideal.IsMaximal.ne_top
      exact maximalIdeal.isMaximal X
    apply sup_le
    · apply Ideal.pow_le_self
      decide
    · rw [Ideal.map_le_iff_le_comap]
      intro x
      simp
  maxideal_le' := ⟨2, by simp⟩

-- #min_imports
