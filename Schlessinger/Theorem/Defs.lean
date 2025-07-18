import Schlessinger.Defs.Completion
import Schlessinger.Defs.IsSmooth
import Schlessinger.Categories.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Schlessinger.Theorem.H2

set_option linter.style.header false
-- set_option profiler true

universe u v w


open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ]

local notation "tsze" => TrivSqZeroExt
local notation3 "k" => (ResidueField Λ)

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ coyoneda.obj (Opposite.op R)

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
  hom : A.1 ⟶ B.1
  comp : F.map hom A.2 = B.2

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

structure Procouple.Hom (A B : Procouple F) where
  hom : A.1 ⟶ B.1
  comp : F.completion.map hom A.2 = B.2

-- TODO : rewrite this to be essentially coyonedaLemma
/-- canonical (iso)morphism from `F.completion.obj R` to natural transformations `(hR R) ⟶ F` -/
noncomputable def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app A u := (F.completion.map u ≫ (completion_iso F A).hom) x
  naturality := by
    intro X Y f
    ext u
    simp [hR]

-- TODO : lemma that looks like ∃ n (f : (shape R ≫ F).obj n ⟶ F.obj A),
--    (nattrans_of x).app A u = (limit.π _ n) ≫ f
-- actually lemma that looks like (n : ℕ) (f : (shape R).obj n ⟶ A)
--    (h : u = quotientMkHom ≫ inclusionFunctor.map f) :
--    (nattrans_of x).app A u = F.map f (x n)
-- where theres some funky defeqs in here and quotientMkHom is the quotient map in C^ i guess
-- and (x 2) is the component of x with the identification limit ?F ≅ ?F.sections
-- this is needed to show that `IsIso ((nattrans_of F x.2).app dualNumber_C`
-- based on the fact that we have the iso (Hom (R2, k[ε])) ≅ tF
-- because then you only need to check that Hom (R, k[ε]) ≅ Hom (R2, k[ε])
-- since the lemma essentially says that the diagram commutes

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
abbrev Prorepresents (x : Procouple F) := IsIso (nattrans_of F x.2)

variable [IsLocalRing Λ] --[IsNoetherianRing Λ]

/-! a procouple is a *hull* of `F` if it induces a smooth natural transformation,
which is an isomorphism of the tangent spaces. -/
def IsHull (x : Procouple F) :=
  IsSmooth (nattrans_of F x.2) ∧ IsIso ((nattrans_of F x.2).app dualNumber_C)

instance (x : Procouple F) (h : IsHull F x) : IsIso ((nattrans_of F x.2).app dualNumber_C) := h.2

lemma hull_of_prorepresents (x : Procouple F) (h : Prorepresents F x) : IsHull F x where
  left := by
    intro X Y f hf
    apply surjective_of_epi
  right := NatIso.isIso_app_of_isIso (nattrans_of F x.snd) dualNumber_C

section

variable [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

class H1 : Prop where
  cond : ∀ {A A' A'' : ArtinResAlg Λ} (f : A' ⟶ A) (g : A'' ⟶ A),
    IsSmallExtension g → Surjective (pullbackComparison F f g)

-- noncomputable instance [H2 F] : AddCommMonoid (tangentSpace F) := inferInstance

-- noncomputable instance [H2 F] : Module (ResidueField Λ) (tangentSpace F) := inferInstance

abbrev H3 [H2 F] := Module.Finite (ResidueField Λ) (tangentSpace F)

class H4 : Prop where
  cond : ∀ {A A' : ArtinResAlg Λ} (f : A' ⟶ A),
    IsSmallExtension f → IsIso (pullbackComparison F f f)

end

section spec

variable {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z)

noncomputable def pullbackComparison_spec : F.obj (pullbackinC f g) ⟶
    Types.PullbackObj (F.map f) (F.map g) := by
  apply _ ≫ (PullbackCone.IsLimit.equivPullbackObj (pullback.isLimit _ _)).toIso.hom
  apply _ ≫ pullbackComparison _ _ _
  apply F.map
  apply (pullbackiso _ _).inv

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
  simp [pullbackComparison_spec]
  erw [PullbackCone.IsLimit.equivPullbackObj_apply_fst]
  simp
  have := congrFun (pullbackComparison_comp_fst F f g)
    (F.map (pullbackiso f g).inv x)
  rw [← FunctorToTypes.map_comp_apply, pullbackiso_inv_fst] at this
  simpa using this

lemma pullbackComparison_spec_snd (x : F.obj (pullbackinC f g)) :
    (pullbackComparison_spec F f g x).val.2 = F.map (sndinC _ _) x := by
  simp [pullbackComparison_spec]
  erw [PullbackCone.IsLimit.equivPullbackObj_apply_snd]
  simp
  have := congrFun (pullbackComparison_comp_snd F f g)
    (F.map (pullbackiso f g).inv x)
  rw [← FunctorToTypes.map_comp_apply, pullbackiso_inv_snd] at this
  simpa using this

lemma pullbackComparison_spec_surj_of_small [H1 F] [small : IsSmallExtension g] :
    Surjective (pullbackComparison_spec F f g) := by
  rw [pullbackComparison_spec_surj_iff]
  apply H1.cond _ _ small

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
  classical
  suffices if h : Z = Z then Surjective (pullbackComparison F f (Quiver.homOfEq g rfl h)) else True by
    simp_all
  refine IsSmallExtension.smallext_induction (C:=fun {_ A₂} x ↦ if h : A₂ = Z then Surjective (pullbackComparison F f (Quiver.homOfEq x rfl h)) else True) g surj ?_ ?_
  · intro A₁ A₂ q a
    simp_all only [dite_else_true]
    intro h
    subst h
    simp_all only [Quiver.homOfEq_rfl]
    suffices IsIso (pullbackComparison F f q) by
      apply surjective_of_epi
    rw [pullbackComparison]
    apply IsIso.of_isIso_fac_right (g:=pullback.fst (F.map f) (F.map q)) (h:=F.map (pullback.fst f q))
    simp
  · intro A₁ A₂ A₃ q₁ q₂ a a_1 a_2 a_3
    simp_all only [dite_else_true]
    intro h
    subst h
    simp_all only [Quiver.homOfEq_rfl, forall_true_left]
    rw [pullbackComparison_comp]
    apply Surjective.comp _ (surjective_of_epi _)
    apply Surjective.comp _ (H1.cond _ _ a_1)
    apply Surjective.comp _ ?_
    apply Surjective.comp _ (surjective_of_epi _)
    apply surjective_of_epi
    apply Surjective.of_comp (g:=(Types.pullbackIsoPullback _ _).inv)
    apply Surjective.of_comp_left (f:=(Types.pullbackIsoPullback _ _).hom)
    · intro y
      obtain ⟨x, hx⟩ := a_3 y.val.1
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

-- TODO; move this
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

instance [Unique (F.obj ArtinResAlg.residueField)] :
    PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F := by
  rw [preservesterminal_iff]
  apply nonempty_unique

instance : PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) (hR R) := by
  -- TODO: move this
  have : inclusionFunctor.obj ArtinResAlg.residueField = ProArtinResAlg.residueField (Λ := Λ) := rfl
  simp_all [hR, preservesterminal_iff]
  apply Nonempty.intro
  infer_instance

instance {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsIso (pullbackComparison (hR R) f g) := sorry


instance {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) (hR R) := PreservesPullback.of_iso_comparison _
instance : PreservesLimitsOfShape WalkingCospan (hR R) where
  preservesLimit :=  preservesLimit_of_iso_diagram _ (diagramIsoCospan _).symm

instance : PreservesLimitsOfShape (Discrete WalkingPair) (hR R) := by
  apply preservesBinaryProducts_of_preservesTerminal_and_pullbacks

instance : H1 (hR R) where
  cond _ _ _ := by apply surjective_of_epi
instance : H2 (hR R) where
  cond _ := inferInstance
instance : H3 (hR R) := by
  simp [hR, H3, tsze_C, inclusionFunctor]
  sorry
instance : H4 (hR R) where
  cond _ _ := inferInstance
