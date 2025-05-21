import Schlessinger.Categories.ProArtinResAlg
import Schlessinger.Categories.HasPullbacks
import Schlessinger.Categories.Terminal
import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.TrivSqZeroExt
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.CategoryTheory.Limits.Types.Shapes

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
   hom : A.1 ⟶ B.1
   comp : F.map hom A.2 = B.2

abbrev inverselimitdiag := ℕᵒᵖ

@[simps]
noncomputable def shape (A : ProArtinResAlg Λ) : Functor inverselimitdiag (ArtinResAlg Λ) where
  obj n := quotient_in_C Λ A n.unop
  map f := transitionmap_in_C Λ A (le_of_op_hom f)
  map_id := by
    intro x
    ext
    simp [AdicCompletion.transitionMapₐ]
    rfl
  map_comp f g := (transitionmap_in_C_comp (Λ:=Λ) A (le_of_op_hom g) (le_of_op_hom f)).symm

/-- object part of the extension of a functor `F` by taking the projective limit of `(F A/m^n)` -/
@[simp]
def CategoryTheory.Functor.completion_obj' (A : ProArtinResAlg Λ) : Type u :=
  limit ((shape A) ⋙ F)

@[simps]
def prolimit_map_nattrans {A B : ProArtinResAlg Λ} (f : A ⟶ B) : shape A ⟶ shape B where
  app n := prolimit_map_in_C f.toAlgHom n.unop
  naturality _ _ l := (prolimit_map_in_C_commute f.toAlgHom (le_of_op_hom l)).symm

@[simp]
lemma prolimit_map_nattrans_id {A : ProArtinResAlg Λ} : (prolimit_map_nattrans (𝟙 A)) = 𝟙 (shape A) := by
  ext n x
  induction x using Submodule.Quotient.induction_on
  rfl

@[simp]
lemma prolimit_map_nattrans_comp {A B C : ProArtinResAlg Λ} (f : A ⟶ B) (g : B ⟶ C) :
    (prolimit_map_nattrans (f ≫ g)) = (prolimit_map_nattrans f) ≫ (prolimit_map_nattrans g) := by
  ext n x
  induction x using Submodule.Quotient.induction_on
  rfl

/-- map part of the extension of a functor `F` by taking the projective limit of `(F A/m^n)` -/
@[simp]
noncomputable def CategoryTheory.Functor.completion_map' {A B : ProArtinResAlg Λ} (f : A ⟶ B) :
    F.completion_obj' A ⟶ F.completion_obj' B :=
  limMap (whiskerRight (prolimit_map_nattrans f) F)

-- rk: this define a functor between the functor categories
/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
@[simp] -- for some reason `simps` doesnt work very nicely...
noncomputable def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u where
  obj := F.completion_obj'
  map := F.completion_map'
  map_id _ := by apply limit.hom_ext; aesop
  map_comp _ _ := by apply limit.hom_ext; aesop



/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

structure Procouple.Hom (A B : Procouple F) where
   hom : A.1 ⟶ B.1
   comp : F.completion.map hom A.2 = B.2

/-- TODO : canonical isomorphism from Fhat to natural transformation `hR → F` -/
def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app := sorry
  naturality := sorry

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
def Prorepresents (x : Procouple F) := IsIso (nattrans_of F x.2)


-- smooth
variable (G : ArtinResAlg Λ ⥤ Type u) (η : F ⟶ G)

variable {F G} in
@[simp]
noncomputable def CategoryTheory.NatTrans.completion : F.completion ⟶ G.completion where
  app X := limMap (whiskerLeft _ η)
  naturality X Y f := by apply limit.hom_ext; aesop

noncomputable def completionFunctor : (ArtinResAlg Λ ⥤ Type u) ⥤ (ProArtinResAlg Λ ⥤ Type u) where
  obj F := F.completion
  map f := NatTrans.completion f
  map_id X := by ext1; ext1; apply limit.hom_ext; aesop
  map_comp f g := by ext1; ext1; apply limit.hom_ext; aesop


variable {F G} in
/-- The maps involved in the definition of smooth natural transformation. -/
noncomputable abbrev smooth_def_maps {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    F.obj B ⟶ pullback (η.app A) (G.map f) :=
  pullback.lift (F.map f) (η.app B) (η.naturality f)

variable {F G} in
/-- a natural transformation `F ⟹ G` is smooth if for any surjective `B ⟶ A` in `ArtinResidueAlg`
the induced morphism `F B ⟶ F A ⨯_G(A) G B` is surjective -/
def IsSmooth := ∀ {B A : ArtinResAlg Λ} (f : B ⟶ A), Surjective f → Surjective (smooth_def_maps η f)

@[simp]
def pullbackObj_lift {X Y Z : Type w} {f : X ⟶ Z}
    {g : Y ⟶ Z} {W : Type w} (h : W ⟶ X)
    (k : W ⟶ Y) (w : h ≫ f = k ≫ g) : W ⟶ Types.PullbackObj f g :=
  PullbackCone.IsLimit.lift (Types.pullbackLimitCone _ _).isLimit h k w

lemma eq_lift_pullbackObj' {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    (smooth_def_maps η f) =
    pullbackObj_lift (F.map f) (η.app B) (η.naturality f) ≫ (Types.pullbackIsoPullback _ _).inv := by
  apply pullback.hom_ext
  · simp
    rfl
  · simp
    rfl

lemma eq_lift_pullbackObj {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    (smooth_def_maps η f) ≫ (Types.pullbackIsoPullback _ _).hom =
    pullbackObj_lift (F.map f) (η.app B) (η.naturality f) := by
  rw [eq_lift_pullbackObj']
  simp

lemma smooth_def_map_surj_iff_aux {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    Surjective (smooth_def_maps η f) ↔
    Surjective (pullbackObj_lift (F.map f) (η.app B) (η.naturality f)) := by
  rw [eq_lift_pullbackObj']
  convert Function.Surjective.of_comp_iff' ?_ _
  constructor
  · apply injective_of_mono
  · apply surjective_of_epi

lemma smooth_def_map_surj_iff {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    Surjective (smooth_def_maps η f) ↔
    ∀ (x : F.obj A) (y : G.obj B), η.app A x = G.map f y → ∃ (z : F.obj B),
      F.map f z = x ∧ η.app B z = y := by
  rw [smooth_def_map_surj_iff_aux]
  constructor
  · intro h x y hxy
    obtain ⟨z, hz⟩ := h ⟨⟨x, y⟩, hxy⟩
    use z
    rw [Subtype.ext_iff] at hz
    constructor
    · apply_fun Prod.fst at hz
      simpa using hz
    · apply_fun Prod.snd at hz
      simpa using hz
  · intro h xy
    obtain ⟨z, hz⟩ := h xy.1.1 xy.1.2 xy.2
    use z
    apply Subtype.ext
    apply Prod.ext hz.1 hz.2

variable [IsLocalRing Λ]

-- move this to ArtinResAlg, maybe add lemmas(?)
-- actually this lemma should be generalized to FullSubcategory i think
-- no actually FullSubcategory needs to be refactored to not have defeq abuse
-- then it would work with CategoryTheory.Functor.FullyFaithful.isIso_of_isIso_map
instance {B A : ArtinResAlg Λ} (f : B ⟶ A) [h : IsIso (C:=LocalAlg Λ) f] : IsIso f := ⟨h.out⟩

variable {F G} in
/-- it is enough to check the condition on small extensions -/
lemma isSmooth_iff : IsSmooth η ↔ ∀ {B A : ArtinResAlg Λ} (f : B ⟶ A),
    Surjective f → IsSmallExtension f → Surjective (smooth_def_maps η f) := by
  constructor
  · tauto
  · intro h B A f surj
    rw [smooth_def_map_surj_iff]
    refine IsSmallExtension.smallext_induction f surj ?_ ?_
    · intro A₁ A₂ q a x y hxy
      apply LocalAlg.isIso_of_bijective at a
      use (asIso (F.map q)).inv x
      constructor
      · have := IsIso.inv_hom_id (F.map q)
        apply_fun (· x) at this
        simpa using this
      · have := η.naturality q
        apply_fun (inv (F.map q) ≫ ·) at this
        apply_fun G.map q
        rw [IsIso.inv_hom_id_assoc] at this
        apply_fun (· x) at this
        simpa [hxy] using this.symm
        apply injective_of_mono
    · intro A1 A2 A3 q1 q2 q1surj q1small q2surj ihq2 x y hxy
      obtain ⟨z1, h1, h2⟩ := ihq2 x (G.map q1 y) (by simpa using hxy)
      specialize h q1 q1surj q1small
      rw [smooth_def_map_surj_iff] at h
      obtain ⟨z, h3, h4⟩ := h z1 y h2
      use z
      simp_all

lemma terminal_from_eq_residue {A : ArtinResAlg.{u, u} Λ} :
    (terminal.from A) =
    (residuehom Λ A) ≫ (terminalIsoIsTerminal (isTerminal_residueField_artin' Λ A)).inv :=
  terminal.hom_ext _ _

-- quite bad
lemma surjective_terminal_from {A : ArtinResAlg.{u, u} Λ} : Surjective (terminal.from A) := by
  rw [terminal_from_eq_residue]
  simp only [LocalAlg.hom_comp, LocalAlg.coe_of,
    AlgHom.coe_comp, AlgHom.coe_restrictScalars']
  apply Surjective.comp _ IsLocalRing.residue_surjective
  let e' := ((ObjectProperty.ι (isArtinResAlg' (Λ:=Λ))).mapIso
    (terminalIsoIsTerminal (isTerminal_residueField_artin' Λ A))).localAlgIsoToAlgEquiv
  exact (e'.symm.surjective)

lemma surj_of_smooth [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]
    [PreservesLimit (Functor.empty.{0} _) G] (h : IsSmooth η)
    {A : ArtinResAlg.{u, u} Λ} : Surjective (η.app A) := by
  rw [IsSmooth] at h
  specialize h (terminal.from A) surjective_terminal_from
  rw [smooth_def_map_surj_iff] at h
  intro y
  have : Unique (F.obj (⊤_ ArtinResAlg Λ)) :=
    (CategoryTheory.Limits.Types.isTerminalEquivUnique _) (isLimitOfHasTerminalOfPreservesLimit _)
  have : Unique (G.obj (⊤_ ArtinResAlg Λ)) :=
    (CategoryTheory.Limits.Types.isTerminalEquivUnique _) (isLimitOfHasTerminalOfPreservesLimit _)
  specialize h default y (Subsingleton.allEq _ _)
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

-- TODO: show surjective for the extension
-- no easy i think
lemma surj_of_smooth_completion [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]
    [PreservesLimit (Functor.empty.{0} _) G] (h : IsSmooth η)
    {A : ProArtinResAlg.{u, u} Λ} : Surjective (η.completion.app A) := by
  sorry


variable [IsLocalRing Λ] [IsNoetherianRing Λ]

-- generalize to all trivsqzeroext
-- this is simply that it is noetherian and its maximalideal is nilpotent
-- `ProArtinResAlg.lean` has almost that but needs to be generalized


instance : IsNoetherianRing (DualNumber (ResidueField Λ)) := sorry

instance : IsArtinianRing (DualNumber (ResidueField Λ)) := by
  apply isArtinian_of_noetherian_nilpotent
  sorry

noncomputable def dualNumber_in_C : ArtinResAlg Λ := .of _ (DualNumber (ResidueField Λ))

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`).
If `F = h_R`, then it is `Hom(R, k[ε])`, which is the usual tangent space of `R`. -/
def tangentSpaceF := F.obj dualNumber_in_C

/-! a *hull* is a procouple inducting a smooth natural transformation, which is an isomorphism
of tangent spaces. -/
structure Hull where
  x : Procouple F
  prop : IsSmooth (nattrans_of F x.2) ∧ Bijective ((nattrans_of F x.2).app dualNumber_in_C)
