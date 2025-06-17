import Schlessinger.Categories.ProArtinResAlg
import Mathlib.CategoryTheory.Limits.Types.Limits

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits Opposite

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

variable (F : ArtinResAlg Λ ⥤ Type u)

abbrev inverselimitdiag := ℕᵒᵖ

@[simps]
noncomputable def shape (A : ProArtinResAlg Λ) : Functor inverselimitdiag (ArtinResAlg Λ) where
  obj n := quotient_in_C Λ A n.unop
  map f := transitionmap_in_C Λ A (le_of_op_hom f)
  map_id := by
    intro x
    ext
    simp [AdicCompletion.transitionMapₐ, carrier_obj_of, prolimit.denom]
  map_comp f g := (transitionmap_in_C_comp (Λ:=Λ) A (le_of_op_hom g) (le_of_op_hom f)).symm

@[simps]
noncomputable def shapeJ (A : ProArtinResAlg Λ) (J : ℕ → Ideal A) [∀ n, QuotInC (J n)]
    (h : Antitone J) : Functor inverselimitdiag (ArtinResAlg Λ) where
  obj n := quot_C Λ (J n.unop)
  map f := transitionmap_C Λ (h (le_of_op_hom f))
  map_id := by
    intro n
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    simp [carrier_obj_of]
  map_comp f g := (transitionmap_C_comp (Λ:=Λ) A (h (le_of_op_hom f)) (h (le_of_op_hom g))).symm

instance (A : ProArtinResAlg Λ) (n) : Nontrivial (A ⧸ maximalIdeal A ^ (n + 1)) := by
  apply Submodule.Quotient.nontrivial_of_lt_top
  simp [pow_add]
  apply lt_of_le_of_lt
  apply Ideal.mul_le_left
  rw [lt_top_iff_ne_top]
  apply Ideal.IsMaximal.ne_top
  apply maximalIdeal.isMaximal

instance (A : ProArtinResAlg Λ) (n) : QuotInC ((fun n ↦ maximalIdeal A ^ (n + 1)) n) :=
  .of_nontrivial _ ⟨n + 1, le_rfl⟩

-- noncomputable def shape' (A : ProArtinResAlg Λ) : Functor inverselimitdiag (ArtinResAlg Λ) :=
--   shapeJ A (fun n ↦ maximalIdeal A ^ (n + 1)) (by intro _ _ _; apply Ideal.pow_le_pow_right; omega)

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

section artin

@[simps]
noncomputable def limitcone_of_iso_apcr (C : Type*) [Category C] (G : inverselimitdiag ⥤ C)
    (n : inverselimitdiag) (h : ∀ m (f : m ⟶ n), IsIso (G.map f)) : LimitCone G where
  cone := {
    pt := G.obj n
    π := {
      app m := if f : m.unop ≤ n.unop then G.map (opHomOfLE f) else inv (G.map (opHomOfLE (by omega)))
      naturality := by
        intro i j f
        have := le_of_op_hom f
        split_ifs <;> (simp; rw [← Functor.map_comp]; congr 1)
        omega
    }
  }
  isLimit := {
    lift s := s.π.app n
    fac := by aesop_cat
    uniq _ _ h := by rw [← h n]; simp [opHomOfLE]
  }

@[simps!]
def canonical_cone (A : ArtinResAlg Λ) : Cone (shape (inclusionFunctor.obj A)) where
  pt := A
  π := {
    app n := by
      apply LocalAlg.ofHom (Ideal.Quotient.mkₐ Λ (prolimit.denom A (n.unop + 1)))
    naturality := by aesop_cat
  }

@[simp]
def auxequiv (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0) :
    (shape (inclusionFunctor.obj A)).obj (op n) ≃ₐ[Λ] A :=
  (Ideal.quotientEquivAlgOfEq _ (by simp_all [inclusionFunctor, prolimit.denom])).trans
    (AlgEquiv.quotientBot _ _)

instance islocalhom_auxequiv (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0) :
    IsLocalHom (auxequiv A n hn).toAlgHom where
  map_nonunit := by simp_all

lemma isiso_transition_map (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0)
    (m : ℕ) (hmn : m ≥ n) : IsIso (transitionmap_in_C Λ A hmn) := by
  have : maximalIdeal A ^ (m + 1) = 0 := by
    rw [Ideal.zero_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← hn]
    apply Ideal.pow_le_pow_right (Nat.succ_le_succ hmn)
  have : prolimit.denom A (n + 1) = prolimit.denom A (m + 1) := by
    simp_all [prolimit.denom]
  let e := Ideal.quotEquivOfEq this
  have := LocalAlg.isIso_of_bijective ((ObjectProperty.ι isArtinResAlg').map (transitionmap_in_C Λ A hmn)) e.symm.bijective
  apply isIso_of_fully_faithful (ObjectProperty.ι isArtinResAlg') (transitionmap_in_C Λ A hmn)

noncomputable def completion_iso_n (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0) :
    F.completion.obj (inclusionFunctor.obj A) ≅ F.obj A := by
  let lc := limitcone_of_iso_apcr _ (shape (inclusionFunctor.obj A) ⋙ F) (op n) (by
    intro m f
    simp only [Functor.comp_map, shape_map, inclusionFunctor, ObjectProperty.ιOfLE_obj_obj]
    have := isiso_transition_map A n hn m.unop (le_of_op_hom f)
    apply F.map_isIso)
  apply (limit.isoLimitCone lc).trans
  apply Functor.mapIso
  apply ObjectProperty.isoMk
  apply (auxequiv A n hn).toLocalAlgIso

noncomputable def completion_iso (A : ArtinResAlg Λ) :
    F.completion.obj (inclusionFunctor.obj A) ≅ F.obj A := by
  have hn := (isNilpotent_maximalIdeal A).choose_spec
  set n := (isNilpotent_maximalIdeal A).choose
  have : maximalIdeal A ^ (n + 1) = 0 := by simp_all [pow_succ]
  apply completion_iso_n F A n this

@[simp]
lemma completion_iso_inv_π (A : ArtinResAlg Λ) (n : inverselimitdiag) :
    (completion_iso F A).inv ≫ limit.π _ n = F.map ((canonical_cone A).π.app n) := by
  simp only [completion_iso, completion_iso_n, Iso.trans_inv,Functor.mapIso_inv,
    Category.assoc, limit.isoLimitCone_inv_π, limitcone_of_iso_apcr_cone_π_app, Functor.comp_map]
  split
  all_goals
    simp only [IsIso.comp_inv_eq, ← Functor.map_comp]
    apply congrArg F.map
    rfl

@[simps!]
noncomputable def natiso_completion : F ≅ inclusionFunctor ⋙ F.completion :=
  NatIso.ofComponents (fun x ↦ (completion_iso F x).symm) <| by
  intro X Y f
  apply limit.hom_ext
  intro n
  simp only [Functor.comp_obj, Functor.completion,
    Functor.completion_obj', Iso.symm_hom, Category.assoc, Functor.comp_map,
    Functor.completion_map', limMap_π, whiskerRight_app]
  rw [completion_iso_inv_π, ← Category.assoc, completion_iso_inv_π]
  rw [← Functor.map_comp]
  rw [← Functor.map_comp]
  apply congrArg F.map
  ext
  rfl

end artin
