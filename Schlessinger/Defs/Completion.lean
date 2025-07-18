import Schlessinger.Categories.Quotient
import Mathlib.CategoryTheory.Limits.Types.Limits

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits Opposite

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

variable (F : ArtinResAlg Λ ⥤ Type u)

abbrev inverselimitshape := ℕᵒᵖ

-- @[simps]
-- noncomputable def inversediagram (A : ProArtinResAlg Λ) : Functor inverselimitshape (ArtinResAlg Λ) where
--   obj n := quotient_in_C Λ A n.unop
--   map f := transitionmap_in_C Λ A (le_of_op_hom f)
--   map_id := by
--     intro x
--     ext y
--     simp only [transitionmap_in_C_hom_apply]
--     simp only [prolimit.denom, smul_eq_mul, AdicCompletion.transitionMapₐ, Submodule.mapQ_id,
--       AlgHom.ofLinearMap_id, AlgHom.coe_id, id_eq, ArtinResAlg.hom_id]
--     -- rw [transitionmap_in_C_hom_apply Λ A (le_of_op_hom (𝟙 x)) y]
--   map_comp f g := (transitionmap_in_C_comp (Λ:=Λ) A (le_of_op_hom g) (le_of_op_hom f)).symm
variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra Λ A]
abbrev maxideal (n : ℕ) := maximalIdeal A ^ n.succ
lemma antitone_maxideal : Antitone (maxideal A) := by
  intro n m hnm
  -- simp [maxideal]
  apply Ideal.pow_le_pow_right
  omega

@[simps]
noncomputable def inversediagramJ (A : ProArtinResAlg Λ) (J : ℕ → Ideal A) [∀ n, QuotInC (J n)]
    (h : Antitone J) : Functor inverselimitshape (ArtinResAlg Λ) where
  obj n := quot_C Λ (J n.unop)
  map f := transitionmap_C Λ (h (le_of_op_hom f))
  map_id := by
    intro n
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    simp
  map_comp f g := (transitionmap_C_comp (Λ:=Λ) A (h (le_of_op_hom f)) (h (le_of_op_hom g))).symm

@[simps!]
noncomputable def inversediagram (A : ProArtinResAlg Λ) : Functor inverselimitshape (ArtinResAlg Λ) :=
  inversediagramJ A (fun n ↦ maximalIdeal A ^ n.succ) (antitone_maxideal A)

-- noncomputable def shape' (A : ProArtinResAlg Λ) : Functor inverselimitdiag (ArtinResAlg Λ) :=
--   shapeJ A (fun n ↦ maximalIdeal A ^ (n + 1)) (by intro _ _ _; apply Ideal.pow_le_pow_right; omega)

/-- object part of the extension of a functor `F` by taking the projective limit of `(F A/m^n)` -/
abbrev CategoryTheory.Functor.completion_obj' (A : ProArtinResAlg Λ) : Type u :=
  limit ((inversediagram A) ⋙ F)

@[simps]
def prolimit_map_nattrans {A B : ProArtinResAlg Λ} (f : A ⟶ B) : inversediagram A ⟶ inversediagram B where
  app n := prolimit_map_in_C f.hom n.unop
  naturality _ _ l := (prolimit_map_in_C_commute f.hom (le_of_op_hom l)).symm

@[simp]
lemma prolimit_map_nattrans_id {A : ProArtinResAlg Λ} : (prolimit_map_nattrans (𝟙 A)) = 𝟙 (inversediagram A) := by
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
noncomputable abbrev CategoryTheory.Functor.completion_map' {A B : ProArtinResAlg Λ} (f : A ⟶ B) :
    F.completion_obj' A ⟶ F.completion_obj' B :=
  limMap (whiskerRight (prolimit_map_nattrans f) F)

-- rk: this define a functor between the functor categories
/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
-- @[simp] -- for some reason `simps` doesnt work very nicely...
noncomputable def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u where
  obj := F.completion_obj'
  map := F.completion_map'
  map_id _ := by apply limit.hom_ext; aesop
  map_comp _ _ := by apply limit.hom_ext; aesop

attribute [local simp] CategoryTheory.Functor.completion

variable (G : ArtinResAlg Λ ⥤ Type u) (η : F ⟶ G)

variable {F G} in
@[simp]
noncomputable def CategoryTheory.NatTrans.completion : F.completion ⟶ G.completion where
  app X := limMap (Functor.whiskerLeft _ η)
  naturality X Y f := by apply limit.hom_ext; aesop

noncomputable def completionFunctor : (ArtinResAlg Λ ⥤ Type u) ⥤ (ProArtinResAlg Λ ⥤ Type u) where
  obj F := F.completion
  map f := NatTrans.completion f
  map_id X := by ext1; ext1; apply limit.hom_ext; aesop
  map_comp f g := by ext1; ext1; apply limit.hom_ext; aesop

section artin

@[simps]
noncomputable def limitcone_of_iso_apcr (C : Type*) [Category C] (G : inverselimitshape ⥤ C)
    (n : inverselimitshape) (h : ∀ m (f : m ⟶ n), IsIso (G.map f)) : LimitCone G where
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
def canonical_cone (A : ArtinResAlg Λ) : Cone (inversediagram (inclusionFunctor.obj A)) where
  pt := A
  π := {
    app n := by
      apply ArtinResAlg.ofHom (Ideal.Quotient.mkₐ Λ (maxideal A (n.unop)))
    naturality := by aesop_cat
  }

def auxequiv (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0) :
    (inversediagram (inclusionFunctor.obj A)).obj (op n) ≃ₐ[Λ] A :=
  (Ideal.quotientEquivAlgOfEq _ (by simp_all)).trans
    (AlgEquiv.quotientBot _ _)

-- instance islocalhom_auxequiv (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0) :
--     IsLocalHom (auxequiv A n hn) where
--   map_nonunit := by simp_all

lemma isiso_transition_map (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0)
    (m : ℕ) (hmn : m ≥ n) : IsIso (transitionmap_C Λ (antitone_maxideal A hmn)) := by
  have : maximalIdeal A ^ (m + 1) = 0 := by
    rw [Ideal.zero_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← hn]
    apply Ideal.pow_le_pow_right (Nat.succ_le_succ hmn)
  have : maxideal A n = maxideal A m := by
    simp_all [maxideal]
  let e := Ideal.quotEquivOfEq this
  exact ArtinResAlg.isIso_of_bijective (transitionmap_in_C Λ A hmn) e.symm.bijective

noncomputable def completion_iso_n (A : ArtinResAlg Λ) (n : ℕ) (hn : maximalIdeal A ^ (n + 1) = 0) :
    F.completion.obj (inclusionFunctor.obj A) ≅ F.obj A := by
  let lc := limitcone_of_iso_apcr _ (inversediagram (inclusionFunctor.obj A) ⋙ F) (op n) (by
    intro m f
    simp only [Functor.comp_map, inversediagram, inversediagramJ, inclusionFunctor]
    have := isiso_transition_map A n hn m.unop (le_of_op_hom f)
    apply F.map_isIso)
  apply (limit.isoLimitCone lc).trans
  apply Functor.mapIso
  apply ArtinResAlg.ofEquiv (auxequiv A n hn)

noncomputable def completion_iso (A : ArtinResAlg Λ) :
    F.completion.obj (inclusionFunctor.obj A) ≅ F.obj A := by
  have hn := (isNilpotent_maximalIdeal A).choose_spec
  set n := (isNilpotent_maximalIdeal A).choose
  have : maximalIdeal A ^ (n + 1) = 0 := by simp_all [pow_succ]
  apply completion_iso_n F A n this

@[simp]
lemma completion_iso_inv_π (A : ArtinResAlg Λ) (n : inverselimitshape) :
    (completion_iso F A).inv ≫ limit.π _ n = F.map ((canonical_cone A).π.app n) := by
  simp only [completion_iso, completion_iso_n, Iso.trans_inv,Functor.mapIso_inv,
    Category.assoc, limit.isoLimitCone_inv_π, limitcone_of_iso_apcr_cone_π_app, Functor.comp_map]
  split
  all_goals
    simp only [IsIso.comp_inv_eq, ← Functor.map_comp]
    apply congrArg F.map
    rfl

noncomputable def natiso_completion : F ≅ inclusionFunctor ⋙ F.completion :=
    NatIso.ofComponents (fun x ↦ (completion_iso F x).symm) <| by
  intro X Y f
  apply limit.hom_ext
  intro n
  simp
  rw [completion_iso_inv_π, ← Category.assoc, completion_iso_inv_π]
  rw [← Functor.map_comp]
  rw [← Functor.map_comp]
  apply congrArg F.map
  ext
  rfl

@[simp]
lemma completion_iso_map_hom {X Y : ArtinResAlg Λ} (f : X ⟶ Y) (x) :
    (completion_iso F Y).hom (F.completion.map (inclusionFunctor.map f) x) =
    F.map f ((completion_iso F X).hom x) := by
  simpa [-NatTrans.naturality, natiso_completion] using
    congrFun ((natiso_completion F).inv.naturality f) x

end artin
