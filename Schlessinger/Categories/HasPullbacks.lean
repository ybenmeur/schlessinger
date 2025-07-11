import Schlessinger.Categories.ArtinResAlg
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! ## `ArtinResAlg` has pullbacks -/
-- set_option profiler true

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ]


variable {X : Type u} [CommRing X] [Algebra Λ X]
variable {Y : Type u} [CommRing Y] [Algebra Λ Y]
variable {Z : Type u} [CommRing Z] [Algebra Λ Z]
variable (f : X →ₐ[Λ] Z) (g : Y →ₐ[Λ] Z)

/-! The subalgebra of `X × Y` defining the pullback of `f` and `g`.-/
@[simps]
def pullbackSubalgebra : Subalgebra Λ (Prod X Y) where
  carrier := {(x, y) : X × Y | f x = g y}
  mul_mem' := by aesop
  add_mem' := by aesop
  algebraMap_mem' := by aesop

@[simp]
lemma mem_pullbackSubalgebra (x : Prod X Y) : x ∈ pullbackSubalgebra f g ↔ f x.1 = g x.2 := by rfl

lemma pullbackprop (x : pullbackSubalgebra f g) : f x.val.1 = g x.val.2 := x.2

/-! The first projection from the pullback as an `AlgHom`. -/
@[simps!]
def pullbackSubalgebra_fst :
  pullbackSubalgebra f g →ₐ[Λ] X := (AlgHom.fst _ _ _).comp (Subalgebra.val _)

/-! The second projection from the pullback as an `AlgHom`. -/
@[simps!]
def pullbackSubalgebra_snd :
  pullbackSubalgebra f g →ₐ[Λ] Y := (AlgHom.snd _ _ _).comp (Subalgebra.val _)

-- def pullbackSubalgebra_val :
--   pullbackSubalgebra f g →ₐ[Λ] X × Y := (Subalgebra.val _)

variable [IsLocalHom f] [IsLocalHom g]

lemma isunit_iff_pullback (x : pullbackSubalgebra f g) : IsUnit x.1.1 ↔ IsUnit x.1.2 := by
  have prop : _ = _ := x.2
  apply_fun IsUnit at prop
  simp_all only [isUnit_map_iff]

lemma isunit_iff_fst_pullback (x : pullbackSubalgebra f g) :
    IsUnit x ↔ IsUnit x.1.1 := by
  constructor <;> intro h
  · rw [@isUnit_iff_exists_inv] at h ⊢
    obtain ⟨b, hb⟩ := h
    use b.1.1
    change (x * b).1.1 = (1 : pullbackSubalgebra f g).1.1
    rw [hb]
  · have h' := (isunit_iff_pullback _ _ _).mp h
    rw [@isUnit_iff_exists_inv] at h h' ⊢
    obtain ⟨b1, hb1⟩ := h
    obtain ⟨b2, hb2⟩ := h'
    use ⟨(b1, b2), ?_⟩
    · ext <;> simp_all
    · change _ = _
      have prop : _ = _ := x.2
      apply_fun g at hb2
      apply_fun (f · * g b2) at hb1
      simp_all only [map_mul, map_one, one_mul]
      rw [mul_comm _ (f _), mul_assoc] at hb1
      simp_all only [mul_one]

variable [IsLocalRing X] [IsLocalHom (algebraMap Λ X)]
  [IsLocalRing Y] [IsLocalHom (algebraMap Λ Y)]
  [IsLocalRing Z] [IsLocalHom (algebraMap Λ Z)]

instance : IsLocalRing (pullbackSubalgebra f g) where
  exists_pair_ne := exists_pair_ne ↥(pullbackSubalgebra f g)
  isUnit_or_isUnit_of_add_one := by
    rintro ⟨⟨x1, y1⟩, ha⟩ ⟨⟨x2, y2⟩, hb⟩ h
    apply_fun (fun z ↦ f z.1.1) at h
    simp_all only [AddMemClass.mk_add_mk, Prod.mk_add_mk, map_add, OneMemClass.coe_one,
      Prod.fst_one, map_one]
    rcases (isUnit_or_isUnit_of_add_one h) with h | h
    <;> simp_all only [isUnit_map_iff, isunit_iff_fst_pullback, or_true, true_or]

instance : IsLocalHom (algebraMap Λ (pullbackSubalgebra f g)) where
  map_nonunit := by simp [isunit_iff_fst_pullback]

instance isLocalHom_fst : IsLocalHom (pullbackSubalgebra_fst f g) where
  map_nonunit := by simp [isunit_iff_fst_pullback]

instance isLocalHom_snd : IsLocalHom (pullbackSubalgebra_snd f g) where
  map_nonunit := by simp [isunit_iff_fst_pullback, isunit_iff_pullback]

variable [IsLocalRing X] [IsArtinianRing X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)]
variable [IsLocalRing Y] [IsArtinianRing Y] [IsResidueAlgebra Λ Y] [IsLocalHom (algebraMap Λ Y)]
variable [IsLocalRing Z] [IsArtinianRing Z] [IsResidueAlgebra Λ Z] [IsLocalHom (algebraMap Λ Z)]

instance : IsResidueAlgebra Λ (pullbackSubalgebra f g) :=
  IsResidueAlgebra.isResidueAlg_of_localHom (pullbackSubalgebra_fst f g)

variable [IsLocalRing Λ]

instance instIsArtinianPullback : IsArtinianRing (pullbackSubalgebra f g) := by
  apply isArtinian_of_tower Λ
  change IsArtinian Λ ↥(pullbackSubalgebra f g).toSubmodule
  apply isArtinian_of_submodule_of_artinian
  exact isArtinian_prod

/-! The pullback object in `ArtinResAlg Λ` -/
def pullbackinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : ArtinResAlg Λ :=
  ArtinResAlg.of Λ ↥(pullbackSubalgebra f.hom g.hom)

/-! The first projection of the pullback in `ArtinResAlg Λ` -/
def fstinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackinC f g ⟶ X :=
  ArtinResAlg.ofHom (pullbackSubalgebra_fst f.hom g.hom)

@[simp]
lemma fstinC_apply {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) (x : pullbackinC f g) :
    (fstinC _ _).hom x = x.val.1 := rfl

/-! The second projection of the pullback in `ArtinResAlg Λ` -/
def sndinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackinC f g ⟶ Y :=
  ArtinResAlg.ofHom (pullbackSubalgebra_snd f.hom g.hom)

@[simp]
lemma sndinC_apply {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) (x : pullbackinC f g) :
    (sndinC _ _).hom x = x.val.2 := rfl

/-! The `PullbackCone` defining the pullback.  -/
def pullbackConeinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : PullbackCone f g :=
  PullbackCone.mk (fstinC f g) (sndinC f g) <| by
  ext
  apply pullbackprop

/-! The lift of a `PullbackCone` over `f` and `g` as an `AlgHom`. -/
@[simps!]
def lift_alghom {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z} (s : PullbackCone f g) :
    s.pt →ₐ[Λ] (pullbackSubalgebra f.hom g.hom) :=
  ((PullbackCone.fst s).hom.prod (PullbackCone.snd s).hom).codRestrict _ <| by
    intro x
    have := PullbackCone.condition s
    apply_fun (ArtinResAlg.Hom.hom · x) at this
    exact this

@[simp]
lemma fstinC_lift_alghom {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z} (s : PullbackCone f g)
    (x : s.pt) : (fstinC _ _).hom (lift_alghom s x) = s.fst.hom x := rfl

@[simp]
lemma sndinC_lift_alghom {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z} (s : PullbackCone f g)
    (x : s.pt) : (sndinC _ _).hom (lift_alghom s x) = s.snd.hom x := rfl


-- instance {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) (s : PullbackCone f g) :
--     IsLocalHom (lift_alghom s) where
--   map_nonunit a ha := by simpa only [isUnit_map_iff] using ha

-- this is so slow....
-- set_option profiler true

/-! The lift of a `PullbackCone` over `f` and `g` as an morphism. -/
def pullbackinC_lift {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z} (s : PullbackCone f g) :
    s.pt ⟶ (pullbackinC f g) := ArtinResAlg.ofHom (lift_alghom s)

/-! `pullbackConeinC f g` is a limit -/
def isLimit_pullbackConeinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (pullbackConeinC f g) :=
  PullbackCone.IsLimit.mk _ pullbackinC_lift (by rfl_cat) (by rfl_cat) <| by
  intro s m h1 h2
  ext x
  apply_fun (ArtinResAlg.Hom.hom · x) at h1 h2
  simp at h1 h2
  simp only [pullbackinC]
  ext
  · simp [← h1, pullbackinC_lift]
    rfl
  · simp [← h2, pullbackinC_lift]
    rfl

@[simp]
lemma pullbackConeinC_lift {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z}
    (s : PullbackCone f g) :
    (isLimit_pullbackConeinC f g).lift s = pullbackinC_lift s := rfl

@[simp]
lemma pullbackConeinC_fst {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z} :
    (pullbackConeinC f g).fst = fstinC _ _ := rfl

@[simp]
lemma pullbackConeinC_snd {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z} :
    (pullbackConeinC f g).snd = sndinC _ _ := rfl

@[simp]
lemma pullbackinC_lift_fstinC {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z}
    (s : PullbackCone f g) :
    pullbackinC_lift s ≫ fstinC _ _ = s.fst := rfl

@[simp]
lemma pullbackinC_lift_fstinC_apply {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z}
    (s : PullbackCone f g) (x : s.pt) :
    ((pullbackinC_lift s).hom x).val.1 = s.fst.hom x := rfl

@[simp]
lemma pullbackinC_lift_sndinC {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z}
    (s : PullbackCone f g) :
    pullbackinC_lift s ≫ sndinC _ _ = s.snd := rfl

@[simp]
lemma pullbackinC_lift_sndinC_apply {X Y Z : ArtinResAlg Λ} {f : X ⟶ Z} {g : Y ⟶ Z}
    (s : PullbackCone f g) (x : s.pt) :
    ((pullbackinC_lift s).hom x).val.2 = s.snd.hom x := rfl

instance {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : HasPullback f g := by
  refine HasLimit.mk ?_
  refine { cone := (pullbackConeinC f g), isLimit := ?_ }
  apply isLimit_pullbackConeinC

instance : HasPullbacks (ArtinResAlg Λ) :=
  hasPullbacks_of_hasLimit_cospan _

/-! The arbitrary pullback given by `pullback` is isomorphic to `pullbackinC` -/
noncomputable def pullbackiso {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ≅ pullbackinC f g :=
  (IsLimit.conePointUniqueUpToIso (pullback.isLimit f g) (isLimit_pullbackConeinC f g))

@[simp]
lemma pullbackiso_hom_fst {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackiso f g).hom ≫ fstinC _ _ = pullback.fst _ _ := by rfl

@[simp]
lemma pullbackiso_hom_snd {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackiso f g).hom ≫ sndinC _ _ = pullback.snd _ _ := by rfl

@[simp]
lemma pullbackiso_inv_fst {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackiso f g).inv ≫ pullback.fst _ _ = fstinC _ _ := by
  rw [Iso.inv_comp_eq]
  apply pullbackiso_hom_fst

@[simp]
lemma pullbackiso_inv_snd {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullbackiso f g).inv ≫ pullback.snd _ _ = sndinC _ _ := by
  rw [Iso.inv_comp_eq]
  apply pullbackiso_hom_snd
