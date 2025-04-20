import Mathlib.DeformationTheory.Categories
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki

-- set_option profiler true

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable {Λ : Type u} [CommRing Λ]

/- ## C has pullbacks -/

variable {X : Type v} [CommRing X] [Algebra Λ X]
variable {Y : Type v} [CommRing Y] [Algebra Λ Y]
variable {Z : Type v} [CommRing Z] [Algebra Λ Z]
variable (f : X →ₐ[Λ] Z) (g : Y →ₐ[Λ] Z)

def pullbackSubalgebra : Subalgebra Λ (Prod X Y) where
  carrier := {(x, y) : X × Y | f x = g y}
  mul_mem' := by aesop
  add_mem' := by aesop
  algebraMap_mem' := by aesop

-- @[simp]
lemma pullbackprop (x : pullbackSubalgebra f g) : f x.1.1 = g x.1.2 := x.2

@[simps!]
def pullbackSubalgebra_fst :
  pullbackSubalgebra f g →ₐ[Λ] X := (AlgHom.fst _ _ _).comp (Subalgebra.val _)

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

variable [IsLocalAlgebra Λ X] [IsLocalAlgebra Λ Y] [IsLocalAlgebra Λ Z]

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

instance : IsLocalAlgebra Λ (pullbackSubalgebra f g) := ⟨⟩

instance isLocalHom_fst : IsLocalHom (pullbackSubalgebra_fst f g) where
  map_nonunit := by simp [isunit_iff_fst_pullback]

instance isLocalHom_snd : IsLocalHom (pullbackSubalgebra_snd f g) where
  map_nonunit := by simp [isunit_iff_fst_pullback, isunit_iff_pullback]

variable [isArtinResAlg Λ X] [isArtinResAlg Λ Y] [isArtinResAlg Λ Z]

instance : IsResidueAlgebra Λ (pullbackSubalgebra f g) :=
  IsResidueAlgebra.isResidueAlg_of_localHom (pullbackSubalgebra_fst f g)

variable [IsLocalRing Λ]

instance instIsArtinianPullback : IsArtinianRing (pullbackSubalgebra f g) := by
  rw [isArtinianRing_iff_isFiniteLength, ← Module.length_ne_top_iff, length_eq (Λ := Λ)]
  rw [← LinearEquiv.length_eq (Subalgebra.toSubmoduleEquiv (pullbackSubalgebra f g))]
  rw [Module.length_submodule, ←  lt_top_iff_ne_top]
  apply Submodule.height_lt_top

----- why slow
@[simp]
def pullbackinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : ArtinResAlg Λ :=
  @ArtinResAlg.of Λ _ ↥(pullbackSubalgebra f.hom g.hom) _ _ _ (instIsArtinianPullback f.hom g.hom) _

@[simp]
def fstinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackinC f g ⟶ X :=
  LocalAlg.ofHom' (pullbackSubalgebra_fst f.hom g.hom) (isLocalHom_fst f.hom g.hom)

@[simp]
def sndinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : pullbackinC f g ⟶ Y :=
  LocalAlg.ofHom' (pullbackSubalgebra_snd f.hom g.hom) (isLocalHom_snd f.hom g.hom)

def pullbackConeinC {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PullbackCone f g := by
  apply PullbackCone.mk (fstinC f g) (sndinC f g)
  simp_all only [pullbackinC, fstinC, sndinC]
  apply LocalAlg.hom_ext
  ext
  apply pullbackprop


instance {X Y Z : ArtinResAlg Λ} (f : X ⟶ Z) (g : Y ⟶ Z) : HasPullback f g := by
  refine HasLimit.mk ?_
  refine { cone := (pullbackConeinC f g), isLimit := ?_ }
  refine PullbackCone.IsLimit.mk ?lift ?a ?b ?c ?d
  · intro s
    set h : s.pt →ₐ[Λ] (pullbackSubalgebra f.hom g.hom) :=
      ((PullbackCone.fst s).hom.prod (PullbackCone.snd s).hom).codRestrict _ (
        by
          intro x
          change _ = _
          have := PullbackCone.condition s
          apply_fun (LocalAlg.Hom.hom · x) at this
          exact this
      )
    have : IsLocalHom h := {
      map_nonunit := by
        intro a ha
        simp_all only [isunit_iff_fst_pullback, AlgHom.coe_codRestrict, AlgHom.prod_apply,
          isUnit_map_iff, h]
    }
    exact LocalAlg.ofHom h
  · rfl_cat
  · rfl_cat
  · intro s m h1 h2
    ext x
    apply_fun (LocalAlg.Hom.hom · x) at h1 h2
    erw [LocalAlg.hom_comp] at h1 h2
    simp_all only [pullbackinC, fstinC, LocalAlg.hom_ofHom, AlgHom.coe_comp, Function.comp_apply,
      sndinC, concreteHom, carrier_obj_of]
    ext <;> simp_all only [pullbackSubalgebra_fst_apply, pullbackSubalgebra_snd_apply,
      AlgHom.coe_codRestrict, AlgHom.prod_apply]

instance : HasPullbacks (ArtinResAlg Λ) :=
  hasPullbacks_of_hasLimit_cospan _
