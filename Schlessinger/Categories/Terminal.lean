import Schlessinger.Categories.ProArtinResAlg
import Schlessinger.Categories.HasPullbacks
import Schlessinger.Mathlib.Algebra.Algebra.Hom

/-! The residue field of `Λ` is a terminal object of the category of local `Λ`-residuealgebras.
(shown for `ArtinResAlg` here) -/

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable (Λ Y : Type u) [CommRing Λ] [IsLocalRing Λ]
  [CommRing Y] [Algebra Λ Y] [IsLocalRing Y] [IsLocalHom (algebraMap Λ Y)]

instance : IsLocalHom ((AlgHom.restrictScalars Λ (Algebra.ofId Y (ResidueField Y)))) := by
  apply AlgHom.isLocalHom_of_isLocalHom_toRingHom (h:=?_)
  simp
  infer_instance

instance : IsLocalHom (algebraMap Λ (ResidueField Y)) := by
  rw [IsScalarTower.algebraMap_eq Λ Y]
  infer_instance

@[simp]
def residuehom : (LocalAlg.of Λ Y) ⟶ (LocalAlg.of Λ (ResidueField Y)) :=
  LocalAlg.ofHom ((AlgHom.restrictScalars Λ (Algebra.ofId Y (ResidueField Y))))

@[simp]
def residuehom_artin (Y : ArtinResAlg Λ) : Y ⟶ (ArtinResAlg.of Λ (ResidueField Y)) :=
  LocalAlg.ofHom ((AlgHom.restrictScalars Λ (Algebra.ofId Y (ResidueField Y))))

@[simp]
def residuehom_proartin (Y : ProArtinResAlg Λ) : Y ⟶ (ProArtinResAlg.of Λ (ResidueField Y)) :=
  LocalAlg.ofHom ((AlgHom.restrictScalars Λ (Algebra.ofId Y (ResidueField Y))))

@[simps!]
noncomputable def residuefieldiso [IsResidueAlgebra Λ Y] :
    LocalAlg.of Λ (ResidueField Λ) ≅ LocalAlg.of Λ (ResidueField Y) :=
  (IsResidueAlgebra.algEquiv Λ Y).toLocalAlgIso

@[simps!]
noncomputable def residuefieldiso_artin (Y : ArtinResAlg Λ) :
    ArtinResAlg.of Λ (ResidueField Λ) ≅ ArtinResAlg.of Λ (ResidueField Y) :=
  CategoryTheory.ObjectProperty.isoMk _ (IsResidueAlgebra.algEquiv Λ Y).toLocalAlgIso

@[simps!]
noncomputable def residuefieldiso_proartin (Y : ProArtinResAlg Λ) :
    ProArtinResAlg.of Λ (ResidueField Λ) ≅ ProArtinResAlg.of Λ (ResidueField Y) :=
  CategoryTheory.ObjectProperty.isoMk _ (IsResidueAlgebra.algEquiv Λ Y).toLocalAlgIso

noncomputable def isTerminal_residueField_artin : IsTerminal (ArtinResAlg.of Λ (ResidueField Λ)) := by
  refine IsTerminal.ofUniqueHom ?_ ?_
  · intro X
    refine LocalAlg.ofHom' ?_ ?_
    · apply (IsResidueAlgebra.algEquiv Λ X).symm.toAlgHom.comp
      apply AlgHom.restrictScalars Λ (S:=X)
      apply Algebra.ofId
    · infer_instance
  · intro X f
    ext x
    obtain ⟨a, b, c, _, _⟩ := decomposition Λ x
    simp [obj_of]
    apply_fun (IsResidueAlgebra.algEquiv Λ X)
    simp [Algebra.ofId_apply, ← LocalAlg.LocalAlgHom.hom'_coe]
    rw [(residue_eq_zero_iff _).mpr c]
    have : ¬ IsUnit (f.hom b) := by simp_all [-isUnit_iff_ne_zero]
    simp only [EmbeddingLike.map_eq_zero_iff]
    by_contra hc
    apply this
    exact IsUnit.mk0 _ hc

noncomputable def isTerminal_residueField_artin' (Y : ArtinResAlg Λ) :
    IsTerminal (ArtinResAlg.of Λ (ResidueField Y)) :=
  .ofIso (isTerminal_residueField_artin _) (residuefieldiso_artin _ _)

noncomputable def isTerminal_residueField_proartin : IsTerminal (ProArtinResAlg.of Λ (ResidueField Λ)) := by
  refine IsTerminal.ofUniqueHom ?_ ?_
  · intro X
    refine LocalAlg.ofHom' ?_ ?_
    · apply (IsResidueAlgebra.algEquiv Λ X).symm.toAlgHom.comp
      apply AlgHom.restrictScalars Λ (S:=X)
      apply Algebra.ofId
    · infer_instance
  · intro X f
    ext x
    obtain ⟨a, b, c, _, _⟩ := decomposition Λ x
    simp [ProArtinResAlg.obj_of]
    apply_fun (IsResidueAlgebra.algEquiv Λ X)
    simp [Algebra.ofId_apply, ← LocalAlg.LocalAlgHom.hom'_coe]
    rw [(residue_eq_zero_iff _).mpr c]
    have : ¬ IsUnit (f.hom b) := by aesop
    simp only [EmbeddingLike.map_eq_zero_iff]
    by_contra hc
    apply this
    exact IsUnit.mk0 _ hc

noncomputable def isTerminal_residueField_proartin' (Y : ProArtinResAlg Λ) :
    IsTerminal (ProArtinResAlg.of Λ (ResidueField Y)) :=
  .ofIso (isTerminal_residueField_proartin _) (residuefieldiso_proartin _ _)

-- "another" universe issue...
instance : HasTerminal (ArtinResAlg.{u, u} Λ) := (isTerminal_residueField_artin Λ).hasTerminal
instance : HasTerminal (ProArtinResAlg.{u, u} Λ) := (isTerminal_residueField_proartin Λ).hasTerminal

instance : HasBinaryProducts (ArtinResAlg.{u, u} Λ) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks (ArtinResAlg Λ)
