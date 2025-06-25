import Schlessinger.Categories.ProArtinResAlg
import Schlessinger.Categories.HasPullbacks
import Schlessinger.Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts

/-! The residue field of `Λ` is a terminal object of the category of local `Λ`-residuealgebras.
(shown for `ArtinResAlg` here) -/

universe u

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
def residuehom_artin (Y : ArtinResAlg Λ) : Y ⟶ (ArtinResAlg.of Λ (ResidueField Y)) :=
  ArtinResAlg.ofHom ((AlgHom.restrictScalars Λ (Algebra.ofId Y (ResidueField Y))))

@[simp]
def residuehom_proartin (Y : ProArtinResAlg Λ) : Y ⟶ (ProArtinResAlg.of Λ (ResidueField Y)) :=
  ProArtinResAlg.ofHom ((AlgHom.restrictScalars Λ (Algebra.ofId Y (ResidueField Y))))

@[simps!]
noncomputable def residuefieldiso_artin (Y : ArtinResAlg Λ) :
    ArtinResAlg.of Λ (ResidueField Λ) ≅ ArtinResAlg.of Λ (ResidueField Y) :=
  ArtinResAlg.ofEquiv (IsResidueAlgebra.algEquiv Λ Y)

@[simps!]
noncomputable def residuefieldiso_proartin (Y : ProArtinResAlg Λ) :
    ProArtinResAlg.of Λ (ResidueField Λ) ≅ ProArtinResAlg.of Λ (ResidueField Y) :=
  ProArtinResAlg.ofEquiv (IsResidueAlgebra.algEquiv Λ Y)

alias isTerminal_residueField_artin := ArtinResAlg.isTerminalResidueField

noncomputable def isTerminal_residueField_artin' (Y : ArtinResAlg Λ) :
    IsTerminal (ArtinResAlg.of Λ (ResidueField Y)) :=
  .ofIso isTerminal_residueField_artin (residuefieldiso_artin _ _)

alias isTerminal_residueField_proartin := ProArtinResAlg.isTerminalResidueField

noncomputable def isTerminal_residueField_proartin' (Y : ProArtinResAlg Λ) :
    IsTerminal (ProArtinResAlg.of Λ (ResidueField Y)) :=
  .ofIso isTerminal_residueField_proartin (residuefieldiso_proartin _ _)

-- "another" universe issue...
instance : HasTerminal (ArtinResAlg Λ) := isTerminal_residueField_artin.hasTerminal
instance : HasTerminal (ProArtinResAlg Λ) := isTerminal_residueField_proartin.hasTerminal

instance : HasBinaryProducts (ArtinResAlg Λ) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks (ArtinResAlg Λ)
