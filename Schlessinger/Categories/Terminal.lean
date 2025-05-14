import Schlessinger.Categories.ArtinResAlg
import Schlessinger.Categories.HasPullbacks

/-! The residue field of `Λ` is a terminal object of the category of local `Λ`-residuealgebras.
(shown for `ArtinResAlg` here) -/

universe u v

open CategoryTheory IsLocalRing Deformation Limits

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

noncomputable def isTerminal_residueField : IsTerminal (ArtinResAlg.of Λ (ResidueField Λ)) := by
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
    simp [Algebra.ofId_apply]
    rw [(residue_eq_zero_iff _).mpr c]
    have : ¬ IsUnit (f.hom b) := by aesop
    simp only [EmbeddingLike.map_eq_zero_iff]
    by_contra hc
    apply this
    exact IsUnit.mk0 _ hc

-- "another" universe issue...
instance : HasTerminal (ArtinResAlg.{u, u} Λ) := (isTerminal_residueField Λ).hasTerminal

instance : HasBinaryProducts (ArtinResAlg.{u, u} Λ) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks (ArtinResAlg Λ)
