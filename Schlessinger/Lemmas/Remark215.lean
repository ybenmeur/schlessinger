import Schlessinger.Lemmas.SmallExtensions
import Schlessinger.Categories.Products

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

open Function RingHom IsLocalRing Deformation IsResidueAlgebra TrivSqZeroExt CategoryTheory

namespace rk215

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p) [IsSmallExtension p]

def hom1 := fstinC p p

noncomputable instance : Module (ResidueField Λ) (ker p.hom) :=
  inferInstanceAs (Module (ResidueField Λ) (RestrictScalars (ResidueField Λ) (ResidueField B) (ker p.hom)))

instance : IsScalarTower (ResidueField Λ) (ResidueField B) (ker p.hom) :=
  RestrictScalars.isScalarTower _ _ _

instance : IsScalarTower Λ (ResidueField Λ) (ker p.hom) where
  smul_assoc x y z := by
   obtain ⟨z, hz⟩ := z
   ext
   simp only [SetLike.val_smul_of_tower, Algebra.smul_def, mul_smul]
   rfl

instance : Module.Finite Λ (ker p.hom) := by
  change Module.Finite Λ ↥((ker (LocalAlg.Hom.hom p)).restrictScalars Λ)
  rw [Module.Finite.iff_fg]
  apply IsNoetherian.noetherian

instance : Module.Finite (ResidueField Λ) (ker p.hom) :=
  Module.Finite.of_restrictScalars_finite Λ _ _

-- noncomputable def residueΛ : A →ₐ[Λ] ResidueField Λ := by
--   apply (algEquiv Λ A).symm.toAlgHom.comp
--   exact Algebra.algHom Λ (↑A.obj) (ResidueField ↑A.obj)

variable (Λ) in
@[simp]
noncomputable def residueΛhom (Y : ArtinResAlg Λ) : Y ⟶ (ArtinResAlg.of Λ (ResidueField Λ)) :=
  (residuehom_artin Λ Y) ≫ (residuefieldiso_artin Λ Y).inv

omit [IsSmallExtension p] in
lemma residueΛeq : fstinC p p ≫ residueΛhom Λ B = sndinC p p ≫ residueΛhom Λ B := by
  apply Limits.IsTerminal.hom_ext
  exact isTerminal_residueField_artin Λ

omit [IsSmallExtension p] in
lemma mem_kerp (x : pullbackinC p p) : x.val.1 - x.val.2 ∈ ker p.hom := by
  rw [mem_ker, map_sub, sub_eq_zero]
  apply pullbackprop

noncomputable def hom2_alghom : pullbackinC p p →ₐ[Λ] tsze_C Λ (ker p.hom) where
  toFun x := inl ((fstinC p p ≫ residueΛhom Λ B) x) + inr ⟨fstinC _ _ x - sndinC _ _ x, mem_kerp p x⟩
  map_one' := by simp; rfl
  map_mul' x y := by simp; sorry
  map_zero' := by simp; rfl
  map_add' x y := by sorry
  commutes' := sorry

noncomputable def hom2 : pullbackinC p p ⟶ tsze_C Λ (ker p.hom) := ArtinResAlg.ofHom' (hom2_alghom p)

noncomputable def hom := productlift (isTerminal_residueField_artin Λ) (hom1 p) (hom2 p)

noncomputable def inv1 : pullbackproduct B (tsze_C Λ ↥(ker (LocalAlg.Hom.hom p))) (ArtinResAlg.of Λ (ResidueField Λ))
  (isTerminal_residueField_artin Λ) ⟶ B := (productcone B (tsze_C Λ ↥(ker (LocalAlg.Hom.hom p))) (ArtinResAlg.of Λ (ResidueField Λ))
  (isTerminal_residueField_artin Λ)).fst

@[simp]
lemma inv1_apply (x : pullbackproduct B (tsze_C Λ ↥(ker (LocalAlg.Hom.hom p))) (ArtinResAlg.of Λ (ResidueField Λ))
  (isTerminal_residueField_artin Λ)) : inv1 p x = x.val.1 := rfl

@[simps]
noncomputable def inv2_alghom : pullbackproduct B (tsze_C Λ ↥(ker (LocalAlg.Hom.hom p))) (ArtinResAlg.of Λ (ResidueField Λ))
  (isTerminal_residueField_artin Λ) →ₐ[Λ] B where
  toFun x := fstinC _ _ x + (sndHom _ _ (sndinC _ _ x))
  map_one' := by simp
  map_mul' x y := by simp  [map_mul, snd_mul, tsze_C]; sorry
  map_zero' := by simp
  map_add' := by simp; sorry
  commutes' r := by simp; sorry

noncomputable def inv2 := ArtinResAlg.ofHom (inv2_alghom p)

lemma inv12comm : inv1 p ≫ p = inv2 p ≫ p := by
  ext x
  change p.hom x.val.1 = p.hom (x.val.1 + x.val.2.2)
  simp
  exact x.val.2.2.2

noncomputable def inv : pullbackproduct B (tsze_C Λ ↥(ker (LocalAlg.Hom.hom p))) (ArtinResAlg.of Λ (ResidueField Λ))
  (isTerminal_residueField_artin Λ) ⟶ pullbackinC p p :=
  ArtinResAlg.ofHom' (lift_alghom (Limits.PullbackCone.mk (inv1 p) (inv2 p) (inv12comm p)))

noncomputable def iso : pullbackinC p p ≅
    pullbackproduct B (tsze_C Λ ↥(ker (LocalAlg.Hom.hom p))) (ArtinResAlg.of Λ (ResidueField Λ))
      (isTerminal_residueField_artin Λ) where
  hom := hom p
  inv := inv p
  hom_inv_id := by
    apply Limits.PullbackCone.IsLimit.hom_ext (isLimit_pullbackConeinC _ _)
    · ext
      simp
      sorry
    · ext
      simp
      sorry
  inv_hom_id := by
    apply Limits.BinaryFan.IsLimit.hom_ext (islimitproduct _ _ _ _)
    · ext
      simp
      sorry
    · ext
      simp
      sorry
