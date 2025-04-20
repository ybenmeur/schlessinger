import Mathlib.DeformationTheory.Defs

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : ArtinResAlg Λ) (B : ProArtinResAlg Λ)

instance : IsResidueAlgebra Λ Λ where
  isSurjective' := by simp_all only [ResidueField.algebraMap_eq]; exact residue_surjective

instance : IsResidueAlgebra Λ (ResidueField Λ) where
  isSurjective' := by
    intro
    sorry
    -- i want that the residuefield of a field is trivial (it wont literally be equal :( though)

instance : IsLocalHom (algebraMap Λ (ResidueField Λ)) :=
  ResidueField.algebraMap_eq Λ ▸ isLocalHom_residue

instance : IsLocalAlgebra Λ (ResidueField Λ) := ⟨⟩

variable (F : ArtinResAlg Λ ⥤ Type u) [Unique (F.obj (.of _ (ResidueField Λ)))]

/-- the maps that appear in the conditions -/
noncomputable def themap {A A' A'' : ArtinResAlg Λ} (f : A' ⟶ A) (g : A'' ⟶ A) :
    F.obj (pullback f g) ⟶ pullback (F.map f) (F.map g) :=
  pullbackComparison F f g

def H1 :=
  ∀ (A A' A'' : ArtinResAlg Λ) (f : A' ⟶ A) (g : A'' ⟶ A),
    isSmallExtension g → Surjective (themap F f g)

def residuefield_in_C : ArtinResAlg Λ := sorry

---- name
def idkwhatthismapis : dualNumber_in_C ⟶ residuefield_in_C (Λ:=Λ) := sorry

class H2 : Prop where
  cond : ∀ (A' : ArtinResAlg Λ) (f : A' ⟶ residuefield_in_C),
    Bijective (themap F f idkwhatthismapis)

instance [H2 F] : AddCommMonoid (tangentspaceF F) := sorry
instance [H2 F] : Module (ResidueField Λ) (tangentspaceF F) := sorry

def H3 [H2 F] := Module.Finite (ResidueField Λ) (tangentspaceF F)

theorem Schlessinger1 (h1 : H1 F) [H2 F] (h3 : H3 F) : ∃ (x : procouple F), hull F x := sorry

def H4 :=
  ∀ (A A' : ArtinResAlg Λ) (f : A' ⟶ A),
    isSmallExtension f → Surjective (themap F f f)

theorem Schlessinger2 (h1 : H1 F) [H2 F] (h3 : H3 F) (h4 : H4 F) :
    ∃ (x : procouple F), prorepresents F x := sorry
