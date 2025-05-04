import Schlessinger.Defs

set_option linter.style.header false

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : ArtinResAlg Λ) (B : ProArtinResAlg Λ)

-- instance : IsLocalAlgebra Λ (ResidueField Λ) := ⟨⟩

variable (F : ArtinResAlg Λ ⥤ Type u) [Unique (F.obj (.of _ (ResidueField Λ)))]

/-- the maps that appear in the conditions -/
noncomputable def themap {A A' A'' : ArtinResAlg Λ} (f : A' ⟶ A) (g : A'' ⟶ A) :
    F.obj (pullback f g) ⟶ pullback (F.map f) (F.map g) :=
  pullbackComparison F f g

def H1 :=
  ∀ (A A' A'' : ArtinResAlg Λ) (f : A' ⟶ A) (g : A'' ⟶ A),
    IsSmallExtension g → Surjective (themap F f g)

def residuefield_in_C : ArtinResAlg Λ := .of Λ (ResidueField Λ)

---- TODO : define the residue maps as a Hom in general
def residuehom_keps : dualNumber_in_C ⟶ residuefield_in_C (Λ:=Λ) := sorry

class H2 : Prop where
  cond : ∀ (A' : ArtinResAlg Λ) (f : A' ⟶ residuefield_in_C),
    Bijective (themap F f residuehom_keps)

instance [H2 F] : AddCommMonoid (tangentSpaceF F) := sorry
instance [H2 F] : Module (ResidueField Λ) (tangentSpaceF F) := sorry

def H3 [H2 F] := Module.Finite (ResidueField Λ) (tangentSpaceF F)

theorem Schlessinger1 (h1 : H1 F) [H2 F] (h3 : H3 F) : Nonempty (Hull F) := sorry

def H4 :=
  ∀ (A A' : ArtinResAlg Λ) (f : A' ⟶ A),
    IsSmallExtension f → Surjective (themap F f f)

theorem Schlessinger2 (h1 : H1 F) [H2 F] (h3 : H3 F) (h4 : H4 F) :
    ∃ (x : Procouple F), Prorepresents F x := sorry
