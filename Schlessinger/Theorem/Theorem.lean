import Schlessinger.Theorem.Defs
import Schlessinger.Theorem.Lemmas
import Schlessinger.Theorem.Proof1
import Schlessinger.RelativeCotangentSpace.MvPowerSeries

set_option linter.style.header false

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [IsComplete Λ]

local notation "tsze" => TrivSqZeroExt
local notation "k" => (ResidueField Λ)

variable {F : ArtinResAlg Λ ⥤ Type u} [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

theorem Schlessinger1 [H1 F] [H2 F] [H3 F] : ∃ x, IsHull F x :=
  ⟨_, proof1.ishull F⟩

instance Schlessinger2' (h : ∃ x, IsHull F x) : H2 F := by
  sorry

theorem Schlessinger2 (h : ∃ x, IsHull F x) :
    have := Schlessinger2' h
    H1 F ∧ H2 F ∧ H3 F := by
  sorry

theorem Schlessinger3 [H1 F] [H2 F] [H3 F] [H4 F] :
    ∃ x, Prorepresents F x := sorry

theorem Schlessinger4 (h : ∃ x, Prorepresents F x) :
    have := Schlessinger2' (h.imp (hull_of_prorepresents F))
    H1 F ∧ H2 F ∧ H3 F ∧ H4 F := sorry
