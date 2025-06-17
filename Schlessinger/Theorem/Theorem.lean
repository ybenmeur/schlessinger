import Schlessinger.Theorem.Defs
import Schlessinger.Theorem.Lemmas
import Schlessinger.RelativeCotangentSpace.MvPowerSeries

set_option linter.style.header false

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]

local notation "tsze" => TrivSqZeroExt
local notation3 "k" => (ResidueField Λ)

variable {F : ArtinResAlg Λ ⥤ Type u} [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

theorem Schlessinger1 (h1 : H1 F) [H2 F] (h3 : H3 F) : Nonempty (Hull F) := by
  -- use (proof1.procouple F (Module.finrank (ResidueField Λ) (tangentSpace F)))
  sorry

instance Schlessinger2' (h : Nonempty (Hull F)) : H2 F := by
  sorry

theorem Schlessinger2 (h : Nonempty (Hull F)) :
    have := Schlessinger2' h
    H1 F ∧ H2 F ∧ H3 F := by
  sorry

theorem Schlessinger3 (h1 : H1 F) [H2 F] (h3 : H3 F) (h4 : H4 F) :
    ∃ (x : Procouple F), Prorepresents F x := sorry

lemma hull_of_prorepresents (h : ∃ (x : Procouple F), Prorepresents F x) : Nonempty (Hull F) :=
  sorry

theorem Schlessinger4 (h : ∃ (x : Procouple F), Prorepresents F x) :
    have := Schlessinger2' (hull_of_prorepresents h)
    H1 F ∧ H2 F ∧ H3 F ∧ H4 F := sorry
