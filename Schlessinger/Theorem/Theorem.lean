import Schlessinger.Theorem.Defs

set_option linter.style.header false

universe u v

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : ArtinResAlg Λ) (B : ProArtinResAlg Λ)

local notation "tsze" => TrivSqZeroExt
local notation3 "k" => (ResidueField Λ)

variable (F : ArtinResAlg Λ ⥤ Type u) [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F]

theorem Schlessinger1 (h1 : H1 F) [H2 F] (h3 : H3 F) : Nonempty (Hull F) := sorry

theorem Schlessinger2 (h1 : H1 F) [H2 F] (h3 : H3 F) (h4 : H4 F) :
    ∃ (x : Procouple F), Prorepresents F x := sorry
