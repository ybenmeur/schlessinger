import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Noetherian.Defs

variable (R σ : Type*) [CommRing R]

instance [IsNoetherianRing R] [Finite σ] : IsNoetherianRing (MvPowerSeries σ R) := sorry
