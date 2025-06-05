import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Noetherian.Defs

variable (R : Type*) [CommRing R]

open PowerSeries

instance [IsNoetherianRing R] : IsNoetherianRing R⟦X⟧ := sorry
