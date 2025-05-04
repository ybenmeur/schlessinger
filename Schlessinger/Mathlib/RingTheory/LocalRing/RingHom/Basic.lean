import Mathlib.RingTheory.LocalRing.RingHom.Basic

variable {R S T : Type*}
section

variable [Semiring R] [Semiring S] [Semiring T]

theorem isLocalHom_of_comp_surj (f : R →+* S) (g : S →+* T) (h : Function.Surjective f)
    [IsLocalHom (g.comp f)] : IsLocalHom g where
  map_nonunit := by
    intro a ha
    obtain ⟨b, hb⟩ := h a
    subst hb
    apply RingHom.isUnit_map f
    exact (isUnit_map_iff (g.comp f) b).mp ha

end
