import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Defs

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}
  [AddCommGroup M'] [Module R M']

@[stacks 00DV "(9)"]
lemma nakayama9 (h1 : IsNilpotent I) {N : Submodule R M} (h2 : I • N = N) : N = ⊥ := by
  have (n) : I ^ n • N = N := by
    induction n
    · simp
    · rwa [pow_add, pow_one, mul_smul, h2]
  have ⟨n, hn⟩ := h1
  specialize this n
  rw [hn, zero_smul] at this
  exact this.symm

lemma nakayama10' (h1 : IsNilpotent I) {N N' : Submodule R M} (hNN : N' ≤ N ⊔ I • N') :
    N ⊔ N' = N := by
  suffices ∀ n, N ⊔ N' = N ⊔ (I ^ n) • N' by
    have ⟨n, hn⟩ := h1
    specialize this n
    rw [hn, zero_smul, ← bot_eq_zero, sup_bot_eq] at this
    exact this
  intro n
  induction' n with n hn generalizing N'
  · simp
  · apply le_antisymm
    · have h2 := (Submodule.smul_mono (le_refl I)) hNN
      rw [Submodule.smul_sup] at h2
      specialize hn (le_trans h2 (sup_le_sup_right Submodule.smul_le_right _))
      apply sup_le le_sup_left
      apply le_trans hNN
      rw [hn, pow_add, mul_smul, pow_one]
    · exact (sup_le_sup_left (Submodule.smul_le.2 fun _ _ _ => Submodule.smul_mem _ _) _)

lemma nakayama10'' (h1 : IsNilpotent I) {N N' : Submodule R M} (hNN : N' ≤ N ⊔ I • N') :
    N ⊔ I • N' = N := by
  rw [← nakayama10' h1 hNN, sup_assoc, sup_eq_left.mpr Submodule.smul_le_right]

@[stacks 00DV "(10)"]
lemma nakayama10 (h1 : IsNilpotent I) {N N' : Submodule R M} (hNN : ⊤ ≤ N ⊔ I • N') :
    N = ⊤ := by
  rw [← top_le_iff.mp hNN]
  symm
  apply nakayama10'' h1
  apply le_trans le_top hNN

@[stacks 00DV "(11)"]
lemma nakayama11 (h1 : IsNilpotent I) (f : M' →ₗ[R] M) :
    Function.Surjective ((Submodule.mkQ (I • ⊤)).comp f) → Function.Surjective f := by
  intro h
  suffices (⊤ : Submodule R M) ≤ (LinearMap.range f) ⊔ (I • ⊤ : Submodule R M)   by
    rw [← LinearMap.range_eq_top]
    apply nakayama10 h1 this
  rintro y -
  obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk y)
  rw [Submodule.mem_sup]
  refine ⟨f x, ?_, y - f x, ?_, ?_⟩
  · exact LinearMap.mem_range_self f x
  · simp at hx
    exact (Submodule.Quotient.eq (I • ⊤)).mp (id (Eq.symm hx))
  · abel

alias surjective_of_surjective_mod_nilpotent := nakayama11
