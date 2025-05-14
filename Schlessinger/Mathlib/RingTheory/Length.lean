import Mathlib.RingTheory.Length

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
variable {R M}
variable {N P : Type*} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
variable (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hf : Function.Injective f) (hg : Function.Surjective g)
variable (H : Function.Exact f g)

include hg in
lemma Module.length_eq_add_of_surjective : Module.length R M =
    Module.length R P + length R (LinearMap.ker g) := by
  rw [Module.length_eq_add_of_exact (LinearMap.ker g).subtype g (Submodule.subtype_injective _) hg
    (LinearMap.exact_subtype_ker_map g)]
  apply add_comm

include hg in
lemma Module.injective_of_eq_finite_length_of_surjective (h : Module.length R P ≠ ⊤) :
    Module.length R M = Module.length R P → Function.Injective g := by
  rw [Module.length_eq_add_of_exact (LinearMap.ker g).subtype g (Submodule.subtype_injective _) hg
    (LinearMap.exact_subtype_ker_map g)]
  have := (ENat.add_left_injective_of_ne_top h)
  intro h'
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot, ← length_eq_zero_iff (R := R)]
  apply this
  simpa using h'

include hg in
lemma Module.bijective_of_eq_finite_length_of_surjective (h : Module.length R P ≠ ⊤) :
    Module.length R M = Module.length R P → Function.Bijective g :=
  fun h' ↦ ⟨Module.injective_of_eq_finite_length_of_surjective g hg h h', hg⟩

variable (R S M : Type*) [Ring R] [AddCommGroup M] [Module R M]
variable [Ring S] [SMul R S] [Module S M] [IsScalarTower R S M]
-- this might be bad because usually i think its S R M instead...

@[simp]
lemma Module.length_quot_restrictScalars (N : Submodule S M) :
    Module.length R (M ⧸ (N.restrictScalars S)) = Module.length R (M ⧸ N) :=
  (Submodule.Quotient.restrictScalarsEquiv R N).length_eq

@[simp]
lemma Module.length_restrictScalars (N : Submodule S M) :
    Module.length R (N.restrictScalars S) = Module.length R N := rfl

lemma Module.length_le_of_tower : Module.length S M ≤ Module.length R M := by
  simp only [Module.length, WithBot.unbot_le_iff, WithBot.coe_unbot]
  apply Order.krullDim_le_of_strictMono (Submodule.restrictScalars _)
  tauto
