import Mathlib.RingTheory.AdicCompletion.Basic


suppress_compilation

open Submodule

variable {R S T : Type*} [CommRing R] (I : Ideal R)
variable (M : Type*) [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]

namespace AdicCompletion

theorem incl_injective : Function.Injective (incl I M) := Subtype.val_injective

theorem of_injective [IsHausdorff I M] : Function.Injective (of I M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [IsHausdorff.eq_iff_smodEq (I:=I)]
  intro n
  apply_fun eval I M n at ha
  simp_all
  rwa [@SModEq.zero]

theorem isHausdorff_iff_of_injective : IsHausdorff I M ↔ Function.Injective (of I M) := by
  refine ⟨fun _ ↦ of_injective I M, fun h ↦ ?_⟩
  rw [injective_iff_map_eq_zero] at h
  rw [isHausdorff_iff]
  intro x hx
  apply h
  ext n
  simp only [map_zero, of_apply, mkQ_apply, val_zero, Pi.zero_apply]
  exact hx n

theorem of_surjective [h : IsPrecomplete I M] : Function.Surjective (of I M) := by
  intro y
  apply induction_on I M y
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := IsPrecomplete.prec h hy
  use x
  ext n
  simp only [of_apply, mkQ_apply, mk_apply_coe, ← SModEq.def]
  exact (hx n).symm

theorem isPrecomplete_iff_of_surjective : IsPrecomplete I M ↔ Function.Surjective (of I M) := by
  refine ⟨fun _ ↦ of_surjective I M, fun h ↦ ?_⟩
  rw [isPrecomplete_iff]
  intro f hf
  obtain ⟨a, b⟩ := h (mk I M ⟨f, hf⟩)
  use a
  intro n
  apply_fun eval I M n at b
  simp_all [SModEq.def]

/-- The linear equivalence of an `I`-adially complete module. -/
@[simps!]
def linEquiv [IsAdicComplete I M] : M ≃ₗ[R] AdicCompletion I M :=
  .ofBijective (of I M) ⟨of_injective _ _, of_surjective _ _⟩

end AdicCompletion

namespace LinearEquiv

theorem isPrecomplete [h : IsPrecomplete I M] (e : M ≃ₗ[R] N) : IsPrecomplete I N := by
  simp_all only [isPrecomplete_iff]
  intro f hf
  set g := fun n ↦ e.symm (f n)
  specialize h g
  have : (∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (I ^ m • ⊤ : Submodule R M)]) := by
    intro n m hnm
    specialize hf hnm
    have := SModEq.map hf e.symm.toLinearMap
    simp_all [g]
  obtain ⟨l, hl⟩ := h this
  use e l
  have (n) := SModEq.map (hl n) e.toLinearMap
  simp_all [g]

end LinearEquiv

namespace RingEquiv

variable (R S : Type*) [CommRing R] [CommRing S]
variable (I : Ideal R) (J : Ideal S)

theorem isPrecomplete [h' : IsPrecomplete I R] (e : R ≃+* S) (h : I.map e = J) :
    IsPrecomplete J S := by
  simp_all only [isPrecomplete_iff, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  intro f hf
  have (n) : (I ^ n).mapHom e = (I.mapHom e) ^ n := RingHom.map_pow (Ideal.mapHom e) I n
  simp_all only [Ideal.mapHom_apply]
  simp_rw [← this, ← Ideal.symm_apply_mem_of_equiv_iff] at hf ⊢
  specialize h' (fun n ↦ e.symm (f n))
  simp_all only [map_sub, implies_true, forall_const]
  obtain  ⟨l, hl⟩ := h'
  use e l
  simp_all

end RingEquiv
