import Mathlib.RingTheory.AdicCompletion.Algebra
import Schlessinger.Unused.Mathlib.RingTheory.AdicCompletion.Basic

suppress_compilation

open Submodule

variable {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
variable {M : Type*} [AddCommGroup M] [Module R M]

namespace AdicCompletion

variable (R S) in
/-- The canonical algebra morphism to the completion. -/
def ofₐ [Algebra S R] : R →ₐ[S] AdicCompletion I R :=
  AlgHom.ofLinearMap (of I R) rfl (fun _ _ ↦ rfl)

variable (R S) in
/-- The algebra equivalence of an `I`-adially complete algebra. -/
@[simps!]
def algEquiv [Algebra S R] [IsAdicComplete I R] : R ≃ₐ[S] AdicCompletion I R :=
  AlgEquiv.ofLinearEquiv ((linEquiv I R).restrictScalars S) rfl (fun _ _ ↦ rfl)

variable (R S) in
/-- The ring equivalence of an `I`-adially complete ring. -/
@[simps!]
def ringEquiv [IsAdicComplete I R] : R ≃+* AdicCompletion I R := (algEquiv R R I).toRingEquiv

example [Algebra S R] [IsAdicComplete I R] : ofₐ R S I = algEquiv R S I := rfl

end AdicCompletion
