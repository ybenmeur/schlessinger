import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Schlessinger.Mathlib.RingTheory.PowerSeries.Noetherian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Finite.Card

open MvPowerSeries PowerSeries

variable (R σ τ : Type*) [CommRing R]

namespace MvPowerSeries

@[simps! apply symm_apply]
def equivCongrLeft (e : σ ≃ τ) : MvPowerSeries σ R ≃ MvPowerSeries τ R :=
  Equiv.arrowCongr' (Finsupp.equivCongrLeft e) (Equiv.refl R)

def ringEquivCongrLeft (e : σ ≃ τ) : MvPowerSeries σ R ≃+* MvPowerSeries τ R where
  __ := equivCongrLeft _ _ _ e
  map_mul' x y := by
    classical
    ext
    simp only [coeff_apply, Equiv.toFun_as_coe, equivCongrLeft_apply]
    simp only [← coeff_apply, coeff_mul]
    simp only [coeff_apply, equivCongrLeft_apply, ← Finsupp.equivCongrLeft_apply,
      ← Finsupp.equivCongrLeft_symm]
    rw [Finset.sum_equiv (Equiv.prodCongr (Finsupp.equivCongrLeft e) (Finsupp.equivCongrLeft e))]
    · simp only [Finset.mem_antidiagonal, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Prod.forall]
      intro a b
      rw [← Equiv.apply_eq_iff_eq_symm_apply]
      simp only [Finsupp.ext_iff]
      rfl
    · simp only [Finset.mem_antidiagonal, Equiv.prodCongr_apply, Prod.map_fst,
        Equiv.symm_apply_apply, Prod.map_snd, implies_true]
  map_add' x y := by ext; rw [map_add]; rfl

@[simps! apply symm_apply]
noncomputable def equivSum : MvPowerSeries (σ ⊕ τ) R ≃ MvPowerSeries σ (MvPowerSeries τ R) := by
  unfold MvPowerSeries
  apply (Equiv.arrowCongr' Finsupp.sumFinsuppEquivProdFinsupp (Equiv.refl R)).trans
  apply Equiv.curry

@[simps!]
noncomputable def auxequiv :
    ((σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ)) ≃ (((σ →₀ ℕ) × (σ →₀ ℕ)) × (τ →₀ ℕ) × (τ →₀ ℕ)) := by
  refine (Equiv.prodCongr Finsupp.sumFinsuppEquivProdFinsupp Finsupp.sumFinsuppEquivProdFinsupp).trans ?_
  refine (Equiv.prodAssoc _ _ _).trans ?_
  refine (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm).trans ?_
  refine (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))).trans ?_
  refine (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans ?_
  refine (Equiv.prodAssoc _ _ _).symm.trans ?_
  rfl

noncomputable def ringEquivSum' : MvPowerSeries (σ ⊕ τ) R ≃+* MvPowerSeries σ (MvPowerSeries τ R) where
  __ := (equivSum _ _ _)
  map_mul' x y := by
    classical
    ext f g
    rw [coeff_mul]
    simp [coeff_apply]
    simp only [← coeff_apply, coeff_mul, map_sum]
    simp only [coeff_apply, equivSum_apply, ← Finsupp.equivCongrLeft_apply,
      ← Finsupp.equivCongrLeft_symm]
    rw [← Finset.sum_product' (Finset.antidiagonal f) (Finset.antidiagonal g) (fun x_1 x_2 ↦ x (x_1.1.sumElim x_2.1) * y (x_1.2.sumElim x_2.2))]
    apply Finset.sum_equiv (auxequiv σ τ)
    · intro i
      constructor
      · simp
        intro hi
        constructor
        · ext a; simpa using congr($hi (Sum.inl a))
        · ext a; simpa [add_comm] using congr($hi (Sum.inr a))
      · simp
        intro h1 h2
        ext a
        cases a with
        | inl val => simpa using congr($h1 val)
        | inr val => simpa [add_comm] using congr($h2 val)
    · intro i hi
      congr
      ext a ; cases a <;> simp
      ext a ; cases a <;> simp
  map_add' := by intros; ext; rw [map_add]; rfl

def subsingleton_equiv [IsEmpty σ] : MvPowerSeries σ R ≃+* R where
  toFun x := constantCoeff _ _ x
  invFun x := fun n ↦ x
  left_inv := by intro; ext; simp [← coeff_zero_eq_constantCoeff_apply, coeff_apply]; congr; subsingleton
  right_inv := by intro; simp [← coeff_zero_eq_constantCoeff_apply, coeff_apply]
  map_mul' := by intros; simp [map_mul]
  map_add' := by intros; simp

instance [IsNoetherianRing R] (r : ℕ) : IsNoetherianRing (MvPowerSeries (Fin r) R) := by
  induction' r with r hr
  · apply isNoetherianRing_of_ringEquiv _ (subsingleton_equiv _ _).symm
  · apply isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin r) R)⟦X⟧ ?_
    apply (ringEquivSum' _ _ _).symm.trans
    apply ringEquivCongrLeft
    apply (Equiv.sumComm _ _).trans
    apply (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans
    exact finSumFinEquiv

instance [IsNoetherianRing R] [Finite σ] : IsNoetherianRing (MvPowerSeries σ R) := by
  apply isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin (Nat.card σ)) R)
  apply ringEquivCongrLeft
  apply Equiv.symm
  apply Finite.equivFin
