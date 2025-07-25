import Schlessinger.Theorem.Defs
import Schlessinger.Theorem.Lemmas
import Schlessinger.Lemmas.IsEssential
import Schlessinger.Lemmas.Remark215
import Schlessinger.RelativeCotangentSpace.MvPowerSeries
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.Topology.UniformSpace.DiscreteUniformity

-- set_option profiler true

noncomputable section

universe u

open CategoryTheory IsLocalRing Deformation Limits Function

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

local notation "tsze" => TrivSqZeroExt
local notation3 "k" => (ResidueField Λ)

variable (F : ArtinResAlg Λ ⥤ Type u)

namespace proof1

variable (r : ℕ)

local notation "S" => MvPowerSeries (Fin r) Λ

local notation "J2" => denom_ideal Λ S

instance : HasFiniteProducts (ArtinResAlg Λ) :=
  hasFiniteProducts_of_has_binary_and_terminal

-- def J2_iso : quot_C Λ J2 ≅ ∏ᶜ (fun (_ : Fin r) ↦ dualNumber_C) := sorry
def J2_iso [IsNoetherianRing Λ] : quot_C Λ J2 ≅ fintsze r := by
  apply ArtinResAlg.ofEquiv
  simp [finmodule]
  apply R2_algEquiv

section exists_xi2

variable [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F] [H2 F]

def exists_aux_iso : F.obj (fintsze r) ≅ Fin r → F.obj dualNumber_C := by
  calc
  -- _ ≅ F.obj (fintsze r) := by
  --   apply F.mapIso
  --   exact J2_iso r
  _ ≅ F.obj (tsze_functor.obj (∏ᶜ (fun (_ : Fin r) ↦ .of k k))) := by
    apply F.mapIso
    apply tsze_functor.mapIso
    symm
    apply vs.piIsoPi
  _ ≅ ∏ᶜ (fun (_ : Fin r) ↦ F.obj dualNumber_C) :=
    asIso (piComparison (tsze_functor ⋙ F) _)
  _ ≅ _ :=
    Types.productIso fun x ↦ F.obj dualNumber_C

-- instance (X : ArtinResAlg Λ) (M : FGModuleCat k) : AddCommGroup (X ⟶ tsze_C Λ M) :=
--   inferInstanceAs (AddCommGroup ((coyoneda.obj (Opposite.op X)).obj (tsze_C Λ M)))
-- instance (X : ArtinResAlg Λ) (M : FGModuleCat k) : Module k (X ⟶ tsze_C Λ M) :=
--   inferInstanceAs (Module k ((coyoneda.obj (Opposite.op X)).obj (tsze_C Λ M)))

def linearequiv_map : ((Fin r → k) →ₗ[k] k) →ₗ[k] (coyoneda.obj (Opposite.op (fintsze (Λ:=Λ) r))).obj dualNumber_C where
  toFun f := tsze_functor.map (FGModuleCat.ofHom f)
  map_add' f g := by
    simp only [coyoneda_obj_obj]
    refine ArtinResAlg.hom_ext (AlgHom.ext fun x ↦ ?_)
    apply TrivSqZeroExt.ext
    · simp only [tsze_fst_eq_residue]
      erw [← ArtinResAlg.comp_apply]
      erw [← ArtinResAlg.comp_apply]
      simp only [ArtinResAlg.to_residueField_apply]
    · simp only [tsze_functor_obj, tsze_functor_map, ModuleCat.hom_ofHom, tsze_C_map_apply,
      FGModuleCat.of_carrier]
      erw [vs.add_def]; simp [tsze_C, tsze_C_map] ; sorry
  map_smul' r f := by
    simp only [coyoneda_obj_obj, tsze_functor_map, tsze_C_map, FGModuleCat.of_carrier,
      ModuleCat.hom_ofHom, RingHom.id_apply]
    erw [vs.smul_def]
    ext
    · dsimp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      TrivSqZeroExt.inlAlgHom_apply, FGModuleCat.of_carrier, Functor.comp_map, tsze_functor_obj,
      tsze_C, tsze_functor_map, tsze_C_map, coyoneda_obj_map, ArtinResAlg.hom_comp]
      simp only [TrivSqZeroExt.map_inl, TrivSqZeroExt.fst_inl]
    · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.map_inl, TrivSqZeroExt.snd_inl,
      FGModuleCat.of_carrier, Functor.comp_map, tsze_functor_obj, tsze_C, tsze_functor_map,
      tsze_C_map, coyoneda_obj_map, ArtinResAlg.hom_comp]
    · simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      TrivSqZeroExt.inrHom_apply, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars',
      TrivSqZeroExt.map_inr, LinearMap.smul_apply, smul_eq_mul, DualNumber.inr_eq_smul_eps,
      TrivSqZeroExt.fst_smul, DualNumber.fst_eps, mul_zero, FGModuleCat.of_carrier,
      Functor.comp_map, tsze_functor_obj, tsze_C, tsze_functor_map, tsze_C_map, coyoneda_obj_map,
      ArtinResAlg.hom_comp, AlgHom.comp_toLinearMap, map_smul, TrivSqZeroExt.fst_map]
    · dsimp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      TrivSqZeroExt.inrHom_apply, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars',
      FGModuleCat.of_carrier, vs.smul_hom, Functor.comp_map, tsze_functor_obj, tsze_C,
      tsze_functor_map, ModuleCat.hom_ofHom, tsze_C_map, coyoneda_obj_map, ArtinResAlg.hom_comp,
      AlgHom.comp_toLinearMap]
      simp only [TrivSqZeroExt.map_inr, LinearMap.smul_apply, smul_eq_mul,
        DualNumber.inr_eq_smul_eps, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, mul_one, map_smul,
        TrivSqZeroExt.snd_map, DistribMulAction.toLinearMap_apply]
      apply mul_comm

-- open Commutative.RightModule in
-- open TrivSqZeroExt in
-- lemma tszehom_smul_k {M N : FGModuleCat Λ} (f : tsze k M →ₐ[Λ] tsze k N) (r : k) (x y : tsze k M) :
--     f.hom (r • x) = r • ((f.hom x) : tsze k N) := by sorry

-- open TrivSqZeroExt in
-- lemma tszehom_eq_of_snd {M N} (f : tsze_C Λ M ⟶ tsze_C Λ N) (x y : tsze_C Λ M) (hxy : x.2 = y.2) :
--     f.hom x = f.hom y := by
--   apply eq_of_sub_eq_zero
--   rw [← map_sub]

open TrivSqZeroExt in
@[simps]
def tszehomlinmap {M N} (f : tsze_C Λ M ⟶ tsze_C Λ N) : M →ₗ[k] N where
  toFun x := sndHom _ _ (f.hom (inrHom _ _ x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    refine Submodule.Quotient.induction_on _ r fun r ↦ ?_
    rw [Ideal.Quotient.mk_eq_mk, ← residue_def, ← ResidueField.algebraMap_eq]
    simp [-ResidueField.algebraMap_eq]

open TrivSqZeroExt in
def linearequiv :
    ((Fin r → k) →ₗ[k] k) ≃ₗ[k] (coyoneda.obj (Opposite.op (fintsze (Λ:=Λ) r))).obj dualNumber_C where
  __ := linearequiv_map r
  invFun f := tszehomlinmap f
  left_inv := by
    intro x
    ext
    simp [linearequiv_map, tsze_C_map, tsze_C, tszehomlinmap]
    rfl
  right_inv := by
    simp only [coyoneda_obj_obj, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    intro f
    simp [tsze_C, fintsze, linearequiv_map, tsze_C_map]
    ext x
    · simp
      apply lem1
    · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      inlAlgHom_apply, map_inl, snd_inl]
      apply lem2 _ _ _ f x
    · simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      inrHom_apply, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', map_inr,
      DualNumber.inr_eq_smul_eps, fst_smul, DualNumber.fst_eps, smul_eq_mul, mul_zero]
      apply lem3
    · simp
      rfl

def finmodulebasis : Basis (Fin r) k ((Fin r → k) →ₗ[k] k) :=
  Basis.dualBasis (Pi.basisFun k (Fin r))

def basis_aux :
    Basis (Fin r) k ((coyoneda.obj (Opposite.op (fintsze (Λ:=Λ) r))).obj dualNumber_C) :=
  (finmodulebasis r).map (linearequiv r)

lemma basis_aux_apply (x : Fin r) :
    (basis_aux (Λ:=Λ) r) x = tsze_functor.map (FGModuleCat.ofHom (LinearMap.proj x)) := by
  simp [basis_aux, finmodulebasis]
  rfl

-- some missing API for piComparison that exists for prodComparison
-- @[simp]
lemma inv_piComparison_map_fst {β C D : Type*} [Category C] [Category D] (G : C ⥤ D) (f : β → C)
    [HasProduct f] [HasProduct fun b ↦ G.obj (f b)] (b : β) [IsIso (piComparison G f)] :
    inv (piComparison G f) ≫ G.map (Pi.π f b) = (Pi.π (fun b ↦ G.obj (f b)) b) := by
  rw [IsIso.inv_comp_eq]
  exact (piComparison_comp_π G f b).symm


-- @[simp]
lemma basis_aux_prop  (f : Fin r → F.obj dualNumber_C) (x : Fin r) :
    F.map ((basis_aux r) x) ((exists_aux_iso F r).inv f) = f x := by
  rw [basis_aux_apply]
  simp only [exists_aux_iso, tsze_functor_obj, Functor.mapIso_symm, Iso.trans_def, Iso.trans_assoc,
    Iso.trans_inv, asIso_inv, Iso.symm_inv, Functor.mapIso_hom, types_comp_apply]
  simp only [← FunctorToTypes.map_comp_apply, vs.piIsoPi_hom_ker_subtype, ← Functor.comp_map]
  rw [← types_comp_apply _ ((tsze_functor ⋙ F).map _), inv_piComparison_map_fst]
  simp

def equiv_aux (b : Basis (Fin r) k (F.obj dualNumber_C)) :=
  (basis_aux r).equiv b (Equiv.refl _)

lemma equiv_aux_eq (b : Basis (Fin r) k (F.obj dualNumber_C)) :
    (equiv_aux F r b).toLinearMap = ((coyonedaEquiv.symm ((exists_aux_iso F r).inv ⇑b)).app dualNumber_C) := by
  have := nattrans_isLinear (coyonedaEquiv.symm ((exists_aux_iso F r).inv ⇑b)) (.of k k)
  have : (coyonedaEquiv.symm ((exists_aux_iso F r).inv ⇑b)).app dualNumber_C = this.mk' := rfl
  rw [this]
  apply congrArg _
  refine (basis_aux r).ext fun x ↦ ?_
  rw [← this]
  simp [equiv_aux]
  symm
  apply basis_aux_prop

lemma exists_xi2' (b : Basis (Fin r) k (F.obj dualNumber_C)) :
    ∃ x : F.obj (fintsze r), IsIso ((coyonedaEquiv.symm x).app dualNumber_C) := by
  use (exists_aux_iso F r).inv b
  rw [isIso_iff_bijective]
  rw [← equiv_aux_eq]
  apply LinearEquiv.bijective

variable [IsNoetherianRing Λ]

lemma exists_xi2 (b : Basis (Fin r) k (F.obj dualNumber_C)) :
    ∃ x : F.obj (quot_C Λ J2), IsIso ((coyonedaEquiv.symm x).app dualNumber_C) := by
  obtain ⟨x, hx⟩ := exists_xi2' F r b
  use (F.map (J2_iso r).inv) x
  apply IsIso.of_isIso_fac_left (f:=((coyoneda.mapIso (J2_iso r).op).app dualNumber_C).hom) (hh:=hx)
  ext
  simp

end exists_xi2

variable [IsNoetherianRing Λ] {r} (hr : ∃ x : F.obj (quot_C Λ (denom_ideal Λ (MvPowerSeries (Fin r) Λ))),
  IsIso ((coyonedaEquiv.symm x).app dualNumber_C))

section prelimdefs

-- local notation3 "indStepSet1" => (fun (Jq : QuotCIdeal S) ↦ Set.Icc ((maximalIdeal S) * Jq.ideal) Jq.ideal)
abbrev indStepSet1 (Jq : QuotCIdeal S):= Set.Icc ((maximalIdeal S) * Jq.ideal) Jq.ideal

instance (Jq : QuotCIdeal S) (J : indStepSet1 Jq) : QuotInC J.val where
  lt_top := lt_of_le_of_lt J.prop.2 QuotInC.lt_top
  maxideal_le' := by
    obtain ⟨n, hn⟩ := QuotInC.maxideal_le Jq.ideal
    use n + 1
    apply le_trans _ J.prop.1
    apply le_trans _ (Ideal.mul_mono_right hn)
    rw [pow_add, pow_one, mul_comm]

def indStepSet2 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) : Set (indStepSet1 Jq) :=
  {J | ∃ y : F.obj (quot_C Λ J.val), F.map (transitionmap_C Λ J.prop.2) y = x}

def embed (Jq : QuotCIdeal S) :
    (indStepSet1 Jq) ↪o { p // maximalIdeal S * Jq.ideal ≤ p } where
  toFun J := ⟨J.val, J.prop.1⟩
  inj' := by
    intro a₁ a₂ a
    simp_all only [Subtype.mk.injEq]
    obtain ⟨val, property⟩ := a₁
    subst a
    simp_all only
  map_rel_iff' := by rfl

instance (Jq : QuotCIdeal S) : QuotInC (maximalIdeal S * Jq.ideal) where
  lt_top := lt_of_le_of_lt Ideal.mul_le_left QuotInC.lt_top
  maxideal_le' := by
    obtain ⟨n, hn⟩ := QuotInC.maxideal_le Jq.ideal
    use n + 1
    apply le_trans _ (Ideal.mul_mono_right hn)
    rw [pow_add, pow_one, mul_comm]

instance (Jq : QuotCIdeal S) : WellFoundedLT (indStepSet1 Jq) :=
  (embed Jq).wellFoundedLT

lemma nonempty (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    Set.Nonempty (indStepSet2 F Jq x) := by
  refine ⟨⟨Jq.ideal, ?_⟩, ?_⟩
  · constructor
    · exact Ideal.mul_le_left
    · rfl
  · refine ⟨x, ?_⟩
    simp only [transitionmap_C_self, CategoryTheory.Functor.map_id, types_id_apply]

variable (Λ) in
def quot_inf_equiv {R : Type u} [CommRing R] [Algebra Λ R] (J K : Ideal R) :
    (R ⧸ (J ⊓ K)) ≃ₐ[Λ]
    pullbackSubalgebra
      (Ideal.Quotient.factorₐ Λ (@le_sup_left _ _ J K))
      (Ideal.Quotient.factorₐ Λ le_sup_right) where
  toFun x := ⟨(Ideal.Quotient.factor inf_le_left x, Ideal.Quotient.factor inf_le_right x),
    by simp [Ideal.Quotient.factorₐ]⟩
  invFun := sorry
  left_inv := sorry
  right_inv := sorry
  map_mul' _ _ := by simp
  map_add' _ _ := by simp
  commutes' _ := rfl

omit [IsNoetherianRing Λ] [IsLocalRing Λ] in
variable (Λ) in
lemma quot_inf_equiv_hom_snd {R : Type u} [CommRing R] [Algebra Λ R] {J K : Ideal R} (x) :
    (quot_inf_equiv Λ J K x).val.2 = (Ideal.Quotient.factor inf_le_right x) := rfl

def quot_iso {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] (J K : Ideal R) [QuotInC J] [QuotInC K] :
    quot_C Λ (J ⊓ K) ≅
    pullbackinC (transitionmap_C Λ (@le_sup_left _ _ J K)) (transitionmap_C Λ le_sup_right) := by
  apply ArtinResAlg.ofEquiv
  apply quot_inf_equiv

omit [IsNoetherianRing Λ] in
lemma quot_iso_snd {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] {J K : Ideal R} [QuotInC J] [QuotInC K] :
    (quot_iso J K).hom ≫ sndinC _ _ = transitionmap_C Λ inf_le_right := by
  ext x
  simpa [quot_iso] using quot_inf_equiv_hom_snd Λ x

-- `H1` is used here
def useful_map {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] (J K : Ideal R) [QuotInC J] [QuotInC K] :
    F.obj (quot_C Λ (J ⊓ K)) ⟶
    Types.PullbackObj
      (F.map (transitionmap_C Λ (@le_sup_left _ _ J K)))
      (F.map (transitionmap_C Λ le_sup_right)) :=
  (F.mapIso (quot_iso _ _)).hom ≫ pullbackComparison_spec F _ _

omit [IsNoetherianRing Λ] in
lemma useful_map_hom_snd {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] (J K : Ideal R) [QuotInC J] [QuotInC K] [QuotInC (J ⊔ K)] :
    F.map (transitionmap_C Λ inf_le_right) =
    useful_map F J K ≫ (Types.pullbackCone (F.map (transitionmap_C Λ (@le_sup_left _ _ J K)))
      (F.map (transitionmap_C Λ le_sup_right))).snd := by
  ext
  simp [useful_map]
  rw [pullbackComparison_spec_snd, ← FunctorToTypes.map_comp_apply, quot_iso_snd]

variable [H1 F]

omit [IsNoetherianRing Λ] in
lemma useful_map_surjective  {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] {J K : Ideal R} [QuotInC J] [QuotInC K] :
    Surjective (useful_map F J K) := by
  simp [useful_map]
  apply Surjective.comp
  · apply pullbackComparison_spec_surj_of_surj
    apply Ideal.Quotient.factor_surjective le_sup_right
  · apply surjective_of_epi

abbrev nJq (Jq : QuotCIdeal S) : Submodule S Jq.ideal := (maximalIdeal S) • ⊤

def Jqtorsion {Jq : QuotCIdeal S} :
    Module.IsTorsionBySet S (Jq.ideal ⧸ nJq Jq) (maximalIdeal S) := by
  intro x r
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.smul_mem_smul
  · exact Submodule.coe_mem r
  · trivial

instance {Jq : QuotCIdeal S} : Module (ResidueField S) (Jq.ideal ⧸ nJq Jq) := Jqtorsion.module
instance {Jq : QuotCIdeal S} : IsScalarTower S (ResidueField S) (Jq.ideal ⧸ nJq Jq) := Jqtorsion.isScalarTower

section surjective

variable {R S' : Type*} [CommSemiring R] [Semiring S'] [Algebra R S']
variable {M N} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S' M] [IsScalarTower R S' M]
variable [Module R N] [Module S' N] [IsScalarTower R S' N]

/-- If `R →+* S'` is surjective, then `S'`-linear maps between modules are exactly `R`-linear maps. -/
def Submodule.extendScalarsOfSurjectiveEquiv (h : Surjective (algebraMap R S')) :
    (Submodule R M) ≃o (Submodule S' M) where
  toFun p :=
    { __ := p,
      smul_mem' := fun r x ↦ by obtain ⟨r, rfl⟩ := h r; simpa using Submodule.smul_mem' _ _ }
  invFun p := p.restrictScalars R
  map_rel_iff' := by rfl

/-- If `R →+* S'` is surjective, then `R`-linear maps are also `S'`-linear. -/
abbrev Submodule.extendScalarsOfSurjective (h : Surjective (algebraMap R S'))
    (l : Submodule R M) : Submodule S' M :=
  extendScalarsOfSurjectiveEquiv h l

-- /-- If `R →+* S'` is surjective, then `R`-linear isomorphisms are also `S'`-linear. -/
-- def LinearEquiv.extendScalarsOfSurjective (h : Surjective (algebraMap R S'))
--     (f : M ≃ₗ[R] N) : M ≃ₗ[S'] N where
--   __ := f
--   map_smul' r x := by obtain ⟨r, rfl⟩ := h r; simp

-- variable (h : Surjective (algebraMap R S'))

-- @[simp]
-- lemma Submodule.extendScalarsOfSurjective_apply (l : Submodule R M) (x) :
--     l.extendScalarsOfSurjective h x = l x := rfl

-- @[simp]
-- lemma LinearEquiv.extendScalarsOfSurjective_apply (f : Submodule R M) (x) :
--     f.extendScalarsOfSurjective h x = f x := rfl

-- @[simp]
-- lemma LinearEquiv.extendScalarsOfSurjective_symm (f : Submodule R M) :
--     (f.extendScalarsOfSurjective h).symm = f.symm.extendScalarsOfSurjective h := rfl

end surjective

def exists_sum_Jq_aux_iso {Jq : QuotCIdeal S} :
    indStepSet1 Jq ≃o Submodule (ResidueField S) (Jq.ideal ⧸ nJq Jq) := by
  apply OrderIso.trans _ (Submodule.extendScalarsOfSurjectiveEquiv (R:=S) residue_surjective)
  apply OrderIso.trans _ (Submodule.comapMkQRelIso _).symm
  exact {
    toFun p := ⟨(Submodule.MapSubtype.orderIso _).symm ⟨p.val, p.2.2⟩, by
      simp only [Set.mem_Ici]
      apply_fun (Submodule.MapSubtype.orderIso _)
      simp only [Submodule.MapSubtype.orderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
        Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul,
        OrderIso.apply_symm_apply, Subtype.mk_le_mk]
      exact p.2.1⟩
    invFun p := ⟨(Submodule.MapSubtype.orderIso _) p.val, by
      have := p.2
      simp only [Set.mem_Ici] at this
      constructor
      · simp only [Submodule.MapSubtype.orderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        convert Submodule.map_mono this
        simp only [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul]
      · apply Submodule.map_subtype_le⟩
    left_inv := by intro; simp
    right_inv := by intro; simp
    map_rel_iff' := by simp
  }

variable {F} in
def le_stable {Jq : QuotCIdeal S} {x : F.obj (quot_C Λ Jq.ideal)}
    (J : indStepSet2 F Jq x) (K : indStepSet1 Jq) (h : J ≤ K) :
    indStepSet2 F Jq x where
  val := K
  property := by
    obtain ⟨x, hx⟩ := J.2
    use F.map (transitionmap_C Λ h) x
    rwa [← FunctorToTypes.map_comp_apply, transitionmap_C_comp]

instance (Jq : QuotCIdeal S) : Fact ((maximalIdeal S) * Jq.ideal ≤ Jq.ideal) where
  out := Ideal.mul_le_left

-- this is so slow
omit [H1 F] in
lemma exists_sum_Jq {Jq : QuotCIdeal S} {x : F.obj (quot_C Λ Jq.ideal)}
    (J K : indStepSet2 F Jq x) : ∃ (J' : indStepSet2 F Jq x),
    J'.val.val ⊓ K = J.val.val ⊓ K ∧ J'.val.val ⊔ K = Jq.ideal := by
  obtain ⟨L, h1, h2⟩ := Submodule.exists_isCompl <|
    (exists_sum_Jq_aux_iso J.val) ⊔ (exists_sum_Jq_aux_iso K.val)
  rw [disjoint_iff] at h1
  rw [codisjoint_iff] at h2
  apply_fun exists_sum_Jq_aux_iso.symm at h1
  apply_fun OrderEmbedding.subtype _ at h1
  simp only [map_inf, map_sup, OrderIso.symm_apply_apply, OrderEmbedding.subtype_apply,
    Set.Icc.coe_inf, Set.Icc.coe_sup, map_bot, Set.Icc.coe_bot] at h1
  apply_fun exists_sum_Jq_aux_iso.symm at h2
  apply_fun OrderEmbedding.subtype _ at h2
  simp only [map_sup, OrderIso.symm_apply_apply, OrderEmbedding.subtype_apply,
    Set.Icc.coe_sup] at h2
  let J' := exists_sum_Jq_aux_iso.symm (exists_sum_Jq_aux_iso J ⊔ L)
  use le_stable J J' ?_
  · simp only [le_stable, map_sup, OrderIso.symm_apply_apply, Set.Icc.coe_sup, J']
    constructor
    · rw [@inf_eq_inf_iff_right]
      constructor
      · apply le_trans inf_le_left
        simp only [le_sup_left]
      · intro x hx
        rw [Ideal.mem_inf] at hx
        obtain ⟨y, z, rfl⟩ := Submodule.mem_sup'.mp hx.1
        apply Ideal.add_mem _ y.2
        apply J.val.2.1
        simp_rw [← h1] -- motive issue
        rw [Ideal.mem_inf]
        refine ⟨?_, z.2⟩
        rw [← add_sub_cancel_left y.val z.val]
        apply Ideal.sub_mem
        · apply (le_sup_right (α:=Ideal S) hx.2)
        · apply (le_sup_left (α:=Ideal S) y.2)
    · rw [sup_assoc, sup_comm _ K.val.val, ← sup_assoc, h2]
      simp only [map_top, Set.Icc.coe_top]
  · rw [← OrderIso.le_iff_le exists_sum_Jq_aux_iso]
    simp only [OrderIso.apply_symm_apply, le_sup_left, J']

variable {F} in
def intersection_stable {Jq : QuotCIdeal S} {x : F.obj (quot_C Λ Jq.ideal)}
    (J K : indStepSet2 F Jq x) : indStepSet2 F Jq x where
  val := ⟨J ⊓ K, ⟨le_inf J.val.prop.1 K.val.prop.1, inf_le_of_left_le J.val.prop.2⟩⟩
  property := by
    obtain ⟨J', hInf, hSup⟩ := exists_sum_Jq F J K
    simp only [indStepSet2, Set.mem_setOf_eq]
    obtain ⟨xJ, hJ⟩ := J'.prop
    obtain ⟨xK, hK⟩ := K.prop
    have thing := useful_map_surjective F ⟨(xJ, xK), by
      apply_fun (F.map (quot_C_iso_of_eq Λ hSup).hom)
      · simp_all [← FunctorToTypes.map_comp_apply]
      · apply injective_of_mono⟩
    refine ⟨F.map (quot_C_iso_of_eq Λ hInf).hom ?_, ?_⟩
    · use thing.choose
    · have := thing.choose_spec
      simp only [← FunctorToTypes.map_comp_apply, transition_comp_quot_C_iso_of_eq]
      rw [← transitionmap_C_comp _ inf_le_right (hSup ▸ le_sup_right)]
      rw [FunctorToTypes.map_comp_apply, useful_map_hom_snd]
      simpa [this]

lemma indStepExists (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    ∃ J ∈ indStepSet2 F Jq x, ∀ I : indStepSet2 F Jq x,
      J.val ≤ I.val := by
  obtain ⟨J, mem, min⟩ := wellFounded_lt.has_min _ (nonempty F Jq x)
  refine ⟨J, ⟨mem, fun I ↦ ?_⟩⟩
  apply le_of_inf_eq
  apply eq_of_le_of_not_lt inf_le_left
  let x := intersection_stable ⟨J, mem⟩ I
  apply min x.1 x.2

def inddef (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    Σ J : QuotCIdeal S, F.obj (quot_C Λ J.ideal) :=
  let P := indStepExists F Jq x
  let J := P.choose
  let y := P.choose_spec.1.choose
  ⟨⟨J⟩, y⟩

lemma inddef_2 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    (inddef F Jq x).1.ideal ≤ Jq.ideal := (indStepExists F Jq x).choose.2.2

lemma inddef_1 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    (maximalIdeal S) * Jq.ideal ≤ (inddef F Jq x).1.ideal := (indStepExists F Jq x).choose.2.1

lemma inddef_3 (Jq : QuotCIdeal S) (x : F.obj (quot_C Λ Jq.ideal)) :
    F.map (transitionmap_C Λ (inddef_2 _ _ _)) (inddef F Jq x).2 = x :=
  (indStepExists F Jq x).choose_spec.1.choose_spec

end prelimdefs

variable [H1 F]

section defs

include hr in
def pairs : ℕ → Σ J : QuotCIdeal S, F.obj (quot_C Λ J.ideal)
| 0 => ⟨⟨J2⟩, hr.choose⟩
| n + 1 => inddef F (pairs n).1 (pairs n).2

@[simp]
lemma pairs_0_ideal : (pairs F hr 0).fst.ideal = J2 := rfl

abbrev ideals (n) := (pairs F hr n).1.ideal

abbrev quotients (n) := quot_C Λ (pairs F hr n).1.ideal

variable {F} in
lemma pairs_antitone : Antitone (ideals F hr) := by
  intro m n hmn
  rw [@le_iff_exists_add] at hmn
  obtain ⟨c, rfl⟩ := hmn
  induction' c with c hc
  · simp_all only [add_zero, le_refl]
  · apply le_trans _ hc
    apply inddef_2

abbrev transmap {n m} (h : n ≤ m) : quotients F hr m ⟶ quotients F hr n :=
  transitionmap_C Λ (pairs_antitone hr h)

@[simp]
lemma pairs_compatible (m n : ℕ) (hnm : n ≤ m) :
    F.map (transmap F hr hnm) (pairs F hr m).snd = (pairs F hr n).snd := by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hnm
  induction' c with c hc
  · simp only [Nat.add_zero, transitionmap_C_self, FunctorToTypes.map_id_apply]
  · have h1 : n ≤ n + c := by omega
    have h2 : n + c ≤ n + c + 1 := by omega
    rw [← hc h1]
    simp only [pairs, Nat.add_eq, transmap]
    rw [← transitionmap_C_comp _ (pairs_antitone hr h2) (pairs_antitone hr h1),
      FunctorToTypes.map_comp_apply, inddef_3]

@[simp]
lemma pairs_compatible' (m n : ℕ) (hnm : ideals F hr m ≤ ideals F hr n) :
    F.map (transitionmap_C Λ hnm) (pairs F hr m).snd = (pairs F hr n).snd := by
  by_cases h : n ≤ m
  · exact pairs_compatible F hr m n h
  · simp only [not_le] at h
    have := transitionmap_C_isiso_of_le_le Λ (pairs_antitone hr h.le) hnm
    apply injective_of_mono (F.map (transitionmap_C Λ (pairs_antitone hr h.le)))
    rw [← FunctorToTypes.map_comp_apply]
    simp only [transitionmap_C_comp, transitionmap_C_self, FunctorToTypes.map_id_apply]
    exact (pairs_compatible F hr _ _ h.le).symm

lemma maxideal_le (n : ℕ) : (maximalIdeal S) ^ (n + 2) ≤ (pairs F hr n).1.ideal := by
  induction' n with n hn
  · simp
  · rw [add_assoc, add_comm, add_assoc, pow_add, pow_one, add_comm]
    apply le_trans (Ideal.mul_mono_right hn)
    apply inddef_1

instance tangentiso : IsIso ((coyonedaEquiv.symm (pairs F hr 0).2).app dualNumber_C) :=
  hr.choose_spec

def ideal := iInf (ideals F hr)

instance : Nontrivial (S ⧸ (ideal F hr)) := by
  apply Submodule.Quotient.nontrivial_of_lt_top
  apply lt_of_le_of_lt (iInf_le _ 0)
  rw [lt_top_iff_ne_top]
  apply IsResidueAlgebra.Ideal.neq_top_of_nontrivial_quotient


-- this is a topological result
-- for now the topological aspect is completely missing
instance : IsComplete (S ⧸ (ideal F hr)) := sorry

abbrev R : ProArtinResAlg Λ := .of Λ (S ⧸ (ideal F hr))

variable [IsComplete Λ]
def quot_mk_S_R : .of Λ S ⟶ R F hr := ProArtinResAlg.ofHom (Ideal.Quotient.mkₐ Λ _)

def procouple : Procouple F where
  fst := R F hr
  snd := by
    apply (completion_quot_iso F (.of Λ S) (ideal F hr)).inv
    refine (completion_iso_of_le_ge F (pairs_antitone hr)
      (antitone_sup_maxideal (ProArtinResAlg.of Λ S) (ideal F hr)) ?_ ?_).hom ?_
    · intro n
      rw [sup_comm]
      apply sametopo _ (pairs_antitone hr) _ n.succ
      exact fun n ↦ maxideal_le F hr n
    · intro n
      use n + 1
      simp only [Nat.succ_eq_add_one, sup_le_iff]
      refine ⟨iInf_le _ _, ?_⟩
      exact maxideal_le F hr n
    · refine (Types.limitEquivSections _).symm ⟨fun j ↦ (pairs F hr j.unop).2, ?_⟩
      rintro ⟨m⟩ ⟨n⟩ hnm
      apply pairs_compatible
      exact le_of_op_hom hnm

@[simp]
lemma procouple_fst : (procouple F hr).fst = R F hr := rfl


instance {R : Type*} [CommRing R] [IsLocalRing R] {I J : Ideal R} [Nontrivial (R ⧸ I)]
    [Nontrivial (R ⧸ J)] (h : I ≤ J) : IsLocalHom (Ideal.Quotient.factor h) where
  map_nonunit a := by
    refine Submodule.Quotient.induction_on _ a fun a ↦ ?_
    simp_all

instance {R : Type*} [CommRing R] [Algebra Λ R] [IsLocalRing R] {I J : Ideal R} [Nontrivial (R ⧸ I)]
    [Nontrivial (R ⧸ J)] (h : I ≤ J) : IsLocalHom (Ideal.Quotient.factorₐ Λ h) := by
  apply AlgHom.isLocalHom_of_isLocalHom_toRingHom (h:=?_)
  simp
  infer_instance

variable {F}

def map_R_ideals (n : ℕ) : R F hr ⟶ inclusionFunctor.obj (quotients F hr n) :=
  ProArtinResAlg.ofHom (Ideal.Quotient.factorₐ Λ (iInf_le _ _))

def map_R_ideals' (n : ℕ) : R F hr ⟶ inclusionFunctor.obj (quotients F hr n) :=
  have this := maxideal_le F hr n;
  proartin_quot_mk (maximalIdeal ↑(R F hr) ^ (n + 2)) ≫
    inclusionFunctor.map
      ((quot_quot_iso (ProArtinResAlg.of Λ S) (ideal F hr) (n + 1)).hom ≫
        transitionmap_C Λ
          (sup_le_iff.mpr ⟨iInf_le (ideals F hr) n, this⟩))

lemma map_R_ideals'_eq (n : ℕ) : map_R_ideals hr n = map_R_ideals' hr n := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  rfl

omit [IsComplete Λ] in
@[simp]
lemma map_R_ideals_mk (n : ℕ) (x : S) :
    (map_R_ideals hr n).hom ((Ideal.Quotient.mk (ideal F hr)) x) = Ideal.Quotient.mk _ x := by
  simp [map_R_ideals]

omit [IsComplete Λ] in
@[simp]
lemma procouple_snd [IsComplete Λ] (n : ℕ) :
    (nattrans_of F (procouple F hr).snd).app (quotients F hr n) (map_R_ideals hr n) = (pairs F hr n).snd := by
  rw [map_R_ideals'_eq, map_R_ideals']
  erw [nattrans_of_fac]
  simp [procouple]
  rw [completion_quot_iso_inv_π_apply (A:=.of Λ S)]
  simp
  rw [← FunctorToTypes.map_comp_apply, transitionmap_C_comp, pairs_compatible']

-- omit [IsComplete Λ] in
-- @[simp]
-- lemma procouple_snd' [IsComplete Λ] (n m : ℕ) (hmn : maximalIdeal (R F r) ^ m ≤ ) :
--     (F.map (transitionmap_C Λ _)
--       (limit.π (inversediagram (procouple F hr).fst ⋙ F) (Opposite.op m) (procouple F hr).snd)) =
--     (pairs F hr n).snd := by
--   simp [procouple]

end defs

local notation3 "ξ" => (procouple F hr).snd

variable [IsComplete Λ]

section prop2

variable (X : ProArtinResAlg Λ)
omit [IsNoetherianRing Λ] [Deformation.IsComplete Λ] in
lemma homkeps_max_sq_zero (f : X ⟶ inclusionFunctor.obj dualNumber_C) (x : ((maximalIdeal X) ^ 2 : Ideal X)) :
    f.hom x = 0 := by
  obtain ⟨x, hx⟩ := x
  suffices f.hom x ∈ maximalIdeal _ ^ 2 by
    erw [tsze_maxideal_sq] at this
    exact this
  rw [← Ideal.mem_comap]
  apply comap_maximalIdeal_pow
  apply hx

omit [IsNoetherianRing Λ] [Deformation.IsComplete Λ] in
lemma homkeps_map_zero (f : X ⟶ inclusionFunctor.obj dualNumber_C) (x : Ideal.map (algebraMap Λ X) (maximalIdeal Λ)) :
    f.hom x = 0 := by
  obtain ⟨x, hx⟩ := x
  replace hx : x ∈ ((maximalIdeal Λ) • ⊤ : Submodule Λ X) := by aesop
  simp
  refine Submodule.smul_induction_on hx ?_ ?_
  · rintro r hr x -
    rw [map_smul]
    simp only [tsze_C, FGModuleCat.of_carrier]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_eq _ (ResidueField Λ)]
    simp_all [(residue_eq_zero_iff _).mpr]
  · simp_all

omit [IsNoetherianRing Λ] [Deformation.IsComplete Λ] in
lemma homkeps_denom_le_ker (f : X ⟶ inclusionFunctor.obj dualNumber_C) : denom_ideal Λ X ≤ RingHom.ker f.hom := by
  intro x hx
  rw [denom_ideal, Submodule.mem_sup'] at hx
  obtain ⟨y, z, rfl⟩ := hx
  apply Ideal.add_mem
  · apply homkeps_max_sq_zero
  · apply homkeps_map_zero


noncomputable
def somemapforprop2 : (hR (R F hr)).obj dualNumber_C →
    (coyoneda.obj (Opposite.op (quotients F hr 0))).obj dualNumber_C :=
  fun u ↦ ArtinResAlg.ofHom
    (Ideal.Quotient.liftₐ _ (quot_mk_S_R F hr ≫ u).hom (homkeps_denom_le_ker (.of Λ S) _))

lemma somemapforprop2_comp (f : (hR (R F hr)).obj dualNumber_C) :
    f = map_R_ideals hr 0 ≫ inclusionFunctor.map (somemapforprop2 F hr f) := by
  simp [hR]
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  rfl

noncomputable
def somemapforprop2' : (coyoneda.obj (Opposite.op (quotients F hr 0))).obj
    dualNumber_C → (hR (R F hr)).obj dualNumber_C := fun u ↦ map_R_ideals hr 0 ≫ inclusionFunctor.map u

noncomputable
def somemapforprop2_iso : (hR (R F hr)).obj dualNumber_C ≅
    (coyoneda.obj (Opposite.op (quotients F hr 0))).obj dualNumber_C where
  hom := somemapforprop2 F hr
  inv := somemapforprop2' F hr
  hom_inv_id := by
    simp only [coyoneda_obj_obj]
    ext u
    apply (somemapforprop2_comp F hr u).symm
  inv_hom_id := by
    simp only [coyoneda_obj_obj]
    ext u x
    refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
    rfl

omit [IsLocalRing Λ] in
omit [IsNoetherianRing Λ] [Deformation.IsComplete Λ] in
lemma proartin_quot_mk_transitionmap_C {C : ProArtinResAlg Λ} (I J : Ideal C) [QuotInC I]
    [QuotInC J] (hIJ : I ≤ J) :
    proartin_quot_mk I ≫ inclusionFunctor.map (transitionmap_C Λ hIJ) = proartin_quot_mk J := rfl

lemma somemapforprop2_iso_comm :
    (somemapforprop2_iso F hr).hom ≫
    (coyonedaEquiv.symm (pairs F hr 0).2).app dualNumber_C =
    (nattrans_of F ξ).app dualNumber_C := by
  rw [← Iso.eq_inv_comp]
  ext u
  simp only [pairs_0_ideal, coyonedaEquiv_symm_app_apply, coyoneda_obj_obj, somemapforprop2_iso,
    procouple_fst, types_comp_apply, somemapforprop2']
  rw [nattrans_of_comp_artinhom, procouple_snd]


instance prop2 : IsIso ((nattrans_of F (procouple F hr).snd).app dualNumber_C) := by
  rw [← somemapforprop2_iso_comm]
  apply IsIso.comp_isIso

end prop2

section smooth

variable {F} {A' A : ArtinResAlg Λ} (p : A' ⟶ A) (surj : Surjective p.hom)
  (u : R F hr ⟶ inclusionFunctor.obj A) {η : F.obj A'}
  (comm : (nattrans_of F (procouple F hr).snd).app A u = F.map p η)

-- TODO: generalize
lemma suff1_aux (u' : R F hr ⟶ inclusionFunctor.obj A') (h : u' ≫ inclusionFunctor.map p = u) :
    F.map p (NatTrans.app (nattrans_of F ξ) _ u') = NatTrans.app (nattrans_of F ξ) _ u := by
  subst h
  simp

-- this is the part that uses the two actions of `F(k[ker p])`
include comm in
lemma suff1 [IsSmallExtension p] [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F] [H2 F] (h : ∃ (u' : R F hr ⟶ inclusionFunctor.obj A'), u' ≫ inclusionFunctor.map p = u) :
    ∃ z, (hR (procouple F hr).fst).map p z = u ∧ (nattrans_of F ξ).app A' z = η := by
  obtain ⟨u', hu'⟩ := h
  have := suff1_aux _ _ _ u' hu'
  obtain ⟨z, h1, h2⟩ := rk215.exist_of_surj p (nattrans_of F ξ) (surjective_of_epi _) u' η (by simp_all)
  use z
  simp_all [hR]

def u_S : S →ₐ[Λ] A := u.hom.comp (Ideal.Quotient.mkₐ Λ _)

-- instance (priority:=9999999999) {X Y : ProArtinResAlg Λ} (f : X.Hom Y) : IsLocalHom f.hom := f.isLocal
-- set_option trace.Meta.synthInstance.tryResolve true in
-- why?
instance : IsLocalHom u.hom := u.isLocal

lemma exist_factor : ∃ q, ideals F hr q ≤ RingHom.ker (u_S hr u) := by
  obtain ⟨n, hn⟩ := maxideal_pow_le_ker_of_artinian u.hom
  obtain ⟨q, hq⟩ := sametopo (ideals F hr) (pairs_antitone hr) (maxideal_le F hr) n
  use q
  apply le_trans hq
  simp [u_S, ← AlgHom.comap_ker]
  constructor
  · rw [← maximalIdeal_comap_mkₐ Λ (ideal F hr)]
    apply le_trans (Ideal.le_comap_pow _ _)
    rwa [Ideal.comap_le_comap_iff_of_surjective]
    apply Ideal.Quotient.mkₐ_surjective
  · apply le_trans _ (Ideal.ker_le_comap _)
    convert le_refl _
    apply Ideal.mk_ker

local notation "q" => Exists.choose (exist_factor hr u)

def u_fac : quotients F hr q ⟶ A := by
  apply ArtinResAlg.ofHom
  apply Ideal.Quotient.liftₐ _ (u_S hr u)
  have := (exist_factor hr u).choose_spec
  intro x hx
  apply this at hx
  simp_all only [RingHom.mem_ker]

lemma u_fac_eq : map_R_ideals hr q ≫ inclusionFunctor.map (u_fac hr u) = u := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  simp [map_R_ideals, u_fac, u_S]

include comm in
lemma comm' : F.map (u_fac hr u) (pairs F hr q).2 = F.map p η := by
  rw [← comm]
  conv_rhs => rw [← u_fac_eq _ u]
  rw [nattrans_of_comp_artinhom, procouple_snd]

lemma suff2 (h : ∃ v, v ≫ p = transmap F hr (Nat.le_succ q) ≫ u_fac hr u) :
    ∃ u', u' ≫ inclusionFunctor.map p = u := by
  obtain ⟨v, hv⟩ := h
  use map_R_ideals _ _ ≫ inclusionFunctor.map v
  rw [Category.assoc, ← Functor.map_comp, hv]
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  simp only [Nat.succ_eq_add_one, Functor.map_comp, ProArtinResAlg.hom_comp,
    inclusionFunctor_map_hom, Ideal.Quotient.mk_eq_mk, AlgHom.coe_comp, Function.comp_apply]
  rw [map_R_ideals_mk]
  simp [u_fac, u_S]

lemma issmall_aux_lem (x : pullbackinC (u_fac hr u) p) :
    x ∈ RingHom.ker (fstinC (u_fac hr u) p).hom ↔ x.val.1 = 0 ∧ x.val.2 ∈ RingHom.ker p.hom := by
  constructor <;> intro h
  · have : x.val.1 = 0 := by
      simpa using h
    simp_all [← pullbackprop]
  · rw [RingHom.mem_ker, fstinC_apply]
    simp_all

def issmall_aux_equiv : ↥(RingHom.ker (fstinC (u_fac hr u) p).hom) ≃ₗ[Λ] ↥(RingHom.ker p.hom) where
  toFun x := ⟨x.val.val.2, ((issmall_aux_lem hr p u _).mp x.prop).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨(0, y.val), by simpa using y.2.symm⟩, by rw [issmall_aux_lem]; simp⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rw [issmall_aux_lem] at hx
    simp only [Subtype.mk.injEq]
    refine Subtype.ext (Prod.ext hx.1.symm rfl)
  right_inv := by
    intro y
    simp

instance [small : IsSmallExtension p] : IsSmallExtension (fstinC (u_fac hr u) p) := by
  rw [IsSmallExtension.isSmallExtension_iff_length_ker] at small ⊢
  rw [← small]
  apply (issmall_aux_equiv hr p u).length_eq

include surj in
lemma surj_fst : Surjective (fstinC (u_fac hr u) p).hom := by
  intro y
  obtain ⟨x, hx⟩ := surj ((u_fac hr u).hom y)
  refine ⟨⟨(y, x), hx.symm⟩, ?_⟩
  rw [fstinC_apply]

include surj in
lemma exist_w (i : Fin r) :
    ∃ y, (fstinC (u_fac hr u) p).hom y = Ideal.Quotient.mk _ (MvPowerSeries.X i) :=
  surj_fst hr p surj u (Ideal.Quotient.mk _ (MvPowerSeries.X i))

include surj in
def prew (i : Fin r) : pullbackinC (u_fac hr u) p := (exist_w hr p surj u i).choose

include surj in
@[simp]
lemma prew_def (i : Fin r) :
    (fstinC _ _).hom (prew hr p surj u i) = Ideal.Quotient.mk _ (MvPowerSeries.X i) :=
  (exist_w hr p surj u i).choose_spec

section topo

local instance (X : ArtinResAlg Λ) : UniformSpace X := ⊥
local instance (X : ArtinResAlg Λ) : DiscreteUniformity X := inferInstance
local instance (X : ArtinResAlg Λ) : CompleteSpace X := inferInstance

lemma hassumprew : MvPowerSeries.HasEval (prew hr p surj u) where
  hpow := by
    intro i
    refine IsNilpotent.isTopologicallyNilpotent ?_
    apply isNilpotent_mem_maximalIdeal
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    rw [← isUnit_map_iff (fstinC _ _).hom]
    rw [prew_def]
    simp [MvPowerSeries.isUnit_iff_constantCoeff]
  tendsto_zero := by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]

local instance (X : ArtinResAlg Λ) : @ContinuousSMul Λ X _ ⊥ _ :=
  let _ : UniformSpace Λ := ⊥
  have _ : DiscreteUniformity Λ := inferInstance
  ⟨by
    have inst' : DiscreteUniformity Λ := inferInstance
    rw [@continuous_prod_of_discrete_left]
    intro a
    apply continuous_bot⟩

def w : S →ₐ[Λ] pullbackinC (u_fac hr u) p :=
  let _ : UniformSpace Λ := ⊥
  have _ : DiscreteUniformity Λ := inferInstance
  MvPowerSeries.aeval (hassumprew hr p surj u)

attribute [-instance] topologicalRingQuotientTopology QuotientModule.Quotient.topologicalSpace

open MvPowerSeries.WithPiTopology in
lemma w_def' : (fstinC _ _).hom.comp (w hr p surj u) = Ideal.Quotient.mkₐ _ _ := by
  let _ := proof1.instUniformSpaceCarrier (quotients F hr q)
  let _ : UniformSpace Λ := ⊥
  have _ : DiscreteUniformity Λ := inferInstance
  have _ := proof1.instContinuousSMulCarrier (quotients F hr q)
  rw [w, MvPowerSeries.comp_aeval]
  convert MvPowerSeries.aeval_unique (ε:=Ideal.Quotient.mkₐ Λ (ideals F hr q)) ?_
  · simpa using prew_def _ _ _ _ _
  · apply continuous_of_continuousAt_zero
    rw [ContinuousAt]
    simp only [Ideal.Quotient.mkₐ_eq_mk, map_zero, nhds_discrete, Filter.pure_zero,
      Filter.tendsto_zero, Ideal.Quotient.eq_zero_iff_mem]
    apply Filter.Eventually.mono _ (maxideal_le _ _ _)
    apply eventually_in_maxideal_pow
    simp
  · apply continuous_bot

end topo

lemma w_def (x : S) : (w hr p surj u x).1.1 = Ideal.Quotient.mk _ x :=
  congr($(w_def' hr p surj u) x)

instance : IsLocalHom (w hr p surj u) where
  map_nonunit a ha := by
    rw [isunit_iff_fst_pullback, w_def] at ha
    simp_all

def w_C : ProArtinResAlg.of Λ S ⟶ inclusionFunctor.obj (pullbackinC (u_fac hr u) p) :=
  ProArtinResAlg.ofHom (w hr p surj u)

lemma w_prop :
    (w_C hr p surj u) ≫ inclusionFunctor.map (fstinC (u_fac hr u) p) =
    proartin_quot_mk (C:=ProArtinResAlg.of Λ S) (ideals F hr q) := by
  ext
  simp [w_C, proartin_quot_mk]
  apply w_def

lemma surj_w_fst : Surjective ((w_C hr p surj u) ≫ inclusionFunctor.map (fstinC _ _)).hom := by
  rw [w_prop]
  simp
  apply proartin_quot_mk_surjective

lemma suff3 (h : ∃ v, v ≫ (fstinC (u_fac hr u) p) = transmap F hr (Nat.le_succ q)) :
    ∃ v, v ≫ p = transmap F hr (Nat.le_succ q) ≫ u_fac hr u := by
  obtain ⟨v, hv⟩ := h
  use v ≫ sndinC _ _
  rw [Category.assoc]
  have := (pullbackConeinC (u_fac hr u) p).condition
  simp at this
  rw [← this, ← Category.assoc, hv]

lemma suff4' (h : ideals F hr (q + 1) ≤ RingHom.ker (w_C hr p surj u).hom) :
    ∃ v, v ≫ (fstinC (u_fac hr u) p) = transmap F hr (Nat.le_succ q) := by
  let v := ArtinResAlg.ofHom (B:=pullbackinC (u_fac hr u) p)
    (Ideal.Quotient.liftₐ (ideals F hr (q + 1)) (w_C hr p surj u).hom h)
  use v
  have hv : proartin_quot_mk _ ≫ inclusionFunctor.map v = w_C hr p surj u := by
    ext
    simp [v, proartin_quot_mk]
  have hw := w_prop hr p surj u
  rw [← hv] at hw
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  simpa using congr(($hw).hom x)

lemma mem_indstepset1 [IsSmallExtension p] : RingHom.ker (w_C hr p surj u).hom ∈ indStepSet1 ⟨ideals F hr q⟩ := by
  constructor
  · conv => rhs; rw [RingHom.ker_eq_comap_bot, ← IsSmallExtension.small (p:=(fstinC (u_fac hr u) p))]
    rw [Ideal.mul_le]
    intro a ha b hb
    simp only [Ideal.mem_comap, map_mul]
    apply Ideal.mul_mem_mul
    · have : IsLocalHom (w_C hr p surj u).hom := ProArtinResAlg.Hom.isLocal (w_C hr p surj u)
      simp_all [mem_maximalIdeal, mem_nonunits_iff]
    · have := congr($(w_prop hr p surj u).hom b)
      rw [← Submodule.Quotient.mk_eq_zero] at hb
      simp_all [proartin_quot_mk]
  · intro x hx
    rw [← Submodule.Quotient.mk_eq_zero]
    have : (w_C hr p surj u ≫ inclusionFunctor.map (fstinC _ _)).hom x = 0 := by
      simp_all
    simpa [w_prop] using this

def ker_indstepset1 [IsSmallExtension p] : indStepSet1 ⟨ideals F hr q⟩ :=
  ⟨RingHom.ker (w_C hr p surj u).hom, mem_indstepset1 hr p surj u⟩

variable {η : F.obj A'} (comm' :
  F.map (u_fac hr u) (pairs F hr (exist_factor hr u).choose).2 = F.map p η)

-- here we use [H1 F]
include comm' in
lemma exists_lift [IsSmallExtension p] :
    ∃ x : F.obj (pullbackinC (u_fac hr u) p), F.map (fstinC _ _) x = (pairs F hr q).2 := by
  obtain ⟨x, hx⟩ := pullbackComparison_spec_surj_of_small (u_fac hr u) p ⟨((pairs F hr q).2, η), comm'⟩
  use x
  rw [← pullbackComparison_spec_fst, hx]

-- maybe write this in some generality
def iso_ker_of_surj [IsSmallExtension p] (h : Surjective ⇑(w_C hr p surj u).hom) :
    quot_C Λ (ker_indstepset1 hr p surj u).val ≅ pullbackinC (u_fac hr u) p :=
  ArtinResAlg.ofEquiv (Y:=pullbackinC (u_fac hr u) p) (Ideal.quotientKerAlgEquivOfSurjective h)

lemma iso_ker_of_surj_def [IsSmallExtension p] (h : Surjective ⇑(w_C hr p surj u).hom) :
    proartin_quot_mk _ ≫ inclusionFunctor.map (iso_ker_of_surj hr p surj u h).hom = w_C hr p surj u := by
  ext
  rfl

lemma iso_ker_of_surj_comp [IsSmallExtension p] (h : Surjective ⇑(w_C hr p surj u).hom) :
    (iso_ker_of_surj hr p surj u h).inv ≫ transitionmap_C Λ (ker_indstepset1 hr p surj u).2.2 = fstinC _ _ := by
  rw [Iso.inv_comp_eq]
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  have := iso_ker_of_surj_def hr p surj u h
  apply_fun (· ≫ inclusionFunctor.map (fstinC _ _)) at this
  rw [w_prop] at this
  simpa using congr($(this).hom x).symm

include comm' in
lemma mem_indstepset2 [IsSmallExtension p] (h : Surjective ⇑(w_C hr p surj u).hom) :
    ker_indstepset1 hr p surj u ∈ indStepSet2 F ⟨ideals F hr q⟩ (pairs F hr q).2 := by
  simp only [indStepSet2, Set.mem_setOf_eq]
  obtain ⟨x, hx⟩ := exists_lift hr p u comm'
  refine ⟨F.map (iso_ker_of_surj hr p surj u h).inv x, ?_⟩
  rw [← FunctorToTypes.map_comp_apply, iso_ker_of_surj_comp, hx]

include surj comm' in
lemma suff4 [IsSmallExtension p] :
    ∃ v, v ≫ (fstinC (u_fac hr u) p) = transmap F hr (Nat.le_succ q) := by
  by_cases h : IsEssential (fstinC (u_fac hr u) p)
  · have := proArtin_hom_surj h _ (surj_w_fst hr _ surj _)
    apply suff4'
    apply (indStepExists _ _ _).choose_spec.2
      ⟨ker_indstepset1 hr p surj u, mem_indstepset2 hr p surj u comm' this⟩
  · rw [lem14ii (surj_fst hr _ surj _)] at h
    obtain ⟨s, hs⟩ := h
    use transmap F hr (Nat.le_succ q) ≫ s
    simp_all

end smooth

lemma prop1 [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F] [H2 F] :
    IsSmooth (nattrans_of F (procouple F hr).snd) := by
  rw [isSmooth_iff]
  intro A' A p surj small
  rw [smooth_def_map_surj_iff]
  intro u η comm
  simp [hR] at u
  apply suff1 _ _ _ comm
  apply suff2
  apply suff3
  apply suff4 hr _ surj u (comm' hr p u comm)

theorem ishull [PreservesLimit (Functor.empty.{0} (ArtinResAlg Λ)) F] [H2 F] [H3 F] :
    IsHull F (procouple F
      (exists_xi2 F (Module.finrank k (tangentSpace F)) (Module.finBasis _ _))) :=
  ⟨prop1 F _, prop2 F _⟩

end proof1
