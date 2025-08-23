import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Types.Shapes
import Mathlib.RingTheory.Finiteness.Prod

universe u

open CategoryTheory Limits ZeroObject FGModuleCat

namespace vs

variable {R : Type u} [CommRing R] (L : FGModuleCat R ⥤ Type u)
  (M N : FGModuleCat.{u} R)

section zero

lemma isZero_zero : IsZero (of R PUnit) where
  unique_to Y := (ModuleCat.isZero_of_subsingleton (.of R PUnit)).unique_to Y.obj
  unique_from Y := (ModuleCat.isZero_of_subsingleton (.of R PUnit)).unique_from Y.obj

instance : HasZeroObject (FGModuleCat R) :=
  ⟨⟨FGModuleCat.of R PUnit, isZero_zero⟩⟩

variable [PreservesFiniteProducts L]

noncomputable def isTerminalObjZero : IsTerminal (L.obj 0) :=
  HasZeroObject.zeroIsTerminal.isTerminalObj L

noncomputable instance : Unique (L.obj 0) :=
  (Types.isTerminalEquivUnique _) (isTerminalObjZero _)

end zero

section prod

abbrev prod := FGModuleCat.of R (M × N)

def fst := FGModuleCat.ofHom <| LinearMap.fst R M N
def snd := FGModuleCat.ofHom <| LinearMap.snd R M N
variable {M N} in
def lift {M' : FGModuleCat.{u} R} (f : M' ⟶ M) (g : M' ⟶ N) :=
  FGModuleCat.ofHom <| LinearMap.prod f.hom g.hom
variable {M N} in
def map {M' N' : FGModuleCat.{u} R} (f : M' ⟶ M) (g : N' ⟶ N) :=
  FGModuleCat.ofHom <| LinearMap.prodMap f.hom g.hom
def diag := lift (𝟙 M) (𝟙 M)

@[simp]
lemma lift_fst {M' : FGModuleCat.{u} R} (f : M' ⟶ M) (g : M' ⟶ N) :
  lift f g ≫ fst _ _ = f := rfl
@[simp]
lemma lift_snd {M' : FGModuleCat.{u} R} (f : M' ⟶ M) (g : M' ⟶ N) :
  lift f g ≫ snd _ _ = g := rfl

@[simp]
lemma map_fst {M' N' : FGModuleCat.{u} R} (f : M' ⟶ M) (g : N' ⟶ N) :
  map f g ≫ fst _ _ = fst _ _ ≫ f := rfl
@[simp]
lemma map_snd {M' N' : FGModuleCat.{u} R} (f : M' ⟶ M) (g : N' ⟶ N) :
  map f g ≫ snd _ _ = snd _ _ ≫ g := rfl

@[simps!]
noncomputable def cone : LimitCone (pair M N) where
  cone :=
    { pt := prod M N
      π :=
        { app := fun j =>
            Discrete.casesOn j fun j =>
              WalkingPair.casesOn j (fst M N) (snd M N)
          naturality := by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟨⟩⟩⟩ <;> rfl } }
  isLimit :=
    { lift := fun s => lift (s.π.app ⟨WalkingPair.left⟩) (s.π.app ⟨WalkingPair.right⟩)
      fac := by rintro s (⟨⟩ | ⟨⟩) <;> rfl
      uniq := fun s m w => by
        simp_rw [← w ⟨WalkingPair.left⟩, ← w ⟨WalkingPair.right⟩]
        rfl }

lemma cone_π_left : (cone M N).cone.π.app ⟨WalkingPair.left⟩ = fst _ _ := rfl
lemma cone_π_right : (cone M N).cone.π.app ⟨WalkingPair.right⟩ = snd _ _ := rfl

def swap : prod M N ≅ prod N M := (LinearEquiv.prodComm _ _ _).toFGModuleCatIso
@[simp]
lemma swap_hom_fst : (swap _ _).hom ≫ fst _ _ = snd M N := rfl
@[simp]
lemma swap_hom_snd : (swap _ _).hom ≫ snd _ _ = fst M N := rfl


def assoc (P : FGModuleCat R) : prod (prod M N) P ≅ prod M (prod N P) :=
  (LinearEquiv.prodAssoc _ _ _ _).toFGModuleCatIso
@[simp]
lemma assoc_fst (P : FGModuleCat R) : (assoc M N P).hom ≫ fst _ _ = fst _ _ ≫ fst _ _ := rfl
@[simp]
lemma assoc_snd_fst (P : FGModuleCat R) :
    (assoc M N P).hom ≫ snd _ _ ≫ fst _ _ = fst _ _ ≫ snd _ _ := rfl
@[simp]
lemma assoc_snd_snd (P : FGModuleCat R) : (assoc M N P).hom ≫ snd _ _ ≫ snd _ _ = snd _ _ := rfl

def inl := ofHom <| LinearMap.inl R M N
@[simp]
lemma inl_fst : inl _ _ ≫ fst M N = 𝟙 _ := rfl
@[simp]
lemma inl_snd : inl _ _ ≫ snd M N = 0 := rfl

def inr := ofHom <| LinearMap.inr R M N
@[simp]
lemma inr_fst : inr _ _ ≫ snd M N = 𝟙 _ := rfl
@[simp]
lemma inr_snd : inr _ _ ≫ fst M N = 0 := rfl

end prod

section homs

@[simps!]
def smul_hom (a : R) := FGModuleCat.ofHom (DistribMulAction.toLinearMap R M a)

@[simp]
lemma smul_hom_one : smul_hom M 1 = 𝟙 M := by ext; simp

@[simp]
lemma smul_hom_zero : smul_hom M 0 = 0 := by ext; simp

@[simps!]
def add_hom := FGModuleCat.ofHom (LinearMap.coprod (LinearMap.id (R:=R) (M:=M)) LinearMap.id)

@[simps!]
def zero_hom : M ⟶ N := 0

end homs

section prodiso

variable [PreservesFiniteProducts L]

noncomputable def islimit_map := (IsLimit.postcomposeHomEquiv (pairComp _ _ _) _).invFun
      (isLimitOfPreserves L (cone M N).isLimit)

noncomputable def iso : L.obj (prod M N) ≅ L.obj M × L.obj N :=
  IsLimit.conePointUniqueUpToIso
    ((IsLimit.postcomposeHomEquiv (pairComp _ _ _) _).invFun
      (isLimitOfPreserves L (cone M N).isLimit))
    (Types.binaryProductLimit (L.obj M) (L.obj N))

lemma iso_hom_fst :
    L.map (fst M N) = (iso _ _ _).hom ≫ (Types.binaryProductCone _ _).fst := by
  rw [← BinaryFan.π_app_left, iso, IsLimit.conePointUniqueUpToIso_hom_comp]
  simp [pairComp]

lemma iso_inv_fst :
    (iso _ _ _).inv ≫ L.map (fst M N) = (Types.binaryProductCone _ _).fst := by
  rw [Iso.inv_comp_eq, iso_hom_fst]

@[simp]
lemma iso_inv_fst_apply (x : L.obj M × L.obj N) : L.map (fst M N) ((iso _ _ _).inv x) = x.1 :=
  congrFun (iso_inv_fst _ _ _) x

@[simp ←]
lemma iso_hom_fst_apply (x : L.obj (prod M N)) : L.map (fst M N) x = ((iso _ _ _).hom x).1 :=
  congrFun (iso_hom_fst _ _ _) x

lemma iso_hom_snd :
    L.map (snd M N) = (iso _ _ _).hom ≫ (Types.binaryProductCone _ _).snd := by
  rw [← BinaryFan.π_app_right, iso, IsLimit.conePointUniqueUpToIso_hom_comp]
  simp [pairComp]

lemma iso_inv_snd :
    (iso _ _ _).inv ≫ L.map (snd M N) = (Types.binaryProductCone _ _).snd := by
  rw [Iso.inv_comp_eq, iso_hom_snd]

@[simp]
lemma iso_inv_snd_apply (x : L.obj M × L.obj N) : L.map (snd M N) ((iso _ _ _).inv x) = x.2 :=
  congrFun (iso_inv_snd _ _ _) x

@[simp ←]
lemma iso_hom_snd_apply (x : L.obj (prod M N)) : L.map (snd M N) x = ((iso _ _ _).hom x).2 :=
  congrFun (iso_hom_snd _ _ _) x

lemma iso_map (M' N' : FGModuleCat.{u} R) (x : L.obj M) (y : L.obj N) (f : M ⟶ M')
    (g : N ⟶ N') :
    (iso _ _ _).inv (L.map f x, L.map g y) =
    L.map (map f g) ((iso _ _ _).inv (x, y)) := by
  rw [← (iso L M' N').toEquiv.apply_eq_iff_eq]
  ext
  · simp only [Iso.toEquiv_fun, inv_hom_id_apply, obj_carrier, ← iso_hom_fst_apply, ←
    FunctorToTypes.map_comp_apply, map_fst, Functor.map_comp, types_comp_apply, iso_inv_fst_apply]
  · simp only [Iso.toEquiv_fun, inv_hom_id_apply, obj_carrier, ← iso_hom_snd_apply, ←
    FunctorToTypes.map_comp_apply, map_snd, Functor.map_comp, types_comp_apply, iso_inv_snd_apply]

lemma iso_map_1 (M' : FGModuleCat.{u} R) (x : L.obj M) (y : L.obj N) (f : M ⟶ M') :
    (iso _ _ _).inv (L.map f x, y) =
    L.map (map f (𝟙 _)) ((iso _ _ _).inv (x, y)) := by
  simpa using iso_map _ _ _ _ _ x y f (𝟙 _)

lemma iso_map_2 (N' : FGModuleCat.{u} R) (x : L.obj M) (y : L.obj N) (g : N ⟶ N') :
    (iso _ _ _).inv (x, L.map g y) =
    L.map (map (𝟙 _) g) ((iso _ _ _).inv (x, y)) := by
  simpa using iso_map _ _ _ _ _ x y (𝟙 _) g

end prodiso

instance : SMul R (L.obj M) where
  smul r x := L.map (smul_hom _ r) x

@[local simp]
lemma smul_def (a : R) (x : L.obj M) : a • x = L.map (smul_hom _ a) x := rfl

variable [PreservesFiniteProducts L]

noncomputable instance : Zero (L.obj M) where
  zero := L.map (zero_hom 0 M) default

lemma zero_def : 0 = L.map (zero_hom 0 M) default := rfl

noncomputable instance : Add (L.obj M) where
  add x y := (L.map (add_hom _) ((iso _ _ _).inv (x, y)))

@[local simp]
lemma add_def (x y : L.obj M) : x + y = (L.map (add_hom _) ((iso _ _ _).inv (x, y))) := rfl

@[simp]
lemma carrier_of (V : FGModuleCat R) :
  .of R V = V := rfl

section comm

lemma addswap_comm : (swap M M).hom ≫ add_hom M = add_hom M := by
  apply hom_ext
  apply LinearMap.ext
  intro x
  simpa [swap] using add_comm _ _

lemma addassoc_comm : map (add_hom M) (𝟙 _) ≫ add_hom M =
    (assoc _ _ _).hom ≫ map (𝟙 _) (add_hom M) ≫ add_hom M  := by
  apply hom_ext
  apply LinearMap.ext
  intro x
  simpa [assoc, map] using add_assoc _ _ _

lemma addinl_comm : inl _ _ ≫ add_hom M = 𝟙 _ := by
  ext
  simp [inl]

lemma addinr_comm : inr _ _ ≫ add_hom M = 𝟙 _ := by
  ext
  simp [inr]

lemma addsmul_comm (a b : R) : smul_hom _ (a + b) =
    diag M ≫ map (smul_hom _ a) (smul_hom _ b) ≫ add_hom _ := by
  apply hom_ext
  apply LinearMap.ext
  intro x
  simpa using add_smul a b x

lemma smuladd_comm (a : R) : add_hom _ ≫ smul_hom _ a =
    map (smul_hom _ a) (smul_hom _ a) ≫ add_hom M := by
  apply hom_ext
  apply LinearMap.ext
  intro x
  simp [map]

@[simp]
lemma swapiso (x : L.obj M × L.obj N) :
    L.map (swap _ _).hom ((iso _ _ _).inv x) = (iso _ _ _).inv (x.2, x.1) := by
  rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
  ext
  · simp only [Iso.toEquiv_fun, ← iso_hom_fst_apply, carrier_of, ← FunctorToTypes.map_comp_apply,
    swap_hom_fst, iso_inv_snd_apply, inv_hom_id_apply]
  · simp only [Iso.toEquiv_fun, ← iso_hom_snd_apply, carrier_of, ← FunctorToTypes.map_comp_apply,
    swap_hom_snd, iso_inv_fst_apply, inv_hom_id_apply]

@[simp]
lemma map_zero (x : L.obj M) : L.map (0 : M ⟶ N) x = 0 := by
  rw [← comp_zero (f:=zero_hom M 0), L.map_comp, types_comp_apply]
  apply congrArg
  subsingleton

@[simp]
lemma inliso (x : L.obj M) : L.map (inl M N) x = (iso _ _ _).inv (x, 0) := by
  rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
  ext
  · simp only [carrier_of, Iso.toEquiv_fun, ← iso_hom_fst_apply, ← FunctorToTypes.map_comp_apply,
    inl_fst, FunctorToTypes.map_id_apply, inv_hom_id_apply]
  · simp only [carrier_of, Iso.toEquiv_fun, ← iso_hom_snd_apply, ← FunctorToTypes.map_comp_apply,
    inl_snd, map_zero, inv_hom_id_apply]

@[simp]
lemma inriso (x : L.obj N) : L.map (inr M N) x = (iso _ _ _).inv (0, x) := by
  rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
  ext
  · simp only [carrier_of, Iso.toEquiv_fun, ← iso_hom_fst_apply, ← FunctorToTypes.map_comp_apply,
    inr_snd, map_zero, inv_hom_id_apply]
  · simp only [carrier_of, Iso.toEquiv_fun, ← iso_hom_snd_apply, ← FunctorToTypes.map_comp_apply,
    inr_fst, FunctorToTypes.map_id_apply, inv_hom_id_apply]

@[simp]
lemma associso (x y z) : L.map (assoc M M M).hom ((iso _ _ _).inv ((iso L M M).inv (x, y), z)) =
    (iso _ _ _).inv (x, (iso L M M).inv (y, z)) := by
  rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
  ext
  · simp [← FunctorToTypes.map_comp_apply]
  · rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
    ext
    · simp only [Iso.toEquiv_fun, ← iso_hom_snd_apply, of_carrier, ← iso_hom_fst_apply, carrier_of,
      inv_hom_id_apply, ← FunctorToTypes.map_comp_apply]
      simp
    · simp only [Iso.toEquiv_fun, ← iso_hom_snd_apply, of_carrier, carrier_of, inv_hom_id_apply,
      ← FunctorToTypes.map_comp_apply]
      simp

@[simp]
lemma diagiso (x) : L.map (diag M) x = (iso _ _ _).inv (x, x) := by
  rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
  ext
  · simp only [obj_carrier, carrier_of, diag, Iso.toEquiv_fun, ← iso_hom_fst_apply,
    inv_hom_id_apply, ← FunctorToTypes.map_comp_apply, lift_fst, L.map_id, types_id_apply]
  · simp only [obj_carrier, carrier_of, diag, Iso.toEquiv_fun, ← iso_hom_snd_apply,
    inv_hom_id_apply, ← FunctorToTypes.map_comp_apply, lift_snd, FunctorToTypes.map_id_apply]

end comm

noncomputable instance : AddCommMonoid (L.obj M) where
  add_assoc x y z := by
    have := congr(L.map $(addassoc_comm M))
    replace := congrFun this ((iso _ _ _).inv (((iso _ _ _).inv (x, y)), z))
    simpa  [iso_map_1, iso_map_2] using this
  zero_add x := by
    have := congr(L.map $(addinr_comm M))
    simpa using congrFun this x
  add_zero x := by
    have := congr(L.map $(addinl_comm M))
    simpa using congrFun this x
  nsmul := nsmulRec
  add_comm x y := by
    have := congr(L.map $(addswap_comm M))
    simpa using congrFun this ((iso _ _ _).inv (y, x))

instance : Module R (L.obj M) where
  one_smul _ := by simp only [smul_def, smul_hom_one, L.map_id M, types_id_apply]
  mul_smul _ _ _ := by
    simp only [smul_def, ← FunctorToTypes.map_comp_apply]
    apply congrFun
    apply congrArg
    ext
    simp only [smul_hom_hom_apply, of_carrier, FGModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, map_smul]
    rw [mul_comm]
    apply mul_smul
  smul_zero _ := by simp [zero_hom, ← FunctorToTypes.map_comp_apply, -Functor.map_comp, zero_def,
    -map_zero]
  smul_add a x y := by
    have := congr(L.map $(smuladd_comm M a))
    simpa [iso_map] using congrFun this ((iso _ _ _).inv (x, y))
  add_smul a b x := by
    have := congr(L.map $(addsmul_comm M a b))
    simpa [iso_map] using congrFun this x
  zero_smul _ := by simp

noncomputable instance : AddCommGroup (L.obj M) := Module.addCommMonoidToAddCommGroup R

variable {L} {L' : FGModuleCat R ⥤ Type u} [PreservesFiniteProducts L'] (η : L ⟶ L')

def linmap_of_nattrans (M : FGModuleCat R) : L.obj M →ₗ[R] L'.obj M where
  toFun := η.app M
  map_add' x y := by
    have := congrFun (η.naturality (add_hom M)) ((iso L M M).inv (x, y))
    simp at this
    simp [this]
    clear this
    apply congrArg
    rw [← (iso _ _ _).toEquiv.apply_eq_iff_eq]
    ext
    · simpa using congrFun (η.naturality (fst M M)).symm ((iso L M M).inv (x, y))
    · simpa using congrFun (η.naturality (snd M M)).symm ((iso L M M).inv (x, y))
  map_smul' _ _ := by
    simpa [-NatTrans.naturality] using congrFun (η.naturality (smul_hom _ _)) _

lemma nattrans_eq_linmap (M : FGModuleCat R) : η.app M = linmap_of_nattrans η M := rfl

-- maybe also (M ⟶ N) →ₗ[R] (L.obj M ⟶ L.obj N)


lemma exists_iso_finmodule {R : Type u} [Field R] (M : FGModuleCat R) :
    ∃ n, Nonempty (M ≅ (of R (Fin n → R))) := by
  use Module.finrank R M
  have := nonempty_linearEquiv_of_lift_rank_eq (R:=R) (M:=M)
    (M':=of R (Fin (Module.finrank R M) → R)) (by simp)
  apply Nonempty.intro
  apply LinearEquiv.toFGModuleCatIso
  apply Classical.choice this

-- induction on the dimension of M
instance isIso_natTrans_of_isIso_dim1 {R : Type u} [Field R] {L L' : FGModuleCat R ⥤ Type u}
    [PreservesFiniteProducts L] [PreservesFiniteProducts L'] (η : L ⟶ L')
    [h : IsIso (η.app (of R R))] : IsIso η := by
  sorry

end vs

-- #min_imports
