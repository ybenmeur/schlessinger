import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Types.Shapes
import Mathlib.RingTheory.Finiteness.Prod

universe u

open CategoryTheory Limits ZeroObject ModuleCat FGModuleCat

variable {R : Type u} [CommRing R] (L : FGModuleCat R ⥤ Type u) [PreservesFiniteProducts L]
  (M N : FGModuleCat R)

lemma isZero_zero : IsZero (FGModuleCat.of R PUnit) where
  unique_to Y := (isZero_of_subsingleton (.of R PUnit)).unique_to Y.obj
  unique_from Y := (isZero_of_subsingleton (.of R PUnit)).unique_from Y.obj

instance : HasZeroObject (FGModuleCat R) :=
  ⟨⟨FGModuleCat.of R PUnit, isZero_zero⟩⟩

noncomputable def isTerminalObjZero : IsTerminal (L.obj 0) :=
  HasZeroObject.zeroIsTerminal.isTerminalObj L

noncomputable instance : Unique (L.obj 0) :=
  (Types.isTerminalEquivUnique _) (isTerminalObjZero _)

@[simps!]
def smul_hom (a : R) := FGModuleCat.ofHom (DistribMulAction.toLinearMap R M a)

@[simps!]
def add_hom := FGModuleCat.ofHom (LinearMap.coprod (LinearMap.id (R:=R) (M:=M)) LinearMap.id)

@[simps!]
def zero_hom : M ⟶ N := 0

noncomputable instance : Zero (L.obj M) where
  zero := L.map (zero_hom 0 M) default

noncomputable def cone : LimitCone (pair M N) where
  cone :=
    { pt := FGModuleCat.of R (M × N)
      π :=
        { app := fun j =>
            Discrete.casesOn j fun j =>
              WalkingPair.casesOn j (ofHom <| LinearMap.fst R M N) (ofHom <| LinearMap.snd R M N)
          naturality := by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟨⟩⟩⟩ <;> rfl } }
  isLimit :=
    { lift := fun s => ofHom <| LinearMap.prod
        (s.π.app ⟨WalkingPair.left⟩).hom
        (s.π.app ⟨WalkingPair.right⟩).hom
      fac := by rintro s (⟨⟩ | ⟨⟩) <;> rfl
      uniq := fun s m w => by
        simp_rw [← w ⟨WalkingPair.left⟩, ← w ⟨WalkingPair.right⟩]
        rfl }
    -- isLimitOfReflects (forget₂ (FGModuleCat R) (ModuleCat R)) (binaryProductLimitCone M.obj N.obj).isLimit

noncomputable def iso : L.obj (.of _ (M × N)) ≅ L.obj M × L.obj N :=
  IsLimit.conePointUniqueUpToIso
    ((IsLimit.postcomposeHomEquiv (pairComp _ _ _) _).invFun
      (isLimitOfPreserves L (cone M N).isLimit))
    (Types.binaryProductLimitCone (L.obj M) (L.obj N)).isLimit


noncomputable instance : Add (L.obj M) where
  add x y := (L.map (add_hom _) ((iso _ _ _).inv (x, y)))

instance : SMul R (L.obj M) where
  smul r x := L.map (smul_hom _ r) x

noncomputable instance : AddCommMonoid (L.obj M) where
  add_assoc := sorry
  zero_add := sorry
  add_zero := sorry
  nsmul := sorry
  nsmul_zero := sorry
  nsmul_succ := sorry
  add_comm := sorry

instance : Module R (L.obj M) where
  one_smul := sorry
  mul_smul := sorry
  smul_zero := sorry
  smul_add := sorry
  add_smul := sorry
  zero_smul := sorry

variable (L' : FGModuleCat R ⥤ Type u) [PreservesFiniteProducts L'] (η : L ⟶ L')

def linmap_of_nattrans : L.obj M →ₗ[R] L'.obj M where
  toFun := η.app M
  map_add' := sorry
  map_smul' := sorry

-- maybe also (M ⟶ N) →ₗ[R] (L.obj M ⟶ L.obj N)
