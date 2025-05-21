import Mathlib.Algebra.Module.Torsion
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Ideal.Cotangent
import Schlessinger.Categories.Lemma

-- maybe we dont need the IsLocalRing Λ assumption for most of this
-- (would need to add IsLocalHom (algbra Λ X) and Y)

set_option linter.style.header false
-- set_option profiler true

-- universe u v w

open IsLocalRing Function Deformation

variable {Λ : Type*} [CommRing Λ] -- [IsNoetherianRing Λ]

section cotangentSpace

variable [IsLocalRing Λ] (X : Type*) [CommRing X] [Algebra Λ X] [IsLocalRing X]

variable (Λ) in
abbrev denom_ideal : Ideal X := maximalIdeal X ^ 2 ⊔ Ideal.map (algebraMap Λ X) (maximalIdeal Λ)

variable (Λ) in
abbrev denom : Submodule X (maximalIdeal X) :=
  Submodule.comap (Submodule.subtype (maximalIdeal X)) (denom_ideal Λ X)


-- variable (Λ) in
-- abbrev denom_sub : Submodule Λ X := (denom_ideal Λ X).restrictScalars Λ

-- variable (Λ) in
-- @[simp]
-- def denom' : Submodule Λ (maximalIdeal X) :=
--   (denom_sub Λ X).comap (Submodule.subtype ((maximalIdeal X).restrictScalars Λ))

variable (Λ) in
abbrev relativeCotangentSpace := (maximalIdeal X) ⧸ denom Λ X

variable {X} {Y : Type*} [CommRing Y] [Algebra Λ Y] [IsLocalRing Y]
  (f f' : X →ₐ[Λ] Y) [IsLocalHom f] [IsLocalHom f']

variable {Z : Type*} [CommRing Z] [Algebra Λ Z] [IsLocalRing Z]
  (g : Y →ₐ[Λ] Z) [IsLocalHom g]

omit [IsLocalRing Λ] in
lemma denom_map1' : (maximalIdeal X) ^ 2  ≤ (maximalIdeal Y ^ 2).comap f := by
  have := comap_maximalIdeal f
  simp only [sq]
  apply le_trans _ (Ideal.le_comap_mul _)
  apply mul_le_mul this this <;> simp

-- variable [IsLocalHom (algebraMap Λ X)] [IsLocalHom (algebraMap Λ Y)]

omit [IsLocalRing X] [IsLocalRing Y] [IsLocalHom f] in
lemma denom_map2 :
    (maximalIdeal Λ).map (algebraMap Λ X) ≤ ((maximalIdeal Λ).map (algebraMap Λ Y)).comap f := by
  intro x hx
  have := Ideal.mem_map_of_mem f.toRingHom hx
  rw [Ideal.map_map] at this
  simp_all

lemma denom_map : (denom_ideal Λ X) ≤ (denom_ideal Λ Y).comap f := by
  dsimp [denom_ideal]
  apply le_trans _ (Ideal.le_comap_sup _)
  apply sup_le_sup
  · exact denom_map1' f
  · exact denom_map2 f

def relativeCotangentSpace.map_aux' :
    relativeCotangentSpace Λ X →ₗ[Λ] relativeCotangentSpace Λ Y := by
  apply Submodule.mapQ ((denom Λ X).restrictScalars Λ) ((denom Λ Y).restrictScalars Λ)
    (maximalIdeal_map f)
  exact fun _ h ↦ (denom_map f) h

-- `h` can be replaced by `comap_maximalIdeal f x.2`
@[simp]
lemma relativeCotangentSpace.map_aux'_apply (x : maximalIdeal X) {h} :
    relativeCotangentSpace.map_aux' f (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk (Subtype.mk (f x) h) := rfl

@[simp]
lemma relativeCotangentSpace.map_aux'_comp : relativeCotangentSpace.map_aux' (g.comp f) =
    (relativeCotangentSpace.map_aux' g).comp (relativeCotangentSpace.map_aux' f) := by
  apply LinearMap.ext
  intro x
  induction' x using Submodule.Quotient.induction_on with x
  simp

lemma istorsion : Module.IsTorsionBySet Λ (relativeCotangentSpace Λ X) (maximalIdeal Λ) := by
  rintro x ⟨r, hr⟩
  induction' x using Submodule.Quotient.induction_on with x
  obtain ⟨x, hx⟩ := x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  change r • x ∈ denom_ideal Λ X
  apply Ideal.mem_sup_right
  suffices r • x ∈ (maximalIdeal Λ) • (⊤ : Submodule Λ X) by
    simp_all only [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, Ideal.smul_top_eq_map,
      Submodule.restrictScalars_mem]
  apply Submodule.smul_mem_smul hr
  trivial

instance : Module (ResidueField Λ) (relativeCotangentSpace Λ X) := istorsion.module

instance : IsScalarTower Λ (ResidueField Λ) (relativeCotangentSpace Λ X) :=
  Module.IsTorsionBySet.isScalarTower istorsion

lemma istorsion' : Module.IsTorsionBySet X (relativeCotangentSpace Λ X) (maximalIdeal X) := by
  rintro x ⟨r, hr⟩
  induction' x using Submodule.Quotient.induction_on with x
  obtain ⟨x, hx⟩ := x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  change r • x ∈ denom_ideal Λ X
  apply Ideal.mem_sup_left
  rw [sq]
  apply Ideal.mul_mem_mul hr hx

instance : Module (ResidueField X) (relativeCotangentSpace Λ X) := istorsion'.module

instance : IsScalarTower Λ (ResidueField X) (relativeCotangentSpace Λ X) :=
  Module.IsTorsionBySet.isScalarTower istorsion'

instance [IsLocalHom (algebraMap Λ X)] :
    IsScalarTower (ResidueField Λ) (ResidueField X) (relativeCotangentSpace Λ X) where
  smul_assoc x y z := by
    induction' x using Submodule.Quotient.induction_on with x
    induction' y using Submodule.Quotient.induction_on with y
    induction' z using Submodule.Quotient.induction_on with z
    apply (Submodule.Quotient.eq _).mpr -- thanks definitional equality
    dsimp only
    rw [← smul_assoc, Algebra.smul_def]
    simp

def map_relCotan :
    relativeCotangentSpace Λ X →ₗ[ResidueField Λ] relativeCotangentSpace Λ Y where
  toFun := relativeCotangentSpace.map_aux' f
  map_add' := by simp
  map_smul' r x := by
    induction' r using Submodule.Quotient.induction_on with r
    simp [Module.IsTorsionBySet.mk_smul istorsion]

-- `h` can be replaced by `comap_maximalIdeal f x.2`
@[simp]
lemma map_relCotan_apply (x : maximalIdeal X) :
    map_relCotan f (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk (Subtype.mk (f x) (comap_maximalIdeal f x.2)) := rfl

@[simp]
lemma map_relCotan_comp :
    map_relCotan (g.comp f) = (map_relCotan g).comp (map_relCotan f) := by
  apply LinearMap.ext
  intro x
  induction' x using Submodule.Quotient.induction_on with x
  simp

variable (Λ X) in
def cotan_to_relcotan : (maximalIdeal X).Cotangent →ₗ[X] relativeCotangentSpace Λ X := by
  refine Submodule.factor ?_
  rw [denom, ← Submodule.map_le_iff_le_comap]
  apply le_sup_of_le_left
  simp_all only [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul, sq]
  rfl

@[simp]
lemma cotan_to_relcotan_apply (x : maximalIdeal X) :
  cotan_to_relcotan Λ X (Submodule.Quotient.mk x) = (Submodule.Quotient.mk x) := rfl

variable (Λ X) in
lemma cotan_to_relcotan_surjective : Surjective (cotan_to_relcotan Λ X) := by
  rw [cotan_to_relcotan]
  apply Submodule.factor_surjective

lemma commutativediag :
    (cotan_to_relcotan Λ Y) ∘ (Ideal.mapCotangent _ _ f (comap_maximalIdeal f)) =
    (map_relCotan f) ∘ (cotan_to_relcotan Λ X) := by
  ext x
  induction x using Submodule.Quotient.induction_on
  simp only [comp_apply]
  rfl

end cotangentSpace
