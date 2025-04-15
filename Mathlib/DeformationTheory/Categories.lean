import Mathlib.DeformationTheory.InverseLimit
import Mathlib.DeformationTheory.IsResidueAlgebra
import Mathlib.DeformationTheory.LocalAlgebras
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki

universe u v

open CategoryTheory IsLocalRing Deformation

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ] [IsLocalRing Λ]
variable (A : LocalAlg Λ)

class isArtinResidueAlg : Prop where
  [isArtinian : IsArtinianRing A]
  [isResidueAlgebra : IsResidueAlgebra Λ A]

variable (Λ) in
abbrev ArtinResidueAlg := FullSubcategory (isArtinResidueAlg (Λ := Λ))

variable (Λ) in
def ArtinResidueAlg.of' [IsArtinianRing A] [IsResidueAlgebra Λ A] : ArtinResidueAlg Λ := by tauto

variable (Λ) in
abbrev ArtinResidueAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsArtinianRing X] [IsResidueAlgebra Λ X] : ArtinResidueAlg Λ := .of' Λ (.of Λ X)

variable (B : ArtinResidueAlg Λ)

instance : CoeSort (ArtinResidueAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩

-- attribute [coe] LocalAlg.carrier
instance : IsArtinianRing B := B.property.isArtinian

instance : IsResidueAlgebra Λ B := B.property.isResidueAlgebra

abbrev obj := fun n ↦ A ⧸ (maximalIdeal A) ^ n

instance (n) : Nontrivial (A ⧸ (maximalIdeal A) ^ (n + 1)) := by
  apply Ideal.Quotient.nontrivial
  refine ne_top_of_le_ne_top ?_ (Ideal.pow_le_pow_right (Nat.le_add_left 1 n))
  rw [pow_one]
  exact Ideal.IsPrime.ne_top'

def func {i j} (h : i ≤ j) : obj A j →ₐ[Λ] obj A i := by
  refine Ideal.Quotient.liftₐ _ (Ideal.Quotient.mkₐ _ _) ?_
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (Ideal.pow_le_pow_right (by linarith)) ha

abbrev proLimit := Algebra.InverseLimit (func A)

-- omit [IsNoetherianRing Λ] [IsLocalRing Λ] in
@[simp]
lemma proLimit.prop (a : proLimit A) {i j} (h : i ≤ j) {thing} :
    Ideal.Quotient.lift _ (Ideal.Quotient.mkₐ Λ _).toRingHom thing (a.val j) = a.val i :=
  a.prop _ _ h

def inj : A →ₐ[Λ] proLimit A := by
  apply Algebra.InverseLimit.map_of_maps (func A) (fun _ ↦ Ideal.Quotient.mkₐ _ _)
  simp [func]

-- omit [IsNoetherianRing Λ] [IsLocalRing Λ] in
@[simp]
lemma inj_apply (a n) : (inj A a).val n = a := rfl

-- omit [IsNoetherianRing Λ] [IsLocalRing Λ] in
lemma inj_inj [IsNoetherianRing A] : Function.Injective (inj A) := by
  rw [@injective_iff_map_eq_zero]
  intro a ha
  rw [← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro n
  apply_fun fun x ↦ x.val n at ha
  simp at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp ha

-- TODO : refactor everything here to not rely on the category
-- I could use the definition IsAdicComplete
variable (Λ) in
class LocalAlg.isComplete where
  surj : Function.Surjective (inj A)

-- TODO : make an iso from this
noncomputable def LocalAlg.equiv_prolimit [IsNoetherianRing A] [LocalAlg.isComplete Λ A] :
    A ≃ₐ[Λ] proLimit A :=
  .ofBijective (inj _) ⟨inj_inj _, LocalAlg.isComplete.surj⟩


instance isComplete_of_artinian [IsArtinianRing A] : A.isComplete Λ := by
  constructor
  obtain ⟨n, hn⟩ : ∃ n, maximalIdeal A ^ n = ⊥ := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    use n
    rw [← jacobson_eq_maximalIdeal]
    · assumption
    · exact Ne.symm top_ne_bot
  intro y
  use Quotient.out (y.val n)
  ext i
  by_cases h : i ≤ n
  · sorry
  · sorry

class isProArtinResidueAlg : Prop where
  [isNoetherian : IsNoetherianRing A]
  [isComplete : LocalAlg.isComplete Λ A]
  [isProLimit : ∀ n, isArtinResidueAlg (.of Λ (obj A (n + 1)))]

variable (Λ) in
abbrev ProArtinResidueAlg := FullSubcategory (isProArtinResidueAlg (Λ := Λ))

variable (Λ) in
def ProArtinResidueAlg.of' [IsNoetherianRing A] [LocalAlg.isComplete Λ A]
    [∀ n, isArtinResidueAlg (.of Λ (obj A (n + 1)))] :
    ProArtinResidueAlg Λ := by tauto

-- variable (Λ) in
-- abbrev ProArtinResidueAlg.of (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]
--     [IsNoetherianRing X] [LocalAlg.isComplete Λ (.of Λ X)]
--     [∀ n, isArtinResidueAlg (.of Λ (obj (.of Λ X) (n + 1)))] :
--     ProArtinResidueAlg Λ := .of' Λ (.of Λ X)

variable (C : ProArtinResidueAlg Λ)

instance : CoeSort (ProArtinResidueAlg Λ) (LocalAlg Λ) := ⟨fun x ↦ x.obj⟩
-- instance : CoeSort (ProArtinResidueAlg Λ) (Type v) := ⟨fun x ↦ x.obj⟩

instance : IsNoetherianRing C := C.property.isNoetherian

instance : LocalAlg.isComplete Λ C := C.property.isComplete

instance (n) : isArtinResidueAlg (.of Λ (obj C.obj (n + 1))) := C.property.isProLimit n

-- maybe bad defs?
-- omit [IsNoetherianRing Λ] [IsLocalRing Λ] in
lemma inclusion : isArtinResidueAlg A → isProArtinResidueAlg A := by
  rintro ⟨a, b⟩
  have : IsNoetherianRing A := inferInstance
  have : LocalAlg.isComplete Λ A := inferInstance
  have : ∀ n, isArtinResidueAlg (.of Λ (obj A (n + 1))) := by
    intro n
    have : IsArtinianRing (obj A (n + 1)) := inferInstance
    have : IsResidueAlgebra Λ (obj A (n + 1)) := inferInstance
    tauto
  (expose_names; exact { isNoetherian := this_1, isComplete := this_2, isProLimit := this })

def inclusionFunctor : (ArtinResidueAlg Λ) ⥤ (ProArtinResidueAlg Λ) :=
  FullSubcategory.map (inclusion (Λ:=Λ))

instance : IsLocalRing (proLimit A) := sorry

instance : IsNoetherianRing (proLimit A) := sorry

instance : LocalAlg.isComplete Λ (.of _ (proLimit A)) := sorry

variable (n) in
#synth IsLocalRing (obj A (n + 1))

instance (n) : IsLocalRing (obj A (n + 1)) := by
  infer_instance

-- instance (n) : isArtinResidueAlg (.of Λ (obj (.of _ (proLimit A)) (n + 1))) := sorry

-- example : ProArtinResidueAlg Λ :=
--   .of' _ (.of _ (proLimit C.obj))
