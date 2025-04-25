import Mathlib.DeformationTheory.ProCategory
import Mathlib.DeformationTheory.HasPullbacks
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.RingTheory.Ideal.Cotangent

set_option linter.style.header false
-- set_option profiler true

universe u v w

open CategoryTheory IsLocalRing Deformation Function Limits

variable {Λ : Type u} [CommRing Λ] -- [IsNoetherianRing Λ]

section cotangentSpace

variable [IsLocalRing Λ] (X : Type v) [CommRing X] [Algebra Λ X] [IsLocalRing X]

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

variable {X} {Y : Type v} [CommRing Y] [Algebra Λ Y] [IsLocalRing Y]
  (f : X →ₐ[Λ] Y) [IsLocalHom f]

def relativeCotangentSpace.map_aux :
    (maximalIdeal X) →ₗ[Λ] (maximalIdeal Y) := by
  change (maximalIdeal X).restrictScalars Λ →ₗ[Λ] (maximalIdeal Y).restrictScalars Λ
  apply LinearMap.restrict f.toLinearMap
  aesop

omit [IsLocalRing Λ] in
@[simp]
lemma map_aux_apply (x : maximalIdeal X) : (relativeCotangentSpace.map_aux f x).1 = f x := rfl

omit [IsLocalRing Λ] in
lemma denom_map1 : (maximalIdeal X) ≤ (maximalIdeal Y).comap f := by
  intro x hx
  simp_all

omit [IsLocalRing Λ] in
lemma denom_map1' : (maximalIdeal X) ^ 2  ≤ (maximalIdeal Y ^ 2).comap f := by
  have := denom_map1 f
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
    (relativeCotangentSpace.map_aux f)
  exact fun _ h ↦ (denom_map f) h

def istorsion : Module.IsTorsionBySet Λ (relativeCotangentSpace Λ X) (maximalIdeal Λ) := by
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

def relativeCotangentSpace.map :
    relativeCotangentSpace Λ X →ₗ[ResidueField Λ] relativeCotangentSpace Λ Y where
  toFun := relativeCotangentSpace.map_aux' f
  map_add' := by simp
  map_smul' r x := by
    induction' r using Submodule.Quotient.induction_on with r
    simp [Module.IsTorsionBySet.mk_smul istorsion]

@[simp]
lemma map_apply (x : maximalIdeal X) {h} :
    relativeCotangentSpace.map f (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk (Subtype.mk (f x) h) := rfl

-- see it as a quotient of the cotangent maybe
#check IsLocalRing.CotangentSpace

end cotangentSpace

section surjectionprops

open RingHom Submodule Module

variable {A B : ArtinResAlg Λ} (p : B ⟶ A) (h : Surjective p)

structure IsSmallExtension : Prop where
  principal : IsPrincipal <| ker p.hom
  nonZero : ker p.hom ≠ 0
  small : maximalIdeal B * (ker p.hom) = 0

lemma lem : IsSmallExtension p → IsAtom (ker p.hom) := by
  rintro ⟨⟨r, hr⟩, b, c⟩
  refine isAtom_iff_le_of_ge.mpr ⟨b, fun I h1 h2 x hx ↦ ?_⟩
  simp_all only [Ideal.submodule_span_eq, zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨s, hs⟩ := hx
  subst hs
  obtain ⟨i, hi, hi'⟩ := exists_mem_ne_zero_of_ne_bot h1
  specialize h2 hi
  rw [Ideal.mem_span_singleton] at h2
  obtain ⟨si, hsi⟩ := h2
  subst hsi
  have : IsUnit si := by
    rw [← @IsLocalRing.not_mem_maximalIdeal]
    intro h
    rw [mul_comm] at hi'
    apply hi'
    have : si * r ∈ maximalIdeal ↑B.obj * Ideal.span {r} := by
      apply Ideal.mul_mem_mul h
      exact Ideal.mem_span_singleton_self r
    rwa [c] at this
  have : r * s = (r * si) * (this.unit⁻¹ * s) := by field_simp; ring
  rw [this]
  exact Ideal.IsTwoSided.mul_mem_of_left _ hi

lemma lem' : IsAtom (ker p.hom) → IsSmallExtension p := by
  intro h
  constructor
  · obtain ⟨r, hr, hr'⟩ := exists_mem_ne_zero_of_ne_bot h.1
    refine ⟨r, Eq.symm ?_⟩
    rw [← IsAtom.le_iff_eq h]
    · exact (span_singleton_le_iff_mem r (ker (LocalAlg.Hom.hom p))).mpr hr
    · simp_all
  · exact h.1
  · apply h.2
    by_contra hc
    simp only [lt_iff_le_and_ne, Ideal.mul_le_left, ne_eq, true_and, not_not] at hc
    have (n) : maximalIdeal ↑B.obj ^ n * ker (LocalAlg.Hom.hom p) = ker (LocalAlg.Hom.hom p) := by
      induction n
      · simp
      · rwa [pow_add, pow_one, mul_assoc, hc]
    have ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R:=B)
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ top_ne_bot.symm] at hn
    specialize this n
    apply h.1
    symm
    simpa [hn] using this

/-- A morphism is a small extension if and only if its kernel is a minimal nonzero ideal. -/
lemma isSmallExtension_iff : IsSmallExtension p ↔ IsAtom (ker p.hom) := ⟨lem p, lem' p⟩

/-- A surjective morphism is a small extension if and only if it reduces length by `1`. -/
lemma isSmallExtension_iff_length [IsLocalRing Λ] (h : Surjective p) :
    IsSmallExtension p ↔ Module.length Λ B = Module.length Λ A + 1 := by
  rw [isSmallExtension_iff, ←  isSimpleModule_iff_isAtom, ← Module.length_eq_one_iff, length_eq Λ]
  have : Module.length Λ B = Module.length Λ (ker (LocalAlg.Hom.hom p)) + Module.length Λ A := by
    rw [add_comm]
    exact length_eq_add_of_surjective p.hom.toLinearMap h
  rw [this, add_comm]
  have : Module.length Λ ↑A.obj ≠ ⊤ := Module.length_ne_top
  rw [(ENat.add_right_injective_of_ne_top this).eq_iff]

-- maybe replace Bijective with Iso
-- this should be true if we swap q₁ and q₂ in ih but idk how to prove it nicely
/-- If a property is true for isomorphisms and stable by composing on the (categorical) left
by small extensions, then it is true for any surjective morphism. -/
@[elab_as_elim]
theorem smallext_induction [IsLocalRing Λ] {C : ∀ {A₁ A₂ : ArtinResAlg Λ}, (A₁ ⟶ A₂) → Prop}
    (p : B ⟶ A) (h : Surjective p)
    (h0 : ∀ {A₁ A₂ : ArtinResAlg Λ} (q : A₁ ⟶ A₂), Bijective q → C q)
    (ih : ∀ {A₁ A₂ A₃ : ArtinResAlg Λ} (q₁ : A₁ ⟶ A₂) (q₂ : A₂ ⟶ A₃),
      Surjective q₁ → IsSmallExtension q₁ → Surjective q₂ → C q₂ → C (q₁ ≫ q₂)) : C p := by
  nontriviality B.obj
  nontriviality A.obj
  generalize hn : length Λ B = n
  induction' n using ENat.nat_induction with n ihn generalizing A B
  · exfalso
    rw [length_eq_zero_iff] at hn
    exact false_of_nontrivial_of_subsingleton ↑B.obj
  · by_cases hk : ker p.hom = ⊥
    · apply h0
      rw [← injective_iff_ker_eq_bot] at hk
      exact ⟨hk, h⟩
    · have ⟨N, ⟨eq, ne⟩, min⟩ := wellFounded_lt.has_min {N | N ≤ ker p.hom ∧ N ≠ ⊥}
        ⟨_, le_refl _, hk⟩
      have nontriv : Nontrivial (B ⧸ N) := by
        apply Ideal.Quotient.nontrivial
        apply ne_top_of_le_ne_top _ eq
        exact ker_ne_top (LocalAlg.Hom.hom p)
      have : IsLocalHom (Ideal.Quotient.mkₐ Λ N).toRingHom := by
        change IsLocalHom (algebraMap B (B ⧸ N))
        infer_instance
      have surj_mk := Ideal.Quotient.mkₐ_surjective Λ N
      set q₁ : B ⟶ ArtinResAlg.of Λ (B ⧸ N) := (LocalAlg.ofHom (Ideal.Quotient.mkₐ Λ N))
      have hq₁ : IsSmallExtension (Λ:=Λ) (A:=.of Λ (B ⧸ N)) q₁ := by
        have : (ker (LocalAlg.Hom.hom q₁)) = N := Ideal.Quotient.mkₐ_ker Λ N
        rw [isSmallExtension_iff, this]
        refine ⟨ne, ?_⟩
        intro b hb
        by_contra hc
        exact min b ⟨le_trans hb.le eq, hc⟩ hb
      have lift_cond : ∀ a ∈ N, (LocalAlg.Hom.hom p) a = 0 := (fun _ ha ↦ eq ha)
      have : IsLocalHom (Ideal.Quotient.liftₐ N p.hom lift_cond).toRingHom := by
        rw [Ideal.Quotient.liftₐ]
        infer_instance
      set q₂ : ArtinResAlg.of Λ (B ⧸ N) ⟶ A :=
        (LocalAlg.ofHom (Ideal.Quotient.liftₐ N p.hom lift_cond))
      have surj_lift := Ideal.Quotient.lift_surjective_of_surjective N lift_cond h
      change C (q₁ ≫ q₂)
      apply ih _ _ surj_mk hq₁ surj_lift
      apply ihn _ surj_lift ‹_› ‹_›
      rw [(isSmallExtension_iff_length q₁ surj_mk).mp hq₁] at hn
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hn
  · exfalso
    exact Module.length_ne_top hn

def IsEssential : Prop :=
  ∀ (C : ArtinResAlg Λ) (q : C ⟶ B), Surjective (q ≫ p) → Surjective q

end surjectionprops

/-- functor sending `ArtinResidueAlg Λ` to `Hom(R, A)` -/
def hR (R : ProArtinResAlg Λ) : ArtinResAlg Λ ⥤ Type _ :=
  inclusionFunctor ⋙ CategoryTheory.Prod.sectR (Opposite.op R) _ ⋙ CategoryTheory.Functor.hom _

variable (F : ArtinResAlg Λ ⥤ Type u)

/-- a couple is a pair `(A, a)` with `a : F A` -/
abbrev Couple := Σ A, F.obj A

structure Couple.Hom (A B : Couple F) where
   hom : A.1 ⟶ B.1
   comp : F.map hom A.2 = B.2

/-- extend a functor `F` by taking the projective limit of `(F A/m^n)` -/
def CategoryTheory.Functor.completion : ProArtinResAlg Λ ⥤ Type u :=
  let a := F
  sorry

/-- a procouple is a pair `(A, a)` with `a : Fhat A` (the projective limit of `(F A/m^n)`) -/
abbrev Procouple := Σ R, F.completion.obj R

-- TODO : define this
structure Procouple.Hom (A B : Procouple F) where
   hom : A.1 ⟶ B.1
  --  comp : F.map hom A.2 = B.2

/-- TODO : canonical isomorphism from Fhat to natural transformation `hR → F` -/
def nattrans_of {R : ProArtinResAlg Λ} (x : F.completion.obj R) : (hR R) ⟶ F where
  app := sorry
  naturality := sorry

/-- a procouple `(R, r)` for a functor `F` *pro-represents* `F` if the morphism `hR ⟶ F` induced
by `r` is an isomorphism -/
def Prorepresents (x : Procouple F) := IsIso (nattrans_of F x.2)


-- smooth
variable (G : ArtinResAlg Λ ⥤ Type u) (η : F ⟶ G)

variable {F G} in
/-- The maps involved in the definition of smooth natural transformation. -/
noncomputable abbrev smooth_def_maps {A B : ArtinResAlg Λ} (f : B ⟶ A) :
    F.obj B ⟶ pullback (η.app A) (G.map f) :=
  pullback.lift (F.map f) (η.app B) (η.naturality f)

/-- a natural transformation `F ⟹ G` is smooth if for any surjective `B ⟶ A` in `ArtinResidueAlg`
the induced morphism `F B ⟶ F A ⨯_G(A) G B` is surjective -/
def IsSmooth := ∀ (A B : ArtinResAlg Λ) (f : B ⟶ A), Surjective f → Surjective (smooth_def_maps η f)
---- TODO: enough for f small extensions

-- TODO: show surjective

variable [IsLocalRing Λ]

-- TODO: show this for any trivsqrext
instance : IsLocalAlgebra Λ (DualNumber (ResidueField Λ)) := sorry

---- temp noncomputable
noncomputable def dualNumber_in_C : ArtinResAlg Λ where
  obj := .of _ (DualNumber (ResidueField Λ))
  property := sorry

/-- the *tangent space* of a functor `F` is `F(k[ε])` where `k[ε]` is the ring of dual numbers over
the residue field `k` of `Λ` (i.e. `ε² = 0`).
If `F = h_R`, then it is `Hom(R, k[ε])`, which is the usual tangent space of `R`. -/
def tangentSpaceF := F.obj dualNumber_in_C


structure Hull where
  x : Procouple F
  prop : IsSmooth _ _ (nattrans_of F x.2) ∧
    Bijective ((nattrans_of F x.2).app dualNumber_in_C)
