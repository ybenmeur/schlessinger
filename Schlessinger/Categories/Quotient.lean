import Schlessinger.Categories.ProArtinResAlg

universe u

open CategoryTheory Function Limits IsLocalRing  Deformation

variable (Λ X : Type u) [CommRing Λ] [CommRing X] [Algebra Λ X] [IsLocalRing X]
  [IsNoetherianRing X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)]

variable {Λ}

instance (n) : Nontrivial (X ⧸ (prolimit.denom X (n + 1))) := by
  rw [prolimit.denom]
  apply Submodule.Quotient.nontrivial_of_lt_top
  simp [pow_add]
  apply lt_of_le_of_lt
  apply Ideal.mul_le_left
  rw [lt_top_iff_ne_top]
  apply Ideal.IsMaximal.ne_top
  exact maximalIdeal.isMaximal X

lemma comap_maxideal_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) [IsLocalHom f] :
    Ideal.comap f (maximalIdeal S) = maximalIdeal R := by
  apply ((local_hom_TFAE (f : R →+* S)).out 0 4).mp
  infer_instance

lemma map_maxideal_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (h : Function.Surjective f)
    [IsLocalHom f] : maximalIdeal S = Ideal.map f (maximalIdeal R) := by
  rw [← comap_maxideal_general f, Ideal.map_comap_of_surjective _ h]

lemma comap_maxideal_pow_le_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) [IsLocalHom f] (n : ℕ) :
    (maximalIdeal R) ^ n ≤ ((maximalIdeal S) ^ n).comap f := by
  apply le_trans _ (Ideal.le_comap_pow f n)
  apply pow_left_mono
  rw [comap_maxideal_general]

lemma map_maxideal_pow_general {R S F : Type*} [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (h : Function.Surjective f)
    [IsLocalHom f] (n : ℕ) : maximalIdeal S ^ n = Ideal.map f (maximalIdeal R ^ n) := by
  rw [map_maxideal_general f h, Ideal.map_pow]

variable {X} in
class QuotInC (J : Ideal X) where
  lt_top : J < ⊤
  maxideal_le' : ∃ n, maximalIdeal X ^ n ≤ J

instance (J : Ideal X) [QuotInC J] : Nontrivial (X ⧸ J) :=
  Submodule.Quotient.nontrivial_of_lt_top _ QuotInC.lt_top

structure QuotCIdeal where
  ideal : Ideal X
  [quotinc : QuotInC ideal]

attribute [instance] QuotCIdeal.quotinc

variable {X} in
omit [IsNoetherianRing X] in
lemma QuotInC.maxideal_le (J : Ideal X) [QuotInC J] : ∃ n, maximalIdeal X ^ n ≤ J :=
  QuotInC.maxideal_le'

variable {X} in
instance is_artinian_of_exists (J : Ideal X) [QuotInC J] : IsArtinianRing (X ⧸ J) := by
  apply isArtinian_of_noetherian_nilpotent
  obtain ⟨n, hn⟩ := QuotInC.maxideal_le J
  use n
  rw [← bot_eq_zero, eq_bot_iff]
  rw [map_maxideal_pow_general (Ideal.Quotient.mk J) (Ideal.Quotient.mk_surjective),
    ← (Ideal.map_mk_eq_bot_of_le (le_refl _))]
  apply Ideal.map_mono hn

omit [IsNoetherianRing X] in
variable {X} in
lemma QuotInC.of_nontrivial (J : Ideal X) [Nontrivial (X ⧸ J)]
    (h : ∃ n, maximalIdeal X ^ n ≤ J) : QuotInC J where
  lt_top := (IsResidueAlgebra.Ideal.neq_top_of_nontrivial_quotient _).lt_top
  maxideal_le' := h

instance {R : Type*} [CommRing R] [IsLocalRing R] (n) : Nontrivial (R ⧸ maximalIdeal R ^ (n + 1)) := by
  apply Submodule.Quotient.nontrivial_of_lt_top
  apply lt_of_le_of_lt (Ideal.pow_le_self (by omega))
  apply (maximalIdeal.isMaximal _).ne_top.lt_top

instance {R : Type*} [CommRing R] [IsLocalRing R] (n) : QuotInC (maximalIdeal R ^ (n + 1)) :=
  .of_nontrivial _ ⟨n + 1, le_rfl⟩

instance (n) : QuotInC (prolimit.denom X (n + 1)) :=
  QuotInC.of_nontrivial _ (by use (n + 1); simp [prolimit.denom])

-- variable (Λ) in
-- /-- note: since we are in a category of local rings, `quotient_in_C Λ X n`
-- is defined to be `$X ⧸ (𝔪 X) ^ (n + 1)` -/
-- abbrev quotient_in_C (n : ℕ) : ArtinResAlg Λ := .of Λ (X ⧸ (prolimit.denom X (n + 1)))

variable (Λ) {X} in
/-- `X ⧸ J` as an `ArtinResAlg` -/
abbrev quot_C (J : Ideal X) [QuotInC J] : ArtinResAlg Λ := .of Λ (X ⧸ J)

variable (Λ) in
/-- note: since we are in a category of local rings, `quotient_in_C Λ X n`
is defined to be `$X ⧸ (𝔪 X) ^ (n + 1)` -/
abbrev quotient_in_C (n : ℕ) : ArtinResAlg Λ := quot_C Λ (maximalIdeal X ^ (n + 1))

-- @[simp]
-- noncomputable def transitionmap {n m} (hmn : m ≤ n) :
--     X ⧸ (prolimit.denom X n) →ₐ[X] X ⧸ (prolimit.denom X m) :=
--   AdicCompletion.transitionMapₐ (maximalIdeal X) hmn

@[simp]
noncomputable def transitionmap {n m : ℕ} (hmn : m ≤ n) :
    X ⧸ (maximalIdeal X ^ n.succ) →ₐ[X] X ⧸ (maximalIdeal X ^ m.succ) :=
  Ideal.Quotient.factorₐ X (by sorry) -- hmn

variable {X} in
@[simp]
noncomputable def transitionmap' {I J : Ideal X} (h : I ≤ J) :
    X ⧸ I →ₐ[X] X ⧸ J := Ideal.Quotient.factorₐ X h

-- variable (Λ) in
-- noncomputable def transitionmap_lambda {n m} (hmn : m ≤ n) :
--     X ⧸ (prolimit.denom X n) →ₐ[Λ] X ⧸ (prolimit.denom X m) :=
--   (transitionmap X hmn).restrictScalars Λ

variable (Λ) in
noncomputable def transitionmap_lambda {n m : ℕ} (hmn : m ≤ n) :
    X ⧸ (maximalIdeal X ^ n.succ) →ₐ[Λ] X ⧸ (maximalIdeal X ^ m.succ) :=
  (transitionmap X hmn).restrictScalars Λ

variable (Λ) {X} in
noncomputable def transitionmap'_lambda {I J : Ideal X} (h : I ≤ J) :
    X ⧸ I →ₐ[Λ] X ⧸ J := (transitionmap' h).restrictScalars Λ

instance {n m} (hmn : m ≤ n) : IsLocalHom (transitionmap_lambda Λ X (Nat.succ_le_succ hmn)) := by
  refine AlgHom.isLocalHom_of_isLocalHom_toRingHom (h := ?_)
  apply IsLocalHom.of_surjective
  apply Submodule.factor_surjective
  apply Submodule.smul_mono_left
  apply Ideal.pow_le_pow_right
  exact Nat.succ_le_succ hmn

instance {I J : Ideal X} [QuotInC I] [QuotInC J] (h : I ≤ J) :
    IsLocalHom (transitionmap'_lambda Λ h) := by
  refine AlgHom.isLocalHom_of_isLocalHom_toRingHom (h := ?_)
  apply IsLocalHom.of_surjective
  apply Submodule.factor_surjective h

variable (Λ) in
@[simps!]
noncomputable def transitionmap_in_C {n m} (hmn : m ≤ n) :
    (quotient_in_C Λ X n) ⟶ (quotient_in_C Λ X m) :=
  ArtinResAlg.ofHom (transitionmap_lambda Λ X hmn)

variable (Λ) {X} in
@[simps!]
noncomputable def transitionmap_C {I J : Ideal X} [QuotInC I] [QuotInC J] (h : I ≤ J) :
    (quot_C Λ I) ⟶ (quot_C Λ J) :=
  ArtinResAlg.ofHom (transitionmap'_lambda Λ h)

-- @[simp]
-- lemma transitionmap_C_apply {I J : Ideal X} [QuotInC I] [QuotInC J] (h : I ≤ J) (x) :
--     (transitionmap_C Λ h).hom x = Ideal.Quotient.factorₐ X h x := rfl

@[simp]
lemma transitionmap_C_self (X : Type u) [CommRing X] [Algebra Λ X] [IsLocalRing X]
    [IsNoetherianRing X] [IsResidueAlgebra Λ X] [IsLocalHom (algebraMap Λ X)] {I : Ideal X}
    [QuotInC I] : transitionmap_C Λ (le_refl I) = 𝟙 _ := by ext; simp

lemma transitionmap_in_C_comp {n m l} (hlm : l ≤ m) (hmn : m ≤ n) :
    transitionmap_in_C Λ X hmn ≫ transitionmap_in_C Λ X hlm =
    transitionmap_in_C Λ X (hlm.trans hmn) := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  rfl

lemma transitionmap_C_comp {I J K: Ideal X} [QuotInC I] [QuotInC J] [QuotInC K]
    (hij : I ≤ J) (hjk : J ≤ K) :
    transitionmap_C Λ hij ≫ transitionmap_C Λ hjk =
    transitionmap_C Λ (hij.trans hjk) := by
  ext x
  refine Submodule.Quotient.induction_on _ x fun x ↦ ?_
  rfl

variable (Y : Type u) [CommRing Y] [Algebra Λ Y] [IsLocalRing Y]
variable [IsNoetherianRing Y] [IsResidueAlgebra Λ Y] [IsLocalHom (algebraMap Λ Y)]

variable {X Y}

def prolimit_map_in_C (f : X →ₐ[Λ] Y) [IsLocalHom f] (n) :
    quotient_in_C Λ X n ⟶ quotient_in_C Λ Y n :=
  ArtinResAlg.ofHom (Ideal.quotientMapₐ _ f sorry)

lemma prolimit_map_in_C_commute (f : X →ₐ[Λ] Y) [IsLocalHom f] {n m} (hmn : m ≤ n) :
    prolimit_map_in_C f n ≫ transitionmap_in_C _ _ hmn =
    transitionmap_in_C _ _ hmn ≫ prolimit_map_in_C f m := by
  ext x
  induction x using Submodule.Quotient.induction_on
  simp
  rfl


variable [IsLocalRing Λ]

variable (Λ) in
def quot_C_iso_of_eq {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] {J K : Ideal R} [QuotInC J] [QuotInC K] (h : J = K) :
    quot_C Λ J ≅ quot_C Λ K := ArtinResAlg.ofEquiv (Ideal.quotientEquivAlgOfEq Λ h)

variable (Λ) in
@[simp]
lemma quot_C_iso_of_eq_comp_transition {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] {J K L: Ideal R} [QuotInC J] [QuotInC K] [QuotInC L] (h : J = K)
    (le : L ≤ J) :
    (transitionmap_C Λ le) ≫ (quot_C_iso_of_eq Λ h).hom = transitionmap_C Λ (h ▸ le) := by
  ext x
  refine Submodule.Quotient.induction_on _ x ?_
  simp [quot_C_iso_of_eq]

variable (Λ) in
@[simp]
lemma transition_comp_quot_C_iso_of_eq {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra Λ R]
    [IsResidueAlgebra Λ R] {J K L: Ideal R} [QuotInC J] [QuotInC K] [QuotInC L] (h : J = K)
    (le : K ≤ L) :
    (quot_C_iso_of_eq Λ h).hom ≫ (transitionmap_C Λ le) = transitionmap_C Λ (h ▸ le) := by
  ext x
  refine Submodule.Quotient.induction_on _ x ?_
  simp [quot_C_iso_of_eq]


open RingHom

variable {B : ArtinResAlg Λ}

instance quotInC_ker_to_artin {C : ProArtinResAlg Λ} (q : C ⟶ inclusionFunctor.obj B) : QuotInC (ker q.hom) where
  lt_top := (ker_ne_top _).lt_top
  maxideal_le' := maxideal_pow_le_ker_of_artinian q.hom

def proartin_quot_mk {C : ProArtinResAlg Λ} (I : Ideal C) [QuotInC I] :
    C ⟶ inclusionFunctor.obj (quot_C Λ I) :=
  ProArtinResAlg.ofHom (Ideal.Quotient.mkₐ Λ I)

omit [IsLocalRing Λ] in
lemma proartin_quot_mk_surjective {C : ProArtinResAlg Λ} (I : Ideal C) [QuotInC I] :
    Surjective (proartin_quot_mk I).hom := Ideal.Quotient.mkₐ_surjective _ _

def proartin_to_artin_fac {C : ProArtinResAlg Λ} (q : C ⟶ inclusionFunctor.obj B) :
    quot_C Λ (ker q.hom) ⟶ B := ArtinResAlg.ofHom <| Ideal.kerLiftAlg q.hom

omit [IsLocalRing Λ] in
lemma proartin_to_artin_fac_comp {C : ProArtinResAlg Λ} (q : C ⟶ inclusionFunctor.obj B) :
    proartin_quot_mk _ ≫ inclusionFunctor.map (proartin_to_artin_fac q) = q := by
  ext
  simp [proartin_quot_mk, proartin_to_artin_fac]
