import Schlessinger.Mathlib.RingTheory.LocalRing.AlgHom.Basic

set_option linter.style.header false

/-!
this filed used to define the Category of local commutative algebras over a commutative ring
now its soon to be deleted
-/

universe v u

variable {R : Type u} [CommRing R]
variable {X : Type v} [CommRing X] [Algebra R X]

variable (R) in
@[ext]
structure LocalAlgHom (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] where
  hom' : A →ₐ[R] B
  [isLocalHom : IsLocalHom hom']

attribute [instance] LocalAlgHom.isLocalHom

instance (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (f : LocalAlgHom R A B)
    : IsLocalHom f.hom' := ⟨f.isLocalHom.map_nonunit⟩

instance (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] : FunLike (LocalAlgHom R A B) A B where
  coe f := f.hom'
  coe_injective' _ _ h := LocalAlgHom.ext (DFunLike.coe_injective h)


@[simp]
lemma LocalAlgHom.hom'_coe {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : LocalAlgHom R A B) (x : A) : f.hom' x = f x := rfl

instance (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] : AlgHomClass (LocalAlgHom R A B) R A B where
  map_mul f := f.hom'.map_mul
  map_one f := f.hom'.map_one
  map_add f := f.hom'.map_add
  map_zero f := f.hom'.map_zero
  commutes f := f.hom'.commutes

def LocalAlgHom.Simps.apply (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : LocalAlgHom R A B) : A → B := f

initialize_simps_projections LocalAlgHom (hom'_toFun → apply, -hom')

instance (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (f : LocalAlgHom R A B)
    : IsLocalHom f := ⟨f.isLocalHom.map_nonunit⟩

def LocalAlgHom.of {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) [IsLocalHom f] : LocalAlgHom R A B := ⟨f⟩

@[simp]
lemma LocalAlgHom.coe_of {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) [IsLocalHom f] : ⇑(LocalAlgHom.of f) = f := rfl

-- @[simp]
lemma LocalAlgHom.coe_of' {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) [IsLocalHom f] : (LocalAlgHom.of f) = f := rfl

@[simp]
lemma LocalAlgHom.of_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) [IsLocalHom f] (a : A) : LocalAlgHom.of f a = f a := rfl

variable (R) in
def LocalAlgHom.id (A : Type*) [CommRing A] [Algebra R A] : LocalAlgHom R A A :=
  ⟨AlgHom.id _ _⟩

@[simp, norm_cast]
theorem LocalAlgHom.coe_id (A : Type*) [CommRing A] [Algebra R A] : ⇑(LocalAlgHom.id R A) = _root_.id :=
  rfl

@[simp]
lemma LocalAlgHom.id_apply {A : Type*} [CommRing A] [Algebra R A] (a : A) :
    LocalAlgHom.id R A a = a := rfl

def LocalAlgHom.comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (g : LocalAlgHom R B C) (f : LocalAlgHom R A B) :
    LocalAlgHom R A C := ⟨g.hom'.comp f.hom'⟩

lemma LocalAlgHom.of_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (g : AlgHom R B C) [IsLocalHom g] (f : AlgHom R A B) [IsLocalHom f] :
  (LocalAlgHom.of (g.comp f)) = (LocalAlgHom.of g).comp (LocalAlgHom.of f) := rfl

@[simp]
theorem LocalAlgHom.coe_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (φ₁ : LocalAlgHom R B C) (φ₂ : LocalAlgHom R A B) :
    (φ₁.comp φ₂ : A →ₐ[R] C) = (φ₁ : B →ₐ[R] C).comp (φ₂ : A →ₐ[R] B) := rfl

@[simp]
theorem LocalAlgHom.comp_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (φ₁ : LocalAlgHom R B C) (φ₂ : LocalAlgHom R A B) (x : A) :
    (φ₁.comp φ₂) x = φ₁ (φ₂ x) := rfl

@[simp]
lemma LocalAlgHom.comp_hom' {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (f : LocalAlgHom R A B) (g : LocalAlgHom R B C) :
    (g.comp f).hom' = g.hom'.comp f.hom' := rfl

@[simp]
lemma LocalAlgHom.of_coe {X Y : Type v} [CommRing X] [Algebra R X] [CommRing Y] [Algebra R Y]
    (f : LocalAlgHom R X Y) : LocalAlgHom.of ↑f = f := rfl
