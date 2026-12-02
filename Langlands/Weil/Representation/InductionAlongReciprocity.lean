import Langlands.WeilDeligne.InductionAlong

/-!
# Frobenius reciprocity for induction along an injective homomorphism

For an injective homomorphism `ι : H →* G` with finite-index range, the induced representation
`induceAlong ι hι A` is Mathlib's coinduction on the range: its elements are functions
`f : G → A` with `f (ι h * x) = h • f x`, on which `G` acts by right translation. Evaluation at
the identity is an `H`-equivariant map `induceAlongEval : (restrictFunctor ι).obj (induceAlong ι hι A) ⟶ A`,
and every `H`-equivariant map `ψ : restrict ι V ⟶ A` lifts uniquely to a `G`-equivariant map
`induceAlongLift ψ : V ⟶ induceAlong ι hι A`, `v ↦ (x ↦ ψ (x • v))`, with
`restrict ι (induceAlongLift ψ) ≫ induceAlongEval = ψ`
(Serre, *Linear Representations of Finite Groups*, §7.2, for the induced representation).
-/

noncomputable section

universe uK uG uH uV

open CategoryTheory

namespace Langlands.FiniteRepresentation

open InductionAlong

variable {K : Type uK} {G : Type uG} {H : Type uH} [Field K] [Group G] [Group H]
  (ι : H →* G) (hι : Function.Injective ι) [ι.range.FiniteIndex]

/-- An element of the induced representation, as a function on `G`. -/
abbrev induceAlongFun {A : FiniteRepresentation.{uK, uH, max uG uV} K H}
    (f : induceAlong ι hι A) : G → A :=
  (f : Representation.coindV ι.range.subtype
    (restrict (rangeInverse ι hι) A).representation).val

/-- Equivariance of the functions of the induced representation. -/
theorem induceAlongFun_mul {A : FiniteRepresentation.{uK, uH, max uG uV} K H}
    (f : induceAlong ι hι A) (h : H) (x : G) :
    induceAlongFun ι hι f (ι h * x) = A.representation h (induceAlongFun ι hι f x) := by
  have hf := (f : Representation.coindV ι.range.subtype
    (restrict (rangeInverse ι hι) A).representation).property (⟨ι h, h, rfl⟩ : ι.range) x
  change _ = A.representation (rangeInverse ι hι ⟨ι h, h, rfl⟩) _ at hf
  rw [rangeInverse_apply] at hf
  exact hf

/-- The action on the induced representation is right translation. -/
theorem induceAlongFun_representation {A : FiniteRepresentation.{uK, uH, max uG uV} K H}
    (f : induceAlong ι hι A) (g x : G) :
    induceAlongFun ι hι ((induceAlong ι hι A).representation g f) x =
      induceAlongFun ι hι f (x * g) :=
  rfl

/-- Two elements of the induced representation with the same function are equal. -/
theorem induceAlongFun_injective {A : FiniteRepresentation.{uK, uH, max uG uV} K H}
    {f f' : induceAlong ι hι A} (h : induceAlongFun ι hι f = induceAlongFun ι hι f') :
    f = f' :=
  Subtype.ext h

/-- Evaluation at the identity is equivariant. -/
theorem induceAlongFun_one_mul {A : FiniteRepresentation.{uK, uH, max uG uV} K H}
    (f : induceAlong ι hι A) (h : H) :
    induceAlongFun ι hι f (1 * ι h) = A.representation h (induceAlongFun ι hι f 1) := by
  rw [one_mul, ← mul_one (ι h), induceAlongFun_mul]

/-- Evaluation at the identity, as a linear map. -/
def induceAlongEvalLinear (A : FiniteRepresentation.{uK, uH, max uG uV} K H) :
    induceAlong ι hι A →ₗ[K] A where
  toFun f := induceAlongFun ι hι f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Evaluation at the identity**, an `H`-equivariant map from the restriction of the induced
representation to `A`. -/
def induceAlongEval (A : FiniteRepresentation.{uK, uH, max uG uV} K H) :
    (restrictFunctor ι).obj (induceAlong ι hι A) ⟶ A :=
  (homEquiv _ _).symm
    { induceAlongEvalLinear ι hι A with
      isIntertwining' := fun h => LinearMap.ext fun f =>
        induceAlongFun_one_mul ι hι (A := A) f h }

theorem induceAlongEval_apply (A : FiniteRepresentation.{uK, uH, max uG uV} K H)
    (f : induceAlong ι hι A) :
    (homEquiv _ _ (induceAlongEval ι hι A)).toLinearMap f = induceAlongFun ι hι f 1 :=
  rfl

variable {ι hι}

/-- The linear map underlying the lift of an `H`-equivariant map. -/
def induceAlongLiftLinear {V : FiniteRepresentation.{uK, uG, max uG uV} K G}
    {A : FiniteRepresentation.{uK, uH, max uG uV} K H} (ψ : (restrictFunctor ι).obj V ⟶ A) :
    V →ₗ[K] induceAlong ι hι A :=
  LinearMap.codRestrict _
    (LinearMap.pi fun x : G => (homEquiv _ _ ψ).toLinearMap ∘ₗ V.representation x)
    fun v s x => by
      obtain ⟨_, h, rfl⟩ := s
      change (homEquiv _ _ ψ).toLinearMap (V.representation (ι h * x) v) =
        A.representation (rangeInverse ι hι ⟨ι h, h, rfl⟩)
          ((homEquiv _ _ ψ).toLinearMap (V.representation x v))
      rw [rangeInverse_apply, map_mul, Module.End.mul_apply]
      exact LinearMap.congr_fun ((homEquiv _ _ ψ).isIntertwining' h) (V.representation x v)

/-- **Frobenius reciprocity**: the `G`-equivariant lift `v ↦ (x ↦ ψ (x • v))` of an
`H`-equivariant map `ψ : restrict ι V ⟶ A`. -/
def induceAlongLift {V : FiniteRepresentation.{uK, uG, max uG uV} K G}
    {A : FiniteRepresentation.{uK, uH, max uG uV} K H} (ψ : (restrictFunctor ι).obj V ⟶ A) :
    V ⟶ induceAlong ι hι A :=
  (homEquiv _ _).symm
    { induceAlongLiftLinear ψ with
      isIntertwining' := fun g => LinearMap.ext fun v => by
        apply Subtype.ext
        funext x
        change (homEquiv _ _ ψ).toLinearMap (V.representation x (V.representation g v)) =
          (homEquiv _ _ ψ).toLinearMap (V.representation (x * g) v)
        rw [map_mul, Module.End.mul_apply] }

theorem induceAlongFun_induceAlongLift {V : FiniteRepresentation.{uK, uG, max uG uV} K G}
    {A : FiniteRepresentation.{uK, uH, max uG uV} K H} (ψ : (restrictFunctor ι).obj V ⟶ A) (v : V) (x : G) :
    induceAlongFun ι hι ((homEquiv _ _ (induceAlongLift ψ)).toLinearMap v) x =
      (homEquiv _ _ ψ).toLinearMap (V.representation x v) :=
  rfl

/-- The lift followed by evaluation at the identity is the original map. -/
theorem restrict_induceAlongLift_comp_eval {V : FiniteRepresentation.{uK, uG, max uG uV} K G}
    {A : FiniteRepresentation.{uK, uH, max uG uV} K H} (ψ : (restrictFunctor ι).obj V ⟶ A) :
    (restrictFunctor ι).map (induceAlongLift ψ) ≫ induceAlongEval ι hι A = ψ := by
  apply (homEquiv _ _).injective
  apply Representation.IntertwiningMap.ext
  have key (v : V) :
      (homEquiv _ _ ψ).toLinearMap (V.representation 1 v) = (homEquiv _ _ ψ).toLinearMap v := by
    rw [map_one, Module.End.one_apply]
  exact LinearMap.ext key

/-- **Uniqueness in Frobenius reciprocity**: two `G`-equivariant maps into the induced
representation which agree after restriction and evaluation at the identity are equal. -/
theorem induceAlong_hom_ext {V : FiniteRepresentation.{uK, uG, max uG uV} K G}
    {A : FiniteRepresentation.{uK, uH, max uG uV} K H} {χ χ' : V ⟶ induceAlong ι hι A}
    (h : (restrictFunctor ι).map χ ≫ induceAlongEval ι hι A =
      (restrictFunctor ι).map χ' ≫ induceAlongEval ι hι A) : χ = χ' := by
  have key (χ : V ⟶ induceAlong ι hι A) (v : V) (x : G) :
      induceAlongFun ι hι ((homEquiv _ _ χ).toLinearMap v) x =
        (homEquiv _ _ ((restrictFunctor ι).map χ ≫ induceAlongEval ι hι A)).toLinearMap
          (V.representation x v) := by
    change _ = induceAlongFun ι hι ((homEquiv _ _ χ).toLinearMap (V.representation x v)) 1
    have hχ := LinearMap.congr_fun ((homEquiv _ _ χ).isIntertwining' x) v
    change (homEquiv _ _ χ).toLinearMap (V.representation x v) =
      (induceAlong ι hι A).representation x ((homEquiv _ _ χ).toLinearMap v) at hχ
    rw [hχ, induceAlongFun_representation, one_mul]
  apply (homEquiv _ _).injective
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun v => ?_
  apply induceAlongFun_injective
  funext x
  rw [key, key, h]

/-- Every map into the induced representation is the lift of its restriction followed by
evaluation at the identity. -/
theorem induceAlongLift_restrict_comp_eval {V : FiniteRepresentation.{uK, uG, max uG uV} K G}
    {A : FiniteRepresentation.{uK, uH, max uG uV} K H} (χ : V ⟶ induceAlong ι hι A) :
    induceAlongLift.{uK, uG, uH, uV} (V := V) (A := A)
      ((restrictFunctor ι).map χ ≫ induceAlongEval.{uK, uG, uH, uV} ι hι A) = χ := by
  apply induceAlong_hom_ext
  exact restrict_induceAlongLift_comp_eval _

end Langlands.FiniteRepresentation
