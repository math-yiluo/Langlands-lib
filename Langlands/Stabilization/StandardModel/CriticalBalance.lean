import Langlands.Stabilization.StandardModel.TwistedBalance
import Langlands.Stabilization.StandardModel.FamilyTraces

/-! # Critical identities for the traces on the full compatible family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered Coefficient FibreComparison TwistedBalance

universe u i w v r

namespace CriticalBalance

variable {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)

/-- Equality of the two residual distributions away from the indicated data. -/
def Away (U : Finset E) : Prop := ∀ g : J.simple, g.val ∉ U →
  (distributions J φ M g).zeroR = (distributions J φ M g).zeroS

variable (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    (h : SigmaStatement) {V : Type v} [Group V] {D : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage D R} {p : FinitePlace F}
    (g : J.simple) (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p)

/-- The comparison at a simple datum, with rational trace and component constants
and their pointwise product with the Weyl weight. -/
def Weighted (S : Finset (X.terms hs ha).S) (c : ℚ) : Prop :=
  ∃ b k : ℚ, B.iota g.val = (b : ℂ) ∧
    Compared X hs ha h (distributions J φ M g) k ∧
    ∀ x : (X.terms hs ha).S, b * k * X.barred.iPsi h.1 (ψ.barredEquiv X.barred x) =
      if x ∈ S then c else 0

/-- The trace sum and its two specializations. The set of trace pieces `U`
can be larger or smaller than the set of surviving differences. -/
structure Identities (U : Finset J.simple) (he : Function.Surjective (J.system.member g.val)) : Prop where
  single : ∀ S c, Weighted J φ M hs ha h g X S c → ∀ Y,
    difference J φ M g.val Y = (c : ℂ) * (X.terms hs ha).signedSum S (J.system.member g.val Y)
  ordinary : ∀ c, Weighted J φ M hs ha h g X (X.terms hs ha).ell c → Away J φ M {g.val} →
    let C := X.terms hs ha
    let Q := FamilyTraces.families J (P.t φ) (P.c φ) U hs ha g.val he X
    ∀ Y, Q.spectral.lhs Y = (c : ℂ) * C.signedSum C.ell (Q.member Y)
  doubled : ∀ {V' : Type v} [Group V'] {D' : MatrixLGroup V'} {R' : Type r} [Group R']
    {ψ' : ParameterImage D' R'} {p' : FinitePlace F} (d : J.simple)
    (X' : ComponentForms ψ' (B.Y d.val).D (J.σ d.val) p')
    (levi : J.system.Test d.val → ℂ), g.val ≠ d.val →
    Weighted J φ M hs ha h g X (X.terms hs ha).ell (1 / 8) →
    Weighted J φ M hs ha h d X' Finset.univ (-1 / 8) → Away J φ M {g.val, d.val} →
    (X'.terms hs ha).Generic → Subsingleton ψ'.Components → (∀ f, X'.endo hs 1 f = levi f) →
    let C := X.terms hs ha
    let Q := FamilyTraces.families J (P.t φ) (P.c φ) U hs ha g.val he X
    let extra := fun Y => (1 / 8 : ℂ) *
      (levi (J.system.member d.val Y) - X'.op hs 1 (J.system.member d.val Y))
    ∀ Y, (Q.spectralWith extra).lhs Y = (1 / 8 : ℂ) * C.signedSum C.ell (Q.member Y)

end CriticalBalance

open CriticalBalance

/-- Reduction of the weighted differences in Arthur §5.2 and Mok §6.2. -/
def CriticalBalanceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    (h : SigmaStatement) {V : Type v} [Group V] {D : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage D R} {p : FinitePlace F}
    (g : J.simple) (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p)
    (U : Finset J.simple) (he : Function.Surjective (J.system.member g.val)),
    let Q := FamilyTraces.families J (P.t φ) (P.c φ) U hs ha g.val he X
    Balanced J φ M → (∀ Y, Q.spectral.lhs Y = ∑' e, J.traced (P.t φ) (P.c φ) e Y) →
    Identities J φ M hs ha h g X U he

end Langlands.Stabilization.StandardModel
