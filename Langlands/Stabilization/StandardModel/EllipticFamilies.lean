import Langlands.Stabilization.StandardModel.CriticalBalance
import Langlands.Stabilization.StandardModel.BarredWeights
import Langlands.Stabilization.StandardModel.FamilyPlace
import Langlands.Endoscopy.Tempered.ArthurSummedStatement

/-! # The elliptic pairs of compatible families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered Coefficient FibreComparison TwistedBalance
open CriticalBalance MokComponents

universe u i w r t l k

namespace EllipticFamilies

/-- Keep the spectral side and the place in addition to the global terms. -/
def Arthur {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (H : PlaceExpansion.{0,0,0,0,t,l,k} C) (q n : ℕ) (c : ℚ) : Prop :=
  ∃ A : ArthurSummed.EllipticPair.{0,0,i,i,0,0,t,l,k}, A.C = C ∧ A.q = q ∧ A.r = n ∧
    A.c = (c : ℝ) ∧ HEq A.L Q.spectral ∧ HEq A.place H

/-- Record the labelled terms as a dependent pair, retaining the chosen isomorphism. -/
def Mok {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (H : PlaceExpansion.{0,0,0,0,t,l,k} C) (q n : ℕ) (loc : Case1 q n ≃* C.S) : Prop :=
  ∃ A : MokSummed.EllipticPair.{0,0,i,i,0,0,t,l,k} q n,
    (⟨A.C, A.loc⟩ : Σ D : ComponentTerms.{0,0}, Case1 q n ≃* D.S) = ⟨C, loc⟩ ∧
    HEq A.Q Q ∧ HEq A.P H

variable {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{w,r,0})
    (h : SigmaStatement) (g : J.simple) (D : GlobalData F (J.datum g.val))
    {R : Type r} [Group R] {ψ : ParameterImage (datumLGroup (J.datum g.val)) R}
    {p : FinitePlace F} (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p)

/-- Comparison on a simple datum with the trace-formula coefficient of that
same datum and the outer stabilizer of the parameter. -/
structure ClassicalComparison : Prop where
  terms : X.Identities hs ha
  coefficient : B.iota g.val = (arthurCoefficient D : ℂ)
  compared : Compared X hs ha h (distributions J φ M g)
    (classicalConstant (outerStabilizer (J.datum g.val) ψ) ψ.Components)

/-- Weight conversion also covers the companion with full elliptic set. -/
structure Weights : Prop where
  elliptic : ∀ c, HasBarredWeight D ψ X.barred h c →
    Weighted J φ M hs ha h g X (X.terms hs ha).ell c
  full : ∀ c, HasBarredWeight D ψ X.barred h c → ψ.ellipticSet X.barred = Set.univ →
    Weighted J φ M hs ha h g X Finset.univ c
  unique : (∃! x, x ∈ ψ.ellipticSet X.barred) → ∃ x, (X.terms hs ha).ell = {x}
  labels : ∀ q n (loc : Case1 q n ≃* ψ.Components),
    ψ.ellipticSet X.barred = ↑((ell1 q n).map loc.toEquiv.toEmbedding) →
    (X.terms hs ha).ell = (ell1 q n).map loc.toEquiv.toEmbedding

end EllipticFamilies

open EllipticFamilies

/-- Realization of the elliptic pairs from a critical comparison on the actual family. -/
def EllipticFamiliesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{w,r,0})
    (h : SigmaStatement) (g : J.simple) (D : GlobalData F (J.datum g.val))
    {R : Type r} [Group R] {ψ : ParameterImage (datumLGroup (J.datum g.val)) R}
    {p : FinitePlace F} (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p),
    ClassicalComparison J φ M hs ha h g D X → Weights J φ M hs ha h g D X ∧
    ∀ (U : Finset J.simple) (he : Function.Surjective (J.system.member g.val))
      (H : PlaceExpansion.{0,0,0,0,t,l,k} (X.terms hs ha)),
      let Q := FamilyTraces.families J (P.t φ) (P.c φ) U hs ha g.val he X
      Identities J φ M hs ha h g X U he → Away J φ M {g.val} → FamilyPlace.Ready Q.spectral H →
      ∀ q n, 1 ≤ q → q ≤ n → 1 < n →
      (∀ c : ℚ, 0 < c → HasBarredWeight D ψ X.barred h c → Arthur Q H q n c) ∧
      ((∀ e, Q.iota e = 1 / 2) → HasBarredWeight D ψ X.barred h (1 / 2 ^ (q + n - tIndex q n + 1)) →
        ∀ loc : Case1 q n ≃* ψ.Components,
          ψ.ellipticSet X.barred = ↑((ell1 q n).map loc.toEquiv.toEmbedding) → Mok Q H q n loc)

end Langlands.Stabilization.StandardModel
