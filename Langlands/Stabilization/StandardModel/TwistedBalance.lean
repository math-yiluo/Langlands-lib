import Langlands.Stabilization.StandardModel.FibreComparison
import Langlands.Stabilization.StandardModel.TwistedSigma
import Langlands.Stabilization.Global.HeckeWeights
import Langlands.Stabilization.Global.HeckeCorollary

/-! # The twisted comparison on compatible global families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Coefficient FibreComparison

universe u i w v

namespace TwistedBalance

variable {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)

/-- Stable form at the parameter, evaluated on the symmetric test. -/
def stable (e : E) (f : J.system.Test e) : ℂ :=
  B.contribution P id C' φ e ⟨f.val, f.property.1⟩

/-- The discrete operator and the stable remainder at a simple datum. -/
def distributions (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ) (e : J.simple) :
    Distributions (J.system.Test e.val) where
  invariant f := (B.Y e.val).component (B.M e.val).T.transfer.val
    (J.invariant e (P.t φ)) (P.c φ) ⟨f.val, f.property.1⟩
  zeroR f := operatorTrace ((J.stage e).D.operator (B.M e.val).T.transfer.val (P.t φ) (P.c φ)
    ⟨f.val, f.property.1⟩)
  zeroS f := stable J φ e.val f - M e f

variable (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)

/-- Replace the stable form by its prediction only at simple data. -/
def predicted (e : E) (f : J.system.Test e) : ℂ :=
  if h : e ∈ J.simple then M ⟨e,h⟩ f else stable J φ e f

/-- The weighted stable remainder extended by zero to the full index. -/
def remainder (e : E) (Y : J.system.Fam) : ℂ :=
  B.iota e * (stable J φ e (J.system.member e Y) - predicted J φ M e (J.system.member e Y))

/-- The difference between the weighted trace and the weighted stable remainder. -/
def difference (e : E) (Y : J.system.Fam) : ℂ :=
  J.traced (P.t φ) (P.c φ) e Y - remainder J φ M e Y

/-- Grouped expansions in the single twisted fibre. The spectral remainder
has been removed by the vanishing of the ambient discrete trace. -/
structure Expansion (C : ℝ → Z.U.ClassParts Z.D) (h : SigmaStatement)
    {R : Type v} [Group R] {ψ : ParameterImage L.toMatrixLGroup R} (T : TwistedBarred L ψ) where
  weyl : WeylFibre T.group T.fibre
  reps : Finset (ComplexGL T.m)
  elliptic : EllReps T.group T.fibre reps
  op : Z.D.space → weyl.W → ℂ
  endo : Z.D.space → ComplexGL T.m → ℂ
  value : Z.D.space → ℂ
  scale : ℂ
  regular_value : ∀ f w, (weyl.action w - 1).det ≠ 0 → op f w = value f
  elliptic_value : ∀ f s, s ∈ reps → endo f s = value f
  spectral_eq : ∀ f, P.form id C φ f = scale * spectral weyl (op f)
  endoscopic_eq : ∀ (f : Z.D.space) (Y : J.system.Fam), J.system.Matches f Y.val →
    ∑ e ∈ B.support J.datum J.ell J.σ Y, B.iota e * predicted J φ M e (J.system.member e Y) =
      scale * endoscopic h.constants T.group reps (endo f)

/-- Full sum and its reduction to any finite set containing the nonzero differences. -/
structure Balanced : Prop where
  stable_sum : ∀ Y, HasSum (fun e => remainder J φ M e Y) 0
  simple : ∀ (e : J.simple) Y, difference J φ M e.val Y =
    B.iota e.val * ((distributions J φ M e).zeroR (J.system.member e.val Y) -
      (distributions J φ M e).zeroS (J.system.member e.val Y))
  other : ∀ e, e ∉ J.simple → ∀ Y, difference J φ M e Y = 0
  total : ∀ (Y : J.system.Fam) (U : Finset E), (∀ e ∉ U, difference J φ M e Y = 0) →
    HasSum (fun e => J.traced (P.t φ) (P.c φ) e Y) (∑ e ∈ U, difference J φ M e Y)

end TwistedBalance

open TwistedBalance

def TwistedBalanceStatement : Prop :=
  TwistedSigmaStatement.{w,v} → FibreComparisonStatement.{w,v} →
  ∀ (h : SigmaStatement) {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ) (C : ℝ → Z.U.ClassParts Z.D)
    {R : Type v} [Group R] (ψ : ParameterImage L.toMatrixLGroup R) (T : TwistedBarred L ψ),
    L.twist ^ 2 ∈ L.dual → (ψ.twisted L.twist).Nonempty →
    Reductive ψ.centralizer → neutral ψ.centralizer = ψ.centralizer →
    B.Specializes P id C C' → Expansion J φ M C h T → Balanced J φ M

end Langlands.Stabilization.StandardModel
