import Langlands.Stabilization.StandardModel.EllipticFamilies
import Langlands.Stabilization.StandardModel.RankOne

/-! # The exceptional comparison on compatible families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered Coefficient FibreComparison TwistedBalance
open CriticalBalance MokComponents
open EllipticFamilies

universe u i w r k

namespace ExceptionalFamilies

/-- The weighted correction from the rank-one Weyl fibre, with the
endoscopic term first in the signed sum. -/
def correction {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (c : ℚ) (Y : Q.Fam) : ℂ := (c : ℂ) * C.signedSum Finset.univ (Q.member Y)

/-- Keep the original distributions and both constants in Arthur's expansion. -/
def Arthur (C : ComponentTerms.{0,0}) (T : Distributions C.H) (b : ℚ) : Prop :=
  ∃ A : ArthurSummed.ExceptionalPair.{0,0}, A.C = C ∧ HEq A.trR T.zeroR ∧
    HEq A.zeroS T.zeroS ∧ A.Cpsi = (b : ℝ) ∧ A.iPsi = -1 / 4

/-- Preserve the component label as well as both distributions in Mok's expansion. -/
def Mok (C : ComponentTerms.{0,0}) (T : Distributions C.H) {I : Type} [Fintype I]
    (odd : I → Bool) (loc : Components odd ≃* C.S) : Prop :=
  ∃ A : MokSummed.ExceptionalPair.{0,0} odd,
    (⟨A.C, A.loc⟩ : Σ D : ComponentTerms.{0,0}, Components odd ≃* D.S) = ⟨C, loc⟩ ∧
      HEq A.trR T.zeroR ∧ HEq A.zeroS T.zeroS

end ExceptionalFamilies

open ExceptionalFamilies

/-- Vanishing by separation of the positive character expansion of the
augmented family, followed by the two exceptional pair constructions. -/
def ExceptionalFamiliesStatement : Prop :=
  RankOneStatement.{w,r} → PositiveCharacters.BlockVanishing.{k,i} →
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
    ClassicalComparison J φ M hs ha h g D X → RankOneBlock X.barred.group →
    ∀ (U : Finset J.simple) (he : Function.Surjective (J.system.member g.val)),
      g ∈ U → Identities J φ M hs ha h g X U he → Away J φ M {g.val} →
      let Q := FamilyTraces.families J (P.t φ) (P.c φ) U hs ha g.val he X
      let b := classicalConstant (outerStabilizer (J.datum g.val) ψ) ψ.Components
      let c := arthurCoefficient D * b / 4
      let T := distributions J φ M g
      let S := Q.spectralWith (correction Q c)
      ∀ H : J.system.Expansion.{w,i,0,0,0,i,i,k,0} S,
        (∀ Y, H.families Y = Y) → H.Presents →
        (∀ Y, (Function.support fun l => H.term l Y).Finite) →
        (∀ l, ∃ R : PositiveCharacters.OrbitBlock (Place F) H.character H.c, l ∈ R.indices) →
        (∀ Y, S.lhs Y = 0) ∧ (∀ l, H.c l = 0) ∧
        (∀ f, T.zeroR f = 0 ∧ T.zeroS f = 0) ∧ Arthur (X.terms hs ha) T b ∧
        (Subsingleton (J.datum g.val).Out → (X.terms hs ha).Generic →
          ∀ {I : Type} [Fintype I] (odd : I → Bool) (loc : Components odd ≃* ψ.Components),
            Mok (X.terms hs ha) T odd loc)

end Langlands.Stabilization.StandardModel
