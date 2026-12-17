import Langlands.TraceFormula.TwistedDiscrete.Basic
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace
import Langlands.Global.AdelicParabolicSpectrum
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Endoscopy.CentralPullback

/-! # Specializations of the twisted discrete trace: statements

Two sources of a twist `U` with `ρ(θ g) U = ω(g) U ρ(g)`:

* the central-quotient pullback of Mœglin–Waldspurger, vol. 2, X.5.1, pp. 1203–1204, whose
  operators `T_d(a)` satisfy `T_d(x a θ(y)) = ω(y) R(x) T_d(a) R(y)`;
* the twist `φ ↦ φ ∘ θ⁻¹` on `L²` of the canonical automorphic quotient, together with the
  integrated operators `R(f) = ∫ f(g) R(g) dg` and the actual discrete spectrum.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.RationalPullback.Central

namespace Langlands.TraceFormula.TwistedDiscrete

universe u

/-- **The central-quotient pullback is a twist.** For unitary operators `R` and `T` realizing
the action of Mœglin–Waldspurger X.5.1 on a central-quotient section, `R` satisfies the
action laws, every `T_d(a)` equals `R(a) T_d(1)`, and `U = T_d(1)` satisfies
`R(θ y) U = ω(y) U R(y)`. -/
def CentralPullbackTwistStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Subgroup G} (D : Datum Γ A) [MeasurableSpace (LeftQuotient Γ)]
    [BorelSpace (LeftQuotient Γ)] {Q : Type u} [MeasurableSpace Q]
    {π : LeftQuotient Γ → Q} (S : Section A π) (ν : Measure Q),
    Continuous D.ω → Measurable π → MeasurableSection D S → Invariant D S ν →
    ∀ R T, Realizes D S ν R T →
      ∃ (h1 : ∀ v, R 1 v = v) (hmul : ∀ x y v, R (x * y) v = R x (R y v)),
        (∀ (d : Γ) (a : G) v, T d a v = R a (T d 1 v)) ∧
        ∀ d : Γ, TwistCovariant (representationOfUnitaryFamily R h1 hmul) D.θ.toMulEquiv D.ω
          (T d 1)

/-- **The canonical automorphic quotient.** The twist `I_θ` on `L²` of the canonical quotient
is covariant for the right regular representation with `ω = 1`, and every integrated
operator `R(f)` lies in the bicommutant. If `R(f)` has finite rank on the discrete spectrum,
then the compression of the twisted operator `R(f) I_θ` to the discrete spectrum is trace
class, its trace is the sum over the isotypic parts fixed by the twist of the traces of its
compressions, and `R(f)` vanishes on all but finitely many isotypic parts. -/
def CanonicalTwistStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
    (hN : ∀ x : AdelicGroupPoints F G, θ x ∈ normOneSubgroup F G ↔ x ∈ normOneSubgroup F G)
    (hC : ∀ x : AdelicGroupPoints F G,
      θ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)
    (hR : ∀ x : normOneSubgroup F G,
      subgroupAutomorphism (normOneSubgroup F G) θ hN x ∈ rationalNormOneSubgroup F G ↔
        x ∈ rationalNormOneSubgroup F G)
    (hθν : MeasurePreserving
      (quotientAutomorphism (rationalNormOneSubgroup F G)
        (subgroupAutomorphism (normOneSubgroup F G) θ hN) hR).symm
      (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G)),
    TwistCovariant (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) θ.toMulEquiv 1
        (canonicalTwistIsometry F G hG θ hN hC hR hθν) ∧
    ∀ (f : AdelicGroupPoints F G → ℂ)
      (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))),
      IsInBicommutant (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (canonicalIntegratedAction F G hG f hf) ∧
      (FiniteDimensional ℂ (LinearMap.range (canonicalIntegratedAction F G hG f hf ∘L
          (discretePart (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)).subtypeL
          ).toLinearMap) →
        IsTraceClass (summandCompression
            (discretePart (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG))
            (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf)) ∧
        HasSum (fun E : {E : isotypicParts
              (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
              (norm_canonicalL2RightAction hG) //
              twistImage (canonicalTwistIsometry F G hG θ hN hC hR hθν) E.1 = E.1} =>
            operatorTrace (summandCompression (E.1 : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))
              (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf)))
          (operatorTrace (summandCompression
            (discretePart (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG))
            (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hf))) ∧
        {E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
            (norm_canonicalL2RightAction hG) |
          ∃ x ∈ (E.1 : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
            canonicalIntegratedAction F G hG f hf x ≠ 0}.Finite)

/-- **The identity twist on the canonical quotient.** For `θ = id`, the twist `I_θ` on `L²`
of the canonical quotient is the identity. -/
def CanonicalIdentityTwistStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (hN : ∀ x : AdelicGroupPoints F G,
      ContinuousMulEquiv.refl (AdelicGroupPoints F G) x ∈ normOneSubgroup F G ↔
        x ∈ normOneSubgroup F G)
    (hC : ∀ x : AdelicGroupPoints F G,
      ContinuousMulEquiv.refl (AdelicGroupPoints F G) x ∈ canonicalRationalSubgroup F G ↔
        x ∈ canonicalRationalSubgroup F G)
    (hR : ∀ x : normOneSubgroup F G,
      subgroupAutomorphism (normOneSubgroup F G) (ContinuousMulEquiv.refl _) hN x ∈
          rationalNormOneSubgroup F G ↔ x ∈ rationalNormOneSubgroup F G)
    (hθν : MeasurePreserving
      (quotientAutomorphism (rationalNormOneSubgroup F G)
        (subgroupAutomorphism (normOneSubgroup F G) (ContinuousMulEquiv.refl _) hN) hR).symm
      (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G)),
    canonicalTwistIsometry F G hG (ContinuousMulEquiv.refl _) hN hC hR hθν =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (canonicalMeasure F G))

end Langlands.TraceFormula.TwistedDiscrete
