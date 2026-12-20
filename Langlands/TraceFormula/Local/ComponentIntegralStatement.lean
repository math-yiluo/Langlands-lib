import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.Analysis.Local.NestedQuotientFiberBound

/-! # Integration over the rational components of a twisted centralizer -/

set_option autoImplicit false

open MeasureTheory

namespace Langlands.TraceFormula.Local

open Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- Sum a density over each finite fiber before integration. Character
cancellation for the unweighted orbit does not require commutation between
the full centralizer and the subgroup. -/
def ComponentIntegralStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X), B.IsTopological →
    ∀ (p : X) (H : Subgroup G) (h : H ≤ B.centralizer p),
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (m : OrbitMeasure dg H)
      (n : OrbitMeasure dg (B.centralizer p)), Nonempty (Components h m n) →
      let Z := B.centralizer p
      let k := componentIndex H Z
      (∀ φ : LeftQuotient H → ℂ, Measurable φ → Integrable φ m.ν →
        ∃ ψ : LeftQuotient Z → ℂ, Measurable ψ ∧ Integrable ψ n.ν ∧
          (∀ x : G, ψ (leftQuotientMap Z x) =
            ∑' q : LeftQuotient (H.subgroupOf Z), φ (relativeLeftQuotientMap H Z x q)) ∧
          (∫ q, φ q ∂m.ν) = ∫ q, ψ q ∂n.ν) ∧
      m.ν.map (leftQuotientProjection h) = (k : ENNReal) • n.ν ∧
      ∀ ω : G →* ℂˣ, Continuous (fun x => (ω x : ℂ)) → ∀ f : X → ℂ, Continuous f →
        (¬ Z ≤ ω.ker → orbital B p h m ω f = 0) ∧
        (k : ℂ)⁻¹ * orbital B p h m ω f = orbital B p le_rfl n ω f

end Langlands.TraceFormula.Local
