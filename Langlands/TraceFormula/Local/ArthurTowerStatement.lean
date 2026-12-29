import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # Three quotient measures in Arthur's descent -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula.Local

open MeasureTheory QuotientIntegration Endoscopy Endoscopy.SimultaneousTransfer

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- The quotient by `Z` in the chain `Z ≤ H ≤ K ≤ G`, with one Haar measure
on each group. Multiplication of three measurable sections gives its measure
from the three successive quotients, independently of the sections. -/
def ArthurTowerStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Z H K : Subgroup G} (zh : Z ≤ H) (hk : H ≤ K),
    IsClosed (H : Set G) → IsClosed (K : Set G) →
    ∀ {dg : Measure G} [dg.IsHaarMeasure] (m : OrbitMeasure dg Z)
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant],
    ∃ (n : OrbitMeasure dh (Z.subgroupOf H)) (r : OrbitMeasure dk (H.subgroupOf K))
      (ν : Measure (LeftQuotient K)),
      MeasurePreserving (Subgroup.subgroupOfEquivOfLe zh) n.dh m.dh ∧
      MeasurePreserving (Subgroup.subgroupOfEquivOfLe hk) r.dh dh ∧
      IsCompatible K dg dk ν ∧ SFinite n.ν ∧ SFinite r.ν ∧ SFinite ν ∧
      (∃ a : LeftQuotient (Z.subgroupOf H) → H,
        Measurable a ∧ Function.RightInverse a (leftQuotientMap _)) ∧
      (∃ b : LeftQuotient (H.subgroupOf K) → K,
        Measurable b ∧ Function.RightInverse b (leftQuotientMap _)) ∧
      (∃ c : LeftQuotient K → G,
        Measurable c ∧ Function.RightInverse c (leftQuotientMap _)) ∧
      ∀ (a : LeftQuotient (Z.subgroupOf H) → H)
        (b : LeftQuotient (H.subgroupOf K) → K) (c : LeftQuotient K → G),
        Measurable a → Function.RightInverse a (leftQuotientMap _) →
        Measurable b → Function.RightInverse b (leftQuotientMap _) →
        Measurable c → Function.RightInverse c (leftQuotientMap _) →
        MeasurePreserving (fun z => leftQuotientMap Z
          ((a z.2).val * ((b z.1.2).val * c z.1.1))) ((ν.prod r.ν).prod n.ν) m.ν

end Langlands.TraceFormula.Local
