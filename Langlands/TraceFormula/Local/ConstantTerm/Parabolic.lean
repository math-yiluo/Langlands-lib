import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral

/-! # The constant term on Schwartz–Bruhat functions -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis
open scoped NNReal ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

namespace LeviChart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y}

/-- The coordinates of `SimultaneousTransfer.ParabolicChart` attached to a twisted Levi chart
whose modulus is locally constant, with chosen Haar measures `du` on `U` and `dk` on `K`, and
with `root y = δ_P(y)^{1/2}`. -/
def parabolicChart (P : LeviChart B C) (h : IsLocallyConstant P.modulus)
    (du : Measure P.U) [du.IsHaarMeasure] (dk : Measure P.K) [dk.IsHaarMeasure] :
    ParabolicChart B C where
  ambient := P.ambient
  levi := P.leviTopological
  i := P.i
  inj a b hab := congrArg Prod.fst
    (P.levi.injective (a₁ := (a, 1)) (a₂ := (b, 1)) (by simpa using hab))
  j := P.j
  left := P.left
  right := P.right
  U := P.U
  closed := P.closed
  product := P.product
  K := P.K
  compact := P.compact
  du := du
  dk := dk
  adU := P.adU
  restrict := P.adU_apply
  root y := NNReal.sqrt (P.modulus y)
  positive y := NNReal.sqrt_pos.2 (mulEquivHaarChar_pos _)
  smooth := h.comp _
  modulus y := by
    have hc : (mulEquivHaarChar (P.adU y) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (mulEquivHaarChar_pos (P.adU y)).ne'
    have hs := mulEquivHaarChar_smul_map du (P.adU y)
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
    show du.map (P.adU y) = ((mulEquivHaarChar (P.adU y) : ℝ≥0∞))⁻¹ • du
    conv_rhs => rw [← hs]
    rw [ENNReal.smul_def (mulEquivHaarChar (P.adU y)), smul_smul,
      ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul]

end LeviChart

/-- Comparison with the Schwartz–Bruhat constant term. Let the modulus be locally constant and
let `du`, `dk` be Haar measures whose product satisfies the Iwasawa integration formula for `dg`
and `dm`. Then the chart `parabolicChart` satisfies the measure convention
`SimultaneousTransfer.ParabolicChart.Iwasawa`, and its normalized test integral
`ParabolicChart.constant` agrees with `constantTerm` on Schwartz–Bruhat functions. -/
def ConstantTermParabolicStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    (h : IsLocallyConstant P.modulus)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (du : Measure P.U) [du.IsHaarMeasure] (dk : Measure P.K) [dk.IsHaarMeasure],
    P.IsIwasawaMeasure dg dm (du.prod dk) →
      (P.parabolicChart h du dk).Iwasawa dg dm ∧
      ∀ (ω : G →* ℂˣ) (f : SchwartzBruhat X) (y : Y),
        (P.parabolicChart h du dk).constant ω f y = P.constantTerm dg dm ω f y

/-- On a twisted Levi chart with locally constant modulus and Hausdorff twisted spaces, for a
continuous character `ω`, the constant term `f ↦ f_{M,ω}` is the underlying function of a unique
linear map from Schwartz–Bruhat functions on `X` to Schwartz–Bruhat functions on `Y`. -/
def ConstantTermSchwartzStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C),
    IsLocallyConstant P.modulus →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
      (ω : G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) →
      ∃! T : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y,
        ∀ f y, T f y = P.constantTerm dg dm ω f y

end Langlands.TraceFormula.Local.ConstantTerm
