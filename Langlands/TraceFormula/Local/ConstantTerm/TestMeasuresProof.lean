import Langlands.TraceFormula.Local.ConstantTerm.TestMeasures
import Langlands.TraceFormula.Local.ConstantTerm.MesProof
import Langlands.TraceFormula.Local.ConstantTerm.SchwartzProof
import Langlands.TraceFormula.Local.ConstantTerm.RealContinuityProof
import Langlands.Analysis.Local.HaarLineProof

/-! # Normalized constant terms on tests tensored with Haar lines -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Langlands.Endoscopy Langlands.Analysis Langlands.HaarLine
open Langlands.Stabilization.Local.WeightedReal Langlands.HarmonicAnalysis
open scoped Manifold ContDiff TensorProduct NNReal

universe u v w z

/-- The defining seminorms of the Schwartz–Bruhat topology are closed under pullback. -/
theorem continuous_schwartz_linear {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y) :
    letI := schwartzTopology X
    letI := schwartzTopology Y
    Continuous T := by
  let := schwartzTopology X
  let := schwartzTopology Y
  have hx : WithSeminorms (fun p : Seminorm ℂ (SchwartzBruhat X) => p) := ⟨rfl⟩
  have hy : WithSeminorms (fun p : Seminorm ℂ (SchwartzBruhat Y) => p) := ⟨rfl⟩
  have := hx.isTopologicalAddGroup
  exact hy.continuous_of_continuous_comp T fun p => hx.continuous_seminorm (p.comp T)

section CoordinateChange

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure M) [ν.IsHaarMeasure]

/-- A change of coordinates multiplies the input by the new Haar ratio and the output
by the inverse ratio. -/
theorem inHaarCoordinates_change (dg : Measure G) [dg.IsHaarMeasure]
    (dm : Measure M) [dm.IsHaarMeasure]
    (T : V ⊗[ℂ] Mes G →ₗ[ℂ] W ⊗[ℂ] Mes M) (f : V) :
    inHaarCoordinates dg dm T f = (ratio dg μ / ratio dm ν) • inHaarCoordinates μ ν T f := by
  have hi : (testCoord dg V).symm f = ratio dg μ • (testCoord μ V).symm f := by
    apply (testCoord dg V).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, testCoord_change μ dg,
      LinearEquiv.apply_symm_apply, smul_inv_smul₀ (ratio_ne_zero μ dg)]
  change testCoord dm W (T ((testCoord dg V).symm f)) =
    _ • testCoord ν W (T ((testCoord μ V).symm f))
  rw [testCoord_change ν dm, hi, map_smul, map_smul, smul_smul, mul_comm, div_eq_mul_inv]

/-- The two coordinate equivalences induce an equivalence on spaces of operators. -/
theorem inHaarCoordinates_bijective : Function.Bijective
    (inHaarCoordinates (V := V) (W := W) μ ν) := by
  let e : (V ⊗[ℂ] Mes G →ₗ[ℂ] W ⊗[ℂ] Mes M) ≃ₗ[ℂ] (V →ₗ[ℂ] W) :=
    (testCoord μ V).arrowCongr (testCoord ν W)
  exact e.bijective

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  {X : Type v} [TopologicalSpace X] {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C) (χ : G →* ℂˣ)

/-- Express the scaling law for the integral in terms of arbitrary Haar measures. -/
theorem constantTerm_measure_change (dg : Measure G) [dg.IsHaarMeasure]
    (dm : Measure M) [dm.IsHaarMeasure] (f : X → ℂ) :
    P.constantTerm dg dm χ f = (ratio dg μ / ratio dm ν) • P.constantTerm μ ν χ f := by
  have h := constantTermMes P μ ν χ f (Measure.haarScalarFactor dg μ)
    (Measure.haarScalarFactor dm ν)
    (Measure.haarScalarFactor_pos_of_isHaarMeasure dg μ).ne'
    (Measure.haarScalarFactor_pos_of_isHaarMeasure dm ν).ne'
  rw [← Measure.isMulLeftInvariant_eq_smul dg μ, ← Measure.isMulLeftInvariant_eq_smul dm ν] at h
  simpa only [ratio, NNReal.coe_div, Complex.ofReal_div] using h

/-- Transport continuous operators satisfying the integral formula to the Haar lines. -/
theorem lift_constantTerm [TopologicalSpace V] [TopologicalSpace W] {Z : Type*}
    (input : V → X → ℂ) (point : Z → Y) (ev : W → Z → ℂ)
    (he : ∀ a b, (∀ z, ev a z = ev b z) → a = b)
    (hc : ∀ (c : ℂ) b z, ev (c • b) z = c * ev b z)
    (hop : ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
      ∃ D : V →ₗ[ℂ] W, Continuous D ∧
        ∀ f z, ev (D f) z = P.constantTerm dg dm χ (input f) (point z)) :
    ∃! T : V ⊗[ℂ] Mes G →ₗ[ℂ] W ⊗[ℂ] Mes M,
      ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
        Continuous (inHaarCoordinates dg dm T) ∧
        ∀ f z, ev (inHaarCoordinates dg dm T f) z = P.constantTerm dg dm χ (input f) (point z) := by
  let μ : Measure G := Measure.haar
  let ν : Measure M := Measure.haar
  obtain ⟨D, _, hD⟩ := hop μ ν
  obtain ⟨hinj, hsurj⟩ := inHaarCoordinates_bijective (V := V) (W := W) μ ν
  obtain ⟨T, ht⟩ := hsurj D
  refine ⟨T, ?_, ?_⟩
  · intro dg _ dm _
    obtain ⟨D', hD', h⟩ := hop dg dm
    suffices h' : inHaarCoordinates dg dm T = D' by
      rw [h']
      exact ⟨hD', h⟩
    apply LinearMap.ext
    intro f
    apply he
    intro z
    rw [inHaarCoordinates_change μ ν, ht, hc, hD, h, constantTerm_measure_change μ ν P χ dg dm]
    rfl
  · intro S hS
    apply hinj
    rw [ht]
    exact LinearMap.ext fun f => he _ _ fun z => ((hS μ ν).2 f z).trans (hD f z).symm

end CoordinateChange

theorem schwartzMes : SchwartzMesStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P h χ hχ
  let := schwartzTopology X
  let := schwartzTopology Y
  refine lift_constantTerm P χ (fun f : SchwartzBruhat X => ⇑f) id
    (fun g : SchwartzBruhat Y => ⇑g) (fun a b he => by ext y; exact he y)
    (fun _ _ _ => rfl) ?_
  intro dg _ dm _
  obtain ⟨D, hD, _⟩ := constantTermSchwartz P h dg dm χ (Units.continuous_val.comp hχ)
  exact ⟨D, continuous_schwartz_linear D, hD⟩

theorem manifoldMes : ManifoldMesStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ E _ _ _ _ _ _ X _ _
    M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ Y _ _ B C P hB hC hi χ hχ x₀ y₀
  let := testTopology E G
  let := testTopology V M
  refine lift_constantTerm P χ (fun f : ManifoldTestFunction 𝓘(ℝ, E) G =>
    f.val ∘ (B.chartHomeomorph P.ambient x₀).symm) (fun m => C.left m y₀)
    (fun g : ManifoldTestFunction 𝓘(ℝ, V) M => g.val) (fun _ _ he => Subtype.ext (funext he))
    (fun _ _ _ => rfl) ?_
  intro dg _ dm _
  obtain ⟨D, ⟨hD, hc, _⟩, _⟩ := realContinuity E V P hB hC hi dg dm χ hχ x₀ y₀
  exact ⟨D, hc, hD⟩

theorem testMeasures : TestMeasuresStatement.{u,v,w,z} := ⟨schwartzMes, manifoldMes⟩

end Langlands.TraceFormula.Local.ConstantTerm
