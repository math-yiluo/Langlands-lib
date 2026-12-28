import Langlands.TraceFormula.Ordinary.SectionOperators

/-! # Extending relative chamber traces to the full local spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.GMFamily
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  normed inner finite measurable borel

universe w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (H : D.HeightPairing)

/-- Local actions and chamber families on relative axes, with the height
coordinates and measures used to extend them in the ambient directions. -/
structure LocalSpectrum where
  measures : ∀ M, (L.atLevi M).Measures
  traceable : ∀ M (π : L.Rep.{0} M), CentralDatum.Level.Traceable (measures M) π
  coordinates : ∀ M, Set (L.Rep.{0} M)
  dξ : ∀ M, Measure (L.Twists M)
  haar : ∀ M, (dξ M).IsHaarMeasure
  z : Submodule ℝ D.E
  central : ∀ M, z ≤ D.a M
  chart : ∀ M, L.Twists M ≃ᵐ ↥(D.a M ⊓ zᗮ)
  normalized : ∀ M, MeasurePreserving (chart M) (dξ M) volume
  eval : ∀ M (ξ : L.Twists M) (x : L.LocalPoints M),
    L.twist M ξ x = Circle.exp ⟪(chart M ξ).val, H.height M x⟫
  axes : D.NormalizedAxes
  chambers : ∀ N K (k : K < N) (_ : L.Rep.{0} K),
    L.RelativeTwists k.le → LocalChambers.{w,r} D K N (measures N)
  relative : ∀ N K k π f,
    Integrable (fun ψ => ((chambers N K k π ψ).op 1).trace f) (P.axis k.le)

namespace LocalSpectrum

variable {D H} (J : LocalSpectrum.{w,r} D H) {K N : S.Levi}

/-- Product coordinates on the full twist group before forming the operator. -/
def join (k : K ≤ N) : (L.RelativeTwists k × L.Twists N) ≃ᵐ L.Twists K :=
  ((D.parameter k).prodCongr (J.chart N)).trans
    ((RelativeAxes.join (D.antitone_a k) (J.central N)).trans (J.chart K).symm)

theorem preserving (k : K ≤ N) :
    MeasurePreserving (J.join k) ((P.axis k).prod (J.dξ N)) (J.dξ K) := by
  have hm : MeasurePreserving (J.join k).symm (J.dξ K) ((P.axis k).prod (J.dξ N)) :=
    ((J.axes k).symm.prod (J.normalized N).symm).comp
      ((RelativeAxes.volume_join (D.antitone_a k) (J.central N)).symm.comp (J.normalized K))
  exact hm.symm

variable (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))

/-- Resolve the twist into relative and ambient components. Only the
ambient component enters the Fourier transform of the bump. -/
def op (N K : S.Levi) (k : K < N) (π : L.Rep K) (ξ : L.Twists K) :
    WeightedOperators.{r} (L.Tests N) :=
  let p := (J.join k.le).symm ξ
  (J.chambers N K k π p.1).op (heightTransform (b N) (J.chart N p.2))

theorem op_join (k : K < N) (π : L.Rep K) (ψ : L.RelativeTwists k.le) (τ : L.Twists N) :
    J.op b N K k π (J.join k.le (ψ, τ)) =
      (J.chambers N K k π ψ).op (heightTransform (b N) (J.chart N τ)) := by
  simp only [op, MeasurableEquiv.symm_apply_apply]

theorem integrable (N K : S.Levi) (k : K < N) (π : L.Rep K) (f : L.Tests N) :
    Integrable (fun ξ => (J.op b N K k π ξ).trace f) (J.dξ K) := by
  have : SFinite (J.dξ N) := by
    rw [← (J.normalized N).symm.map_eq]
    infer_instance
  have := D.axis_sFinite J.axes k.le
  have hc := ((J.normalized N).integrable_comp_emb (J.chart N).measurableEmbedding).mpr
    (heightTransform_inversion (b N)).1
  apply ((J.preserving k.le).integrable_comp_emb (J.join k.le).measurableEmbedding).mp
  refine ((J.relative N K k π f).mul_prod hc).congr (Filter.Eventually.of_forall ?_)
  rintro ⟨ψ, τ⟩
  simp only [Function.comp_apply, J.op_join]
  rw [LocalChambers.trace_op _ (heightTransform _ _), mul_comm]

/-- Full-axis spectral operators constructed from relative chamber families. -/
def operators : L.SpectralOperators.{0,r} where
  measures := J.measures
  traceable := J.traceable
  coordinates := J.coordinates
  dξ := J.dξ
  haar := J.haar
  op := J.op b
  integrable := J.integrable b

/-- Height coordinates for the resulting operators. -/
def full : D.FullAxes H (J.operators b) where
  z := J.z
  central := J.central
  chart := J.chart
  normalized := J.normalized
  eval := J.eval

theorem fibre (k : K < N) (π : L.Rep K) (f : L.Tests N) (ψ : L.RelativeTwists k.le) :
    (J.full b).fibre k π f ψ = ((J.chambers N K k π ψ).op 1).trace f := by
  change (∫ τ, (J.op b N K k π (J.join k.le (ψ, τ))).trace f ∂J.dξ N) = _
  simp_rw [J.op_join]
  exact LocalChambers.integral_trace (J.full b) (b N) (J.chambers N K k π ψ) f

theorem weighted (k : K < N) (π : L.Rep K) (f : L.Tests N) :
    (J.operators b).weighted N K k.le π f =
      ∫ ψ, ((J.chambers N K k π ψ).op 1).trace f ∂P.axis k.le := by
  rw [(J.full b).proper_eq J.axes k]
  exact integral_congr_ae (Filter.Eventually.of_forall (J.fibre b k π f))

theorem weighted_independent (c : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))
    (k : K ≤ N) (π : L.Rep K) :
    (J.operators b).weighted N K k π = (J.operators c).weighted N K k π := by
  rcases k.eq_or_lt with rfl | h
  · rw [SpectralOperators.weighted_self, SpectralOperators.weighted_self]
    rfl
  ext f
  rw [J.weighted b h, J.weighted c h]

end LocalSpectrum
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData
