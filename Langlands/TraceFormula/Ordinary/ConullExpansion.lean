import Langlands.TraceFormula.Ordinary.SectionEstimates
import Langlands.TraceFormula.Ordinary.ConullInduction

/-! # Restricting the transpose in the section comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open MeasureTheory
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {H : D.HeightPairing}
  {N K : S.Levi} (U : P.Conull) {J : D.LocalSpectrum.{w,v} H}
  (R : J.RelativeTraces) (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))

namespace InducingFamilies.Conull

/-- The same section models with the restricted transpose. -/
def sections (A : SectionFamily.{v,w} C N) : SectionFamily.{v,w} (U.labels C) N :=
  ⟨A.principal, A.model, A.weight, A.traceClass⟩

/-- The chamber factors use the original spherical classes and axes. -/
def chambers {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D) :
    (U.sections A).ChamberFactorization (U.outside D) :=
  ⟨T.globalOp, T.normalized, T.regular⟩

theorem measurable_mul (D : OutsideData C) (l : U.families.TwistLists K) (g : L.Rep K → ℂ)
    (hg : Measurable (fun π : P.spectrum K => g π.val)) :
    StronglyMeasurable (fun π => spectralCoefficient (U.outside D) K π * g π) := by
  have hs : Measurable (fun π : U.families.spectrum K =>
      (⟨π.val, U.spectrum_subset K π.property⟩ : P.spectrum K)) :=
    measurable_subtype_coe.subtype_mk
  exact l.measurable_mul (U.outside D) g (hg.comp hs)

end InducingFamilies.Conull

theorem OutsideData.LocalSpectrum.RelativeTraces.on_spectrum (k : K ≤ N) (f : L.Tests N) :
    Measurable (fun π : P.spectrum K => (R.characters b).weighted N K k π.val f) := by
  change Measurable (fun π : P.spectrum K => (J.operators b).weighted N K k π.val f)
  rcases k.eq_or_lt with rfl | h
  · simp only [SpectralOperators.weighted_self]
    exact R.diagonal _ f
  have := D.axis_sFinite J.axes h.le
  simp_rw [J.weighted b h]
  exact (R.relative N K h f).stronglyMeasurable.integral_prod_right'.measurable

open SectionFamily

variable (l : ∀ K, U.families.TwistLists K)
  (hr : ∀ M K (i : M ≤ K), ∀ ρ : P.disc M,
    ∀ᵐ ξ ∂P.axis i, (U.outside D).Regular i ρ ξ (P.branch i ρ ξ))

namespace SectionFamily.ParabolicFactorization.SectionEstimates

variable {A : SectionFamily.{v,w} C N} {T : A.ParabolicFactorization D} {f : L.Tests N}
  (E : T.SectionEstimates J f) (hm : LevelMeasures (J.operators b) C N)

/-- The analytic estimates, heights and compression on the sections
are unchanged. Only multiplicity, regularity and measurability of the
coefficient use the restricted transpose. -/
def restricted : (U.chambers T.chambers).Estimates (R.characters b) f where
  pairing := ⟨H.height, H.relative, H.between, H.eval⟩
  axes := J.axes
  full := ⟨J.z, J.central, J.chart, J.normalized, J.eval⟩
  interval := E.interval
  picture := E.picture
  bounds M K i k σ :=
    let d := E.bounds M K i k σ
    ⟨d.symbol, d.lower, d.test, d.derivative, d.bound, d.uniform, d.degree, d.scale,
      d.growth, d.measurable⟩
  support := E.support
  compress := E.realization.compress b hm f
  countable M _ := C.countable M
  regular M K i _ := hr M K i
  measurable K k := U.measurable_mul D (l K) (fun π => (R.characters b).weighted N K k π f)
    (R.on_spectrum b k f)

end SectionFamily.ParabolicFactorization.SectionEstimates

namespace OutsideData.LocalSpectrum.SectionFormula

variable {Q : B.Spectra.{u}} (T : J.SectionFormula Q) (hm : ∀ N, LevelMeasures (J.operators b) C N)

/-- The original translated trace identity suffices for the restricted comparison. -/
def restrictedRadius (N : S.Levi) (f : L.Tests N) :
    RadiusComparison (U.outside D) (R.characters b) Q f :=
  ((T.estimates N f).restricted U R b l hr (hm N)).radius Q (T.complement N f) (T.formula N f)

include T hm l hr in
theorem restrictedExpansion (g : L.Tests S.ambient) :
    (invariantAt (R.characters b).transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, spectralCoefficient (U.outside D) M π * invariantCharacter (R.characters b) M π g
        ∂P.spectralMeasure M) ∧
    ∀ M, Integrable (fun π => ‖spectralCoefficient (U.outside D) M π‖ *
      ‖invariantCharacter (R.characters b) M π g‖) (P.spectralMeasure M) :=
  RadiusComparison.expansion (T.restrictedRadius U R b l hr hm) g

end OutsideData.LocalSpectrum.SectionFormula
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
