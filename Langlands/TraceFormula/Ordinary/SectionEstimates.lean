import Langlands.TraceFormula.Ordinary.SectionRealization
import Langlands.TraceFormula.Ordinary.SpectralMeasurability
import Langlands.TraceFormula.Ordinary.ChamberExpansion

/-! # The fixed-radius expansion from relative traces and estimates on sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3800000

open MeasureTheory Langlands.GMFamily
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open CentralFibre OutsideSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {H : D.HeightPairing}
  {N K : S.Levi}

namespace OutsideData.LocalSpectrum

variable (J : D.LocalSpectrum.{w,v} H)

/-- The image condition on the chosen coordinates and measurability on
the inducing spectrum, both stated before extension in the height variables. -/
structure RelativeTraces : Prop where
  image : ∀ N K (k : K < N) (f : L.Tests N), ∃ g : L.Tests K, ∀ π : J.coordinates K,
    CentralDatum.Level.ordinaryTrace (J.measures K) π.val (J.traceable K π.val) g =
      ∫ ψ, ((J.chambers N K k π.val ψ).op 1).trace f ∂P.axis k.le
  diagonal : ∀ N (f : L.Tests N), Measurable (fun π : P.spectrum N =>
    CentralDatum.Level.ordinaryTrace (J.measures N) π.val (J.traceable N π.val) f)
  relative : ∀ N K (k : K < N) (f : L.Tests N),
    Measurable (fun x : P.spectrum K × L.RelativeTwists k.le =>
      ((J.chambers N K k x.1.val x.2).op 1).trace f)

namespace RelativeTraces

variable {J} (R : J.RelativeTraces) (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))

/-- Character data for the operators obtained by Fourier extension. -/
def characters : L.CharacterData.{0,v} where
  toSpectralOperators := J.operators b
  image N K k f := by
    obtain ⟨g, hg⟩ := R.image N K k f
    refine ⟨g, funext fun π => ?_⟩
    change (J.operators b).ordinary K π.val g = (J.operators b).proper N K k π.val f
    rw [← SpectralOperators.weighted_proper, J.weighted]
    exact hg π

theorem measurable (k : K ≤ N) (f : L.Tests N) (l : P.TwistLists K) :
    StronglyMeasurable (fun π =>
      spectralCoefficient D K π * (R.characters b).weighted N K k π f) := by
  apply l.measurable_mul D (fun π => (J.operators b).weighted N K k π f)
  rcases k.eq_or_lt with rfl | h
  · simp only [SpectralOperators.weighted_self]
    exact R.diagonal _ f
  have := D.axis_sFinite J.axes h.le
  simp_rw [J.weighted b h]
  exact (R.relative N K h f).stronglyMeasurable.integral_prod_right'.measurable

end RelativeTraces
end OutsideData.LocalSpectrum

namespace SectionFamily.ParabolicFactorization

variable {A : SectionFamily.{v,w} C N} (T : A.ParabolicFactorization D)
  (J : D.LocalSpectrum.{w,v} H) (f : L.Tests N)

/-- Global estimates on the sections and their realization at the chosen
level. The bounds use the extension by the chamber splitting formula. -/
structure SectionEstimates where
  realization : T.LocalRealization J
  interval : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M))
  picture : ∀ M h (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h, A.OutsidePicture M h σ η
  bounds : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    (T.chambers.extended.intertwining T.chambers.localWeights M (i.trans k)).DerivativeBounds
      D f i k σ
  support : ∀ M K (i : M ≤ K) (k : K ≤ N),
    {σ : C.Spherical M | ∃ η, (A.system.atLevel M (i.trans k) σ.val η).action f ≠ 0}.Finite ∨
      Summable (fun σ => (bounds M K i k σ).cost H)

namespace SectionEstimates

variable {T J f} (E : T.SectionEstimates J f) (R : J.RelativeTraces)
  (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))
  (hm : LevelMeasures (J.operators b) C N) (l : ∀ K, P.TwistLists K)
  (hr : ∀ M K (i : M ≤ K), ∀ ρ : P.disc M,
    ∀ᵐ ξ ∂P.axis i, D.Regular i ρ ξ (P.branch i ρ ξ))

/-- Discharge compression, countability and measurability in the chamber comparison. -/
def estimates : T.chambers.Estimates (R.characters b) f where
  pairing := H
  axes := J.axes
  full := J.full b
  interval := E.interval
  picture := E.picture
  bounds := E.bounds
  support := E.support
  compress := E.realization.compress b hm f
  countable M _ := C.countable M
  regular M K i _ := hr M K i
  measurable K k := R.measurable b k f (l K)

end SectionEstimates
end SectionFamily.ParabolicFactorization

namespace OutsideData.LocalSpectrum

open SectionFamily

variable (J : D.LocalSpectrum.{w,v} H) (Q : B.Spectra.{u})

/-- The unprojected radius formula at all translated lifts, with section
estimates and summability for the characters removed by projection. -/
structure SectionFormula where
  sections : ∀ N, SectionFamily.{v,w} C N
  factorization : ∀ N, (sections N).ParabolicFactorization D
  estimates : ∀ N f, (factorization N).SectionEstimates J f
  complement : ∀ N f, ChamberFactorization.Estimates.Complement (factorization N).chambers f
  formula : ∀ N (f : L.Tests N) (z : kernel (B.group N).A.Z),
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (InductionSystem.translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * (factorization N).chambers.original.system.series M
          (InductionSystem.translate z ((L.atLevi N).lift f))

namespace SectionFormula

variable {J Q} (U : J.SectionFormula Q) (R : J.RelativeTraces)
  (b : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ)))
  (hm : ∀ N, LevelMeasures (J.operators b) C N) (l : ∀ K, P.TwistLists K)
  (hr : ∀ M K (i : M ≤ K), ∀ ρ : P.disc M,
    ∀ᵐ ξ ∂P.axis i, D.Regular i ρ ξ (P.branch i ρ ξ))

/-- The global comparison on a Levi with the same local operators for all Levis. -/
def radius (N : S.Levi) (f : L.Tests N) : RadiusComparison D (R.characters b) Q f :=
  ((U.estimates N f).estimates R b (hm N) l hr).radius Q (U.complement N f) (U.formula N f)

include U hm l hr in
theorem expansion (g : L.Tests S.ambient) :
    (invariantAt (R.characters b).transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, spectralCoefficient D M π * invariantCharacter (R.characters b) M π g
        ∂P.spectralMeasure M) ∧
    ∀ M, Integrable (fun π => ‖spectralCoefficient D M π‖ *
      ‖invariantCharacter (R.characters b) M π g‖) (P.spectralMeasure M) :=
  RadiusComparison.expansion (U.radius R b hm l hr) g

end SectionFormula
end OutsideData.LocalSpectrum
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
