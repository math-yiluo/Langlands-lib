import Langlands.TraceFormula.Ordinary.SectionDescent
import Langlands.TraceFormula.Ordinary.FibreCompression
import Langlands.TraceFormula.Ordinary.ProjectedBounds

/-! # The projected radius expansion from chamber factorization and compression -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3600000

open MeasureTheory Langlands.GMFamily
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

open CentralFibre OutsideSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {N : S.Levi}
  {A : SectionFamily.{v,w} C N} {U : A.SphericalWeights}

theorem contribution_reweight (he : A.AgreeOnFixed U) (f : L.Tests N) (M : S.Levi)
    (h : M ≤ N) (π : (C.component M).unrestricted t) :
    ((A.reweight U).family M h).contribution (P.axis h) ((L.atLevi N).lift f) π =
      (A.family M h).contribution (P.axis h) ((L.atLevi N).lift f) π := by
  apply integral_congr_ae
  filter_upwards [trace_reweight he f M h π] with η hη
  exact congrArg ((C.component M).data.aDisc π.val * ·) hη

namespace ChamberFactorization

variable (T : A.ChamberFactorization D) (W : L.CharacterData.{0,v}) (f : L.Tests N)

/-- Global weights on the spherical labels, leaving all other operators intact. -/
def original : SectionFamily.{v,w} C N := A.reweight T.globalWeights

/-- Extend the weights from the fixed subspace by the splitting formula. -/
def extended : SectionFamily.{v,w} C N := T.original.reweight (A.splitWeights T.localWeights D)

/-- Inputs on the selected labels, with no equality of weighted traces or
weighted splitting among the hypotheses. -/
structure Estimates where
  pairing : D.HeightPairing
  axes : D.NormalizedAxes
  full : D.FullAxes pairing W.toSpectralOperators
  interval : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M))
  picture : ∀ M h (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h, A.OutsidePicture M h σ η
  bounds : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    (T.extended.intertwining T.localWeights M (i.trans k)).DerivativeBounds D f i k σ
  support : ∀ M K (i : M ≤ K) (k : K ≤ N),
    {σ : C.Spherical M | ∃ η, (A.system.atLevel M (i.trans k) σ.val η).action f ≠ 0}.Finite ∨
      Summable (fun σ => (bounds M K i k σ).cost pairing)
  compress : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), ∀ᵐ ξ ∂P.axis i,
    (A.intertwining T.localWeights M (i.trans k)).BranchCompression full i k σ f ξ
  countable : ∀ M : S.Levi, M ≤ N → Countable (C.Spherical M)
  regular : ∀ M K (i : M ≤ K), K ≤ N → ∀ ρ : P.disc M,
    ∀ᵐ ξ ∂P.axis i, D.Regular i ρ ξ (P.branch i ρ ξ)
  measurable : ∀ K (k : K ≤ N),
    StronglyMeasurable (fun π => spectralCoefficient D K π * W.weighted N K k π f)

namespace Estimates

variable {T W f} (E : T.Estimates W f)

/-- Split on the whole space after changing the extension of the weight. -/
def comparison : IntertwiningComparison D W f where
  pairing := E.pairing
  axes := E.axes
  model := T.extended.intertwining T.localWeights
  ramified M h σ hr := (E.picture M h σ).mono fun η hp => A.ramified M h σ η hp hr f
  split := T.original.reweight_split T.localWeights D
  bounds := E.bounds
  support := E.support
  fibre M K i k σ := (E.compress M K i k σ).mono fun _ hc => hc.integral E.axes
  countable := E.countable
  regular := E.regular
  measurable := E.measurable

variable (M : S.Levi) (h : M ≤ N)

theorem original_ae (σ : (C.component M).support t) :
    (E.comparison.model M h).globalTerm f σ =ᵐ[P.axis h]
      fun η => (C.component M).data.aDisc σ.val * (T.original.system.atLevel M h σ η).trace f :=
  (trace_reweight (T.agree E.pairing E.interval) f M h ⟨σ.val, σ.property.1⟩).mono
    fun _ he => congrArg ((C.component M).data.aDisc σ.val * ·) he

include E in
theorem original_integrable (σ : (C.component M).support t) :
    Integrable (fun η => (C.component M).data.aDisc σ.val *
      (T.original.system.atLevel M h σ η).trace f) (P.axis h) :=
  (E.comparison.integrable_globalTerm M h σ).congr (E.original_ae M h σ)

include E in
theorem original_absolute :
    Summable (fun σ : (C.component M).support t => ∫ η, ‖(C.component M).data.aDisc σ.val *
      (T.original.system.atLevel M h σ η).trace f‖ ∂P.axis h) :=
  (E.comparison.absolute_globalTerm M h).congr fun σ =>
    integral_congr_ae ((E.original_ae M h σ).mono fun _ he => congrArg norm he)

/-- The residual summability condition only involves characters excluded
by central projection. -/
def Complement (T : A.ChamberFactorization D) (f : L.Tests N) : Prop :=
  ∀ M (h : M ≤ N), Summable (fun π : {π : (C.component M).unrestricted t //
    (T.original.family M h).centre.characterOf π ≠ (B.group N).A.onKernel} =>
      (T.original.family M h).contribution (P.axis h) ((L.atLevi N).lift f) π.val)

include E in
theorem original_summable (hs : Complement T f) :
    Summable ((T.original.family M h).contribution (P.axis h) ((L.atLevi N).lift f)) := by
  apply (summable_subtype_and_compl (s := {π | (T.original.family M h).centre.characterOf π =
    (B.group N).A.onKernel})).mp
  refine ⟨?_, hs M h⟩
  apply ((T.original.family M h).centre.selected t).summable_iff.mp
  exact (E.original_absolute M h).of_norm_bounded fun _ => norm_integral_le_integral_norm _

variable (Q : B.Spectra.{u}) (hs : Complement T f)
  (he : ∀ z : kernel (B.group N).A.Z,
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (InductionSystem.translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * T.original.system.series M
          (InductionSystem.translate z ((L.atLevi N).lift f)))

include E hs he in
theorem projected : (B.group N).JAt (Q N) (L.atLevi N) t f =
    ∑ M, S.weight N M * T.original.system.selected M f :=
  T.original.system.project f Q (fun M h => E.original_summable M h hs) he

/-- Comparison with the unchanged norm-one formula on translated lifts. -/
def radius : RadiusComparison D W Q f where
  system := T.extended.system
  comparison := E.comparison
  summable M h := (E.original_summable M h hs).congr fun π =>
    (contribution_reweight (T.agree E.pairing E.interval) f M h π).symm
  formula z := by
    rw [he]
    exact Finset.sum_congr rfl fun M _ => congrArg (S.weight N M * ·)
      (series_reweight (T.agree E.pairing E.interval) f M z).symm
  compatible _ _ _ := Filter.Eventually.of_forall fun _ =>
    ⟨LinearIsometryEquiv.refl ℂ _, ContinuousLinearMap.ext fun _ => rfl,
      ContinuousLinearMap.ext fun _ => rfl⟩

end Estimates
end ChamberFactorization
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
