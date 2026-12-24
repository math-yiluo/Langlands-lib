import Langlands.TraceFormula.Ordinary.SectionFamily
import Langlands.TraceFormula.Ordinary.FixedSections

/-! # The projected intertwining comparison on a common section model -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

open LeviSystem CentralFibre

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} (A : SectionFamily.{v,w} C N)

/-- The compact picture condition at the actual outside levels. -/
def OutsidePicture (M : S.Levi) (h : M ≤ N) (σ : (C.component M).support t)
    (η : L.RelativeTwists h) : Prop :=
  (A.selected M h σ η).CompactPicture (C.level M).outsideInclusion (L.atLevi N).outsideInclusion

/-- A ramified inducing representation contributes the zero operator. -/
theorem ramified (M : S.Levi) (h : M ≤ N) (σ : (C.component M).support t)
    (η : L.RelativeTwists h) (hp : A.OutsidePicture M h σ η)
    (hr : ¬ (C.level M).Unramified σ.val) (f : L.Tests N) :
    (A.system.atLevel M h σ η).action f = 0 := by
  let : CompactSpace (L.atLevi N).K := isCompact_iff_compactSpace.mp (L.atLevi N).compact
  apply ContinuousLinearMap.ext
  intro v
  by_contra hv
  exact hr ((A.selected M h σ η).inducing_fixed _ _ hp _ hv
    (fun k => A.fixed M h σ η f k v))

/-- Normalized weights acting on the same Hilbert spaces as the global weights. -/
abbrev LocalWeights := ∀ (M : S.Levi) (h : M ≤ N) {K : S.Levi}, M ≤ K → K ≤ N →
  ∀ (σ : C.Spherical M) (η : L.RelativeTwists h),
    (A.selected M h σ.val η).E →L[ℂ] (A.selected M h σ.val η).E

/-- Use the restriction of the global integrated action itself on level tests. -/
def intertwining (U : A.LocalWeights) (M : S.Levi) (h : M ≤ N) : IntertwiningData.{v,w} C h where
  induced := A.system.atLevel M h
  localWeight := U M h

variable (U : A.LocalWeights) (D : OutsideData C) (W : L.CharacterData.{0,v})
  (Q : B.Spectra.{u}) (f : L.Tests N)

/-- Assemble the comparison from the unrestricted formula, compact picture,
operator splitting, trace estimates and local fibre identities. -/
def comparison
    (picture : ∀ M h (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h, A.OutsidePicture M h σ η)
    (pairing : D.HeightPairing) (axes : D.NormalizedAxes)
    (split : ∀ M h (σ : C.Spherical M), ∀ᵐ η ∂P.axis h,
      A.weight M h ⟨σ.val.val, σ.val.property.1⟩ η = ∑ K, (A.intertwining U M h).piece D σ η K)
    (bounds : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
      (A.intertwining U M (i.trans k)).DerivativeBounds D f i k σ)
    (support : ∀ M K (i : M ≤ K) (k : K ≤ N),
      {σ : C.Spherical M | ∃ η, (A.system.atLevel M (i.trans k) σ.val η).action f ≠ 0}.Finite ∨
        Summable (fun σ => (bounds M K i k σ).cost pairing))
    (fibre : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), ∀ᵐ ξ ∂P.axis i,
      (∫ ψ, (A.intertwining U M (i.trans k)).localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
        W.weighted N K k (P.branch i (C.inside M σ) ξ) f)
    (countable : ∀ M : S.Levi, M ≤ N → Countable (C.Spherical M))
    (regular : ∀ M K (i : M ≤ K), K ≤ N → ∀ ρ : P.disc M,
      ∀ᵐ ξ ∂P.axis i, D.Regular i ρ ξ (P.branch i ρ ξ))
    (measurable : ∀ K (k : K ≤ N),
      StronglyMeasurable (fun π => spectralCoefficient D K π * W.weighted N K k π f))
    (absolute : ∀ M (h : M ≤ N), Summable fun π : (C.component M).unrestricted t =>
      ∫ η, ‖(C.component M).data.aDisc π.val *
        ((A.family M h).op π η).trace ((L.atLevi N).lift f)‖ ∂P.axis h)
    (formula : ∀ z : kernel (B.group N).A.Z,
      (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
        (InductionSystem.translate z ((L.atLevi N).lift f)) =
          ∑ M, S.weight N M * A.system.series M (InductionSystem.translate z ((L.atLevi N).lift f))) :
    RadiusComparison D W Q f where
  system := A.system
  comparison :=
    { pairing, axes, model := A.intertwining U
      ramified := fun M h σ hr => (picture M h σ).mono fun η hp => A.ramified M h σ η hp hr f
      split, bounds, support, fibre, countable, regular, measurable }
  summable M h := (absolute M h).of_norm_bounded fun _ => norm_integral_le_integral_norm _
  formula := formula
  compatible _ _ _ := Filter.Eventually.of_forall fun _ =>
    ⟨LinearIsometryEquiv.refl ℂ _, ContinuousLinearMap.ext fun _ => rfl,
      ContinuousLinearMap.ext fun _ => rfl⟩

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
