import Langlands.Stabilization.TwistedElliptic.TamagawaKernelMatching
import Langlands.Stabilization.TwistedElliptic.DomainConvolution
import Langlands.Stabilization.TwistedElliptic.CornerConvolution
import Langlands.Stabilization.TwistedElliptic.TamagawaHeckePowersReductionProof
import Langlands.Global.AdelicParabolicModulusProof
import Langlands.Global.AdelicConstantTermAverage
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Constructing corner traces from matching away factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity Analysis.OperatorIdeals
open Hecke.HeckeAlgebra

universe u

namespace TraceDensity

private theorem sFinite_haar {X : Type u} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] : SFinite m := inferInstance

private theorem separable_domain {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] (m : Measure X) [IsFiniteMeasure m] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 m) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}
  {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]

set_option maxHeartbeats 600000 in
/-- Realize each corner by integrated translations on the given fundamental
domain. Trace class on its unit suffices for all the operators `T b`. -/
theorem GaugeLevel.hasCornerTrace_of_awayFactor (a : GaugeLevel A d) (hA : IsSemisimple A)
    {D : Set (AdelicGroupPoints F A)}
    (hD : IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val))
    (p : AdelicGroupPoints F A →ₜ* L) (j : L →ₜ* AdelicGroupPoints F A)
    (hj : ∀ l, p (j l) = l) (w : AdelicGroupPoints F A → ℂ)
    (hw : a.IsAwayFactor D p j w)
    (ν : Measure L) [ν.IsHaarMeasure] [ν.IsInvInvariant] [SFinite ν]
    (K : OpenSubgroup L) (hK : IsCompact (K : Set L)) (hν : ν (K : Set L) = 1) :
    a.HasCornerTrace D ν K hK (fun b => a.awayRemainder D p w b) := by
  have := a.reductive.isAffineHom
  have := a.reductive.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := AdelicGroupPoints.secondCountableTopology F A
  have := a.strip.1
  have : SigmaFinite (a.m.map Subtype.val) :=
    SigmaFinite.of_isFiniteMeasureOnCompacts _
  have := sFinite_haar (a.m.map Subtype.val)
  have := Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (modularCharacter_eq_one_of_isConnectedReductive F A a.reductive) (a.m.map Subtype.val)
  let dm := (a.m.map Subtype.val).restrict D
  have hmass : dm.real Set.univ = a.t := by
    rw [Measure.real, Measure.restrict_apply_univ, a.strip_eq_of_semisimple hA hD]
  have : IsFiniteMeasure dm := by
    exact ⟨lt_top_iff_ne_top.mpr (fun ht => by
      have hp := a.strip.2.1
      rw [← hmass, Measure.real, ht, ENNReal.toReal_top] at hp
      exact (lt_irrefl _ hp))⟩
  have := separable_domain dm
  obtain ⟨π, hn, hm, hrep⟩ := Analysis.exists_domain_action hD
  obtain ⟨hwc, hw1, hwi, hws, hwt⟩ := hw
  let test := fun b => toTestFunction ν (Corner.toHeckeAlgebra ν K hK b)
  let g := fun (b : Corner ν K hK) =>
    (⟨⟨fun x => w x * b (p x), hwc.mul ((test b).locallyConstant.continuous.comp p.continuous)⟩,
      hws (test b)⟩ : C_c(AdelicGroupPoints F A, ℂ))
  obtain ⟨R, T, hR, hmul, hT⟩ := Analysis.exists_corner_convolution (a.m.map Subtype.val)
    ν π hn hm j p hj w hwc hwi K hK (fun b => hws (test b))
  have hker (b : Corner ν K hK) (φ : Lp ℂ 2 dm) :
      (T b φ : AdelicGroupPoints F A → ℂ) =ᵐ[dm] fun x =>
        ∫ y, (∑' q : rationalSubgroup F A, g b (x⁻¹ * q.val * y)) * φ y ∂dm := by
    have hi : Integrable (g b) (a.m.map Subtype.val) :=
      (g b).continuous.integrable_of_hasCompactSupport (g b).hasCompactSupport
    rw [hT b hi]
    exact hrep (g b) hi φ
  have hunit : IsTraceClass (T 1) := by
    apply hwt K hK
    have hu : ⇑(g 1) = fun x => w x * (K : Set L).indicator (fun _ => (1 : ℂ)) (p x) := by
      funext x
      change w x * normalizedIndicator ν K hK (p x) = _
      simp [normalizedIndicator_apply, Measure.real, hν]
    intro φ
    have h := hker 1 φ
    rw [hu] at h
    exact h
  refine ⟨R, T, g, hR, hmul, fun b => ?_⟩
  have htb : IsTraceClass (T b) := by
    have eq := (hmul 1 b).2.1
    rw [one_mul] at eq
    rw [eq]
    exact isTraceClass_precomp _ _ hunit
  have hid : (g b 1).re = (b 1).re := by
    change (w 1 * b (p 1)).re = _
    rw [hw1, map_one, one_mul]
  refine ⟨htb, hid, ?_, hker b⟩
  obtain ⟨v, hv, hi, ht⟩ :=
    real_diagonal_of_kernel (rationalSubgroup F A) dm (g b) (T b) htb (hker b)
  have hr : traceRemainder (F := F) (A := A) (fun x => (g b x).re) =
      fun x => v x - (b 1).re := by
    funext x
    rw [traceRemainder, (hv x).tsum_eq, hid]
  change _ = _ + ∫ x, traceRemainder (F := F) (A := A) (fun y => (g b y).re) x ∂dm
  rw [hr, integral_sub hi (integrable_const _), ht, integral_const, hmass, smul_eq_mul]
  ring

end TraceDensity

set_option maxHeartbeats 600000 in
/-- The two realizations use the same nonidentity term on each corner. -/
theorem goodPlaceKernelReduction : GoodPlaceKernelReductionStatement.{u} := by
  intro h hH F _ _ A _ d a hA hn ha hind Q e a₀ ha₀ D D₀ hD hD₀
  have := a.reductive.smooth
  have := a₀.reductive.smooth
  have := a₀.reductive.isAffineHom
  have : IsAffine Q.model.X.left := isAffine_of_isAffineHom Q.model.X.hom
  filter_upwards [h hH a hA hn ha hind Q a₀ ha₀ D D₀ hD hD₀] with v hv
  obtain ⟨i, w, w₀, hw, hw₀, heq⟩ := hv
  intro ν hν K hK hmass
  have := Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (fun x : PlaceGroupPoints F A (.inr v) =>
      (modularCharacter_ofPlace F A (.inr v) x).symm.trans
        (modularCharacter_eq_one_of_isConnectedReductive F A a.reductive _)) ν
  have := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant ν
  have := sFinite_haar ν
  let p := atPlace F A (.inr v)
  let p₀ := (i.symm : PlaceGroupPoints F Q.model (.inr v) →ₜ* PlaceGroupPoints F A (.inr v)).comp
    (atPlace F Q.model (.inr v))
  refine ⟨fun b => a.awayRemainder D p w b,
    a.hasCornerTrace_of_awayFactor hA.isSemisimple hD p _ (atPlace_ofPlace_same F A (.inr v))
      w hw ν K hK hmass, ?_⟩
  have hr : (fun b : Corner ν K hK => a.awayRemainder D p w b) =
      fun b : Corner ν K hK => a₀.awayRemainder D₀ p₀ w₀ b :=
    funext fun b => heq (toTestFunction ν (Corner.toHeckeAlgebra ν K hK b))
  rw [hr]
  refine a₀.hasCornerTrace_of_awayFactor (Q.isSimplyConnected_model hA).isSemisimple hD₀
    p₀ _ ?_ w₀ hw₀ ν K hK hmass
  intro l
  exact (congrArg i.symm (atPlace_ofPlace_same F Q.model (.inr v) (i l))).trans
    (i.symm_apply_apply l)

end Langlands.Stabilization.TwistedElliptic
