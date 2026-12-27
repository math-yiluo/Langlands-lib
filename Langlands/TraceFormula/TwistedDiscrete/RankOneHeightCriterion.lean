import Langlands.TraceFormula.TwistedDiscrete.MinimalHeightSection
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurAlternatingWordSystem

/-! # A rank-one trace criterion on the actual constant term -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
open Langlands.Stabilization.Spectral
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "K∞" => 𝓓.K.comap ιi
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "M₀" => (𝓕).M (𝓕).bot
local notation "Δ" => simpleRelativeRoots i ν

variable {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "ct" => constantTerm F i ν ∅
local notation "z" => rankOneBoundaryPoint 𝓓.hG hi hν (K := 𝓓.K)
local notation "δ" => rankOneDensity 𝓓.hG hi hν
set_option quotPrecheck false in
local notation "B" => (𝓕).bot
set_option quotPrecheck false in
local notation "C" => ((𝓕).relativeSimpleRoots B → ℝ)
set_option quotPrecheck false in
local notation "Aut" => (𝓕).IsAutomorphicOn 𝓓.hsmooth K∞ 𝓓.rho B

/-- The normalized constant term in the affine coroot coordinate. -/
def rankOneBoundaryProfile (D : RelativeRootReflectionData i) (α : characterLattice T)
    (T₀ v : V T) (f : A → ℂ) (y : normOneSubgroup F M₀ × 𝓓.K) (t : ℝ) : ℂ :=
  let ω := ArthurRelative.weight 𝓓.hG hi ν D Δ α
  let a := ω T₀ + ω v * t
  Real.sqrt (δ a) • ct f (z a y)

omit [Mono i.hom.hom.left] in
/-- The ordinary constant term of a represented eigenrow is automorphic on the
minimal parabolic quotient of the canonical family. -/
theorem RepresentsEigenrow.constantTerm_automorphic {x : E} {s : ℝ} {f : S}
    (hf : RepresentsEigenrow 𝓓 X U x s f) : Aut (ct (evaluate F G f.val)) := by
  let φ := evaluate F G f.val
  have ht := ((𝓕).isAutomorphicOn_top_iff 𝓓.rho 𝓓.hsmooth 𝓓.hcalc K∞ φ).mpr hf.1
  have he : (𝓕).constantTerm B φ = ct φ := by
    have hcomp : (𝓕).iU B ≫ (𝓕).p B = Standard.unipotentHom i ν ∅ :=
      Standard.unipotentToParabolic_comp i ν ∅
    exact congrFun (Idempotence.subgroupConstantTerm_congr_hom (F := F) hcomp) φ
  rw [show ct (evaluate F G f.val) = (𝓕).constantTerm B φ from he.symm]
  exact constantTermAutomorphy F G (𝓕) K∞ 𝓓.rho 𝓓.hsmooth 𝓓.hrho (𝓕).top B
    (Set.empty_subset _) φ ht

/-- Fixed-height automorphy, the elliptic equation for the specified sections, and
ray estimates on the actual normalized constant term. -/
def HasRankOneHeightEquation (D : RelativeRootReflectionData i)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K) (α : characterLattice T)
    (X : Fin n → smoothModel F 𝓓.d) (T₀ v : V T) (d₀ s : ℝ) (f : A → ℂ) : Prop :=
  let ω := ArthurRelative.weight 𝓓.hG hi ν D Δ α
  let hI := isIwasawaCompact_familyBot 𝓓.hG hi hν hK
  let Y := InducingParabolic.ofStandard 𝓓 (𝓕) B hI
  let b : C := fun _ => ω T₀
  let w : C := fun _ => ω v
  (∃ h : ∀ t : ℝ, Aut (heightSection (𝓕) B hI (ct f) (corootHeight (𝓕) B (b + t • w))),
    let u := minimalHeightFamily (𝓕) 𝓓 hI (ct f) b w h
    ∀ g, ∀ᶠ t in atTop, inducingEllipticOperator Y (Z ∘ X) (u t) g =
      (s : ℂ) * (u t).val g + deriv (deriv (fun a => (u a).val g)) t) ∧
  ∀ᵐ y ∂(rankOneBoundaryMeasure 𝓓.hG hi hν hK),
    HasRadialL2Bound d₀ (rankOneBoundaryProfile (𝓓 := 𝓓) (hi := hi) (hν := hν) D α T₀ v f y)

variable
  {D : RelativeRootReflectionData i}
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T}
local notation "hI" => isIwasawaCompact_familyBot 𝓓.hG hi hν hK
local notation "Y" => InducingParabolic.ofStandard 𝓓 (𝓕) B hI
local notation "ω" => ArthurRelative.weight 𝓓.hG hi ν D Δ α
local notation "κ" => rankOneBoundaryMeasure 𝓓.hG hi hν hK

set_option quotPrecheck false in
local notation "hLevi" => (∀ Q : StandardIndex F G (𝓕).i (𝓕).ν,
  IsMaximalCompactSubgroup F ((𝓕).M Q)
    (𝓓.K.comap (AdelicGroupPoints.map F ((𝓕).M Q) G ((𝓕).l Q ≫ (𝓕).p Q)).toMonoidHom))

/-- Construct the radial family and its finite expansion, without choosing an
inducing parabolic or any exponential coefficients as additional inputs. -/
theorem HasRankOneHeightEquation.radialEquation (hM : hLevi)
    {T₀ v : V T} {d₀ s : ℝ} {x : E} {f : S} (hU : finiteLevel U ≤ 𝓓.K)
    (hf : RepresentsEigenrow 𝓓 X U x s f)
    (h : HasRankOneHeightEquation (𝓓 := 𝓓) (hi := hi) (hν := hν) D hK α X T₀ v d₀ s (evaluate F G f.val)) :
    HasRankOneRadialEquation (hi := hi) (hν := hν) D hK α Y X U T₀ v d₀ s
      (evaluate F G f.val) := by
  let φ := evaluate F G f.val
  let b : C := fun _ => ω T₀
  let w : C := fun _ => ω v
  obtain ⟨⟨ha, he⟩, hb⟩ := h
  let u := minimalHeightFamily (𝓕) 𝓓 hI (ct φ) b w ha
  obtain ⟨r, m, hr⟩ := minimalHeightFamily_radial (𝓕) 𝓓 hI ha hM
    (hf.constantTerm_automorphic (hi := hi) (hν := hν))
  have hval (y : normOneSubgroup F M₀ × 𝓓.K) (t : ℝ) :
      (Y).boundaryRestriction (u t).val y =
        rankOneBoundaryProfile (𝓓 := 𝓓) (hi := hi) (hν := hν) D α T₀ v φ y t := by
    have hc : b + t • w = fun _ => ω T₀ + ω v * t := by
      funext a
      change ω T₀ + t * ω v = _
      rw [mul_comm t]
    unfold u
    rw [minimalHeightFamily_boundary, hc]
    rfl
  refine ⟨r, inferInstance, fun j : r => j.val, m, u, hr, ?_, he, ?_, ?_⟩
  · intro t a ha' g
    have hk : ofFinite F G a ∈ 𝓓.K := hU ⟨a, ha', rfl⟩
    have hp : ∀ g, ct φ (g * ofFinite F G a) = ct φ g :=
      constantTerm_mul_right_of_invariant ∅ (hf.2.2.2.1 a ha')
    exact minimalHeightFamily_right (𝓕) 𝓓 hI ha hk hp t g
  · filter_upwards [hb] with y hy
    rw [funext (hval y)]
    exact hy
  · exact fun t _ => ae_of_all _ fun y => (hval y t).symm

/-- Trace class follows from normalized constant term estimates and differential
equations at each level with common line and growth parameter. -/
theorem canonicalTraceClass_of_rankOneHeightEquation (hs : InducedFormSmoothStatement)
    (hr : Δ = {α}) (hM : hLevi)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∃ (T₀ v : V T) (d₀ : ℝ), (∀ β ∈ Δ, 0 < eval T β v) ∧
      ∀ W : Submodule ℂ E, W ≤ residualPart 𝓓.hG → IsIrreducibleSubrepresentation π₀ W →
      ∀ x ∈ W, ‖x‖ = 1 → ∀ s : ℝ, 1 ≤ s → ∀ f : S, RepresentsEigenrow 𝓓 X U x s f →
        HasRankOneHeightEquation (𝓓 := 𝓓) (hi := hi) (hν := hν) D hK α X T₀ v d₀ s (evaluate F G f.val)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  refine canonicalTraceClass_of_rankOneRadialEquation (hi := hi) (hν := hν) (D := D) (hK := hK)
    hs hr Y hX ?_
  intro U hUc hU
  obtain ⟨T₀, v, d₀, hv, hw⟩ := h U hUc hU
  refine ⟨T₀, v, d₀, hv, ?_⟩
  intro W hW hir x hx hn s hs' f hf
  exact (hw W hW hir x hx hn s hs' f hf).radialEquation hM hU hf

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
