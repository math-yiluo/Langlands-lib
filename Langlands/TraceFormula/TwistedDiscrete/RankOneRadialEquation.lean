import Langlands.TraceFormula.TwistedDiscrete.RankOneRadialModes
import Langlands.TraceFormula.TwistedDiscrete.InducedRadialForms
import Langlands.TraceFormula.TwistedDiscrete.RadialFamilyEquation
import Langlands.TraceFormula.TwistedDiscrete.RadialExpansionBounds
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule

/-! # Rank-one trace class from a differential equation for a family of inducing forms -/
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

section Induction

variable {L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom] (Y : InducingParabolic 𝓓 L)

/-- The submodule realizing `IsForm` for the inducing parabolic. -/
abbrev inducingForms : Submodule ℂ (A → ℂ) :=
  squareIntegrableInducedForms Y.p Y.l Y.hK.isCompact 𝓓.rho 𝓓.hsmooth 𝓓.hcalc Y.iU

private def inducingSlice (a : Hf) : inducingForms Y →ₗ[ℂ] InfinitePlotSmoothFunctions F G where
  toFun f := adelicSmoothSlice (show Y.IsForm f.val from f.property).1.2.1 a
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Apply the elliptic element to the infinite slices of an inducing form. -/
def inducingEllipticOperator (X : Fin n → smoothModel F 𝓓.d) : inducingForms Y →ₗ[ℂ] (A → ℂ) :=
  LinearMap.pi fun g => (LinearMap.proj (infinite F G g)).comp
    ((InfinitePlotSmoothFunctions F G).subtype.comp
      ((plotSmoothEnvelopingAction F G 𝓓.hsmooth 𝓓.hcalc (ellipticElement 𝓓.hsmooth X)).comp
        (inducingSlice Y (finite F G g))))

theorem inducingEllipticOperator_apply (X : Fin n → smoothModel F 𝓓.d) (f : inducingForms Y) :
    inducingEllipticOperator Y X f =
      adelicSliceOperatorValue (show Y.IsForm f.val from f.property).1.2.1
        (plotSmoothEnvelopingAction F G 𝓓.hsmooth 𝓓.hcalc (ellipticElement 𝓓.hsmooth X)) := rfl

private theorem level_of_mem_span {u : ℝ → inducingForms Y} {x : inducingForms Y}
    (hx : x ∈ Submodule.span ℂ (Set.range u)) (g g' : A) (h : ∀ t, (u t).val g = (u t).val g') :
    x.val g = x.val g' := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact h t
  | zero => rfl
  | add x y _ _ hx hy => simp only [Submodule.coe_add, Pi.add_apply, hx, hy]
  | smul c x _ hx => simp only [Submodule.coe_smul, Pi.smul_apply, hx]

end Induction

local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "K∞" => 𝓓.K.comap ιi
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  {D : RelativeRootReflectionData i}
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {α : characterLattice T}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "M₀" => (𝓕).M (𝓕).bot
local notation "Δ" => simpleRelativeRoots i ν

variable {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "ct" => constantTerm F i ν ∅
local notation "z" => rankOneBoundaryPoint 𝓓.hG hi hν (K := 𝓓.K)
local notation "δ" => rankOneDensity 𝓓.hG hi hν
/-- A family of inducing forms extending the normalized constant term along the ray.
The scalar expansions are only assumed pointwise, with common rates and degree bound.
The elliptic equation is imposed on the full family. -/
def HasRankOneRadialEquation (D : RelativeRootReflectionData i)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K) (α : characterLattice T)
    (Y : InducingParabolic 𝓓 M₀) (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (T₀ v : V T) (d₀ s : ℝ) (f : A → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (r : J → ℂ) (m : ℕ) (u : ℝ → inducingForms Y),
    HasRadialFamily r m u ∧
    (∀ t, ∀ a ∈ U, ∀ g, (u t).val (g * ofFinite F G a) = (u t).val g) ∧
    (∀ g, ∀ᶠ t in atTop, inducingEllipticOperator Y (Z ∘ X) (u t) g =
      (s : ℂ) * (u t).val g + deriv (deriv (fun a => (u a).val g)) t) ∧
    (∀ᵐ y ∂(rankOneBoundaryMeasure 𝓓.hG hi hν hK),
      HasRadialL2Bound d₀ (fun t => Y.boundaryRestriction (u t).val y)) ∧
    ∀ t : ℝ, 0 < t → ∀ᵐ y ∂(rankOneBoundaryMeasure 𝓓.hG hi hν hK),
      let a := ArthurRelative.weight 𝓓.hG hi ν D Δ α T₀ + ArthurRelative.weight 𝓓.hG hi ν D Δ α v * t
      Real.sqrt (δ a) • ct f (z a y) = Y.boundaryRestriction (u t).val y

/-- Extract the supported modes, with the original level and smooth coefficient equations. -/
theorem HasRankOneRadialEquation.radialModes (hs : InducedFormSmoothStatement)
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    {T₀ v : V T} {d₀ s : ℝ} {f : A → ℂ}
    (h : HasRankOneRadialEquation (hi := hi) (hν := hν) D hK α Y X U T₀ v d₀ s f) :
    HasRankOneRadialModes (hi := hi) (hν := hν) D hK α Y R X U T₀ v d₀ s f := by
  classical
  obtain ⟨J, _, r, m, u, hu, hU, hE, hb, hf⟩ := h
  obtain ⟨b, hspan, hn, hexp, hrec⟩ := hu.exists_recurrence (inducingEllipticOperator Y (Z ∘ X)) hE
  let p := radialStrip r d₀
  have hchain (j : p) : HasRadialFormChain Y (Z ∘ X) s (r j) (fun k => (b j k).val) := by
    refine ⟨(mem_radialStrip.mp j.property).1, ⟨m + 1, fun k hk => ?_⟩,
      fun k => (b j k).property, fun k => ?_⟩
    · exact congrArg (fun w : inducingForms Y => w.val) (hn j k hk)
    · exact hrec j k
  choose x hx hsec using fun j => (hchain j).exists_sections Y R.right hs
  refine ⟨p, inferInstance, fun _ => m, fun j => r j, x, fun j k => (b j k).val,
    fun j => (mem_radialStrip.mp j.property).2.le, hx, hsec, ?_, ?_⟩
  · intro j a ha g
    exact level_of_mem_span Y (hspan j 0) _ _ fun t => hU t a ha g
  · intro t ht
    filter_upwards [hf t ht, hb] with y hy hy'
    have he : (fun t => Y.boundaryRestriction (u t).val y) =
        radialExpansion r (fun _ => m) (fun j k => Y.boundaryRestriction (b j k).val y) := hexp _
    rw [he] at hy'
    exact hy.trans ((congrFun he t).trans (hy'.restrict hu.1 t))

/-- The rank-one trace criterion stated entirely in terms of inducing families and
their differential equations, assuming smooth differentiation of inducing forms. -/
theorem canonicalTraceClass_of_rankOneRadialEquation (hs : InducedFormSmoothStatement)
    (hr : Δ = {α}) (Y : InducingParabolic 𝓓 M₀)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∃ (T₀ v : V T) (d₀ : ℝ), (∀ β ∈ Δ, 0 < eval T β v) ∧
      ∀ W : Submodule ℂ E, W ≤ residualPart 𝓓.hG → IsIrreducibleSubrepresentation π₀ W →
      ∀ x ∈ W, ‖x‖ = 1 → ∀ s : ℝ, 1 ≤ s → ∀ f : S, RepresentsEigenrow 𝓓 X U x s f →
        HasRankOneRadialEquation (hi := hi) (hν := hν) D hK α Y X U T₀ v d₀ s
           (evaluate F G f.val)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  obtain ⟨-, ⟨ρ, hρ⟩, hm⟩ := inducedRealization F G Y
  let Γ := parabolicQuotientSubgroup F Y.p Y.iU Y.l
  obtain ⟨⟨R, hR⟩, hnorm, _, hm'⟩ := hm hρ 1 (by exact continuous_const) Γ rfl (fun _ _ => rfl)
  let R₀ : Y.RealizedAction 1 Γ := ⟨ρ, hρ, R, hR, hm'⟩
  refine canonicalTraceClass_of_rankOneRadialModes (hi := hi) (hν := hν) (D := D) (hK := hK)
    hr Y R₀ hX ?_
  intro U hU hUK
  obtain ⟨T₀, v, d₀, hv, hf⟩ := h U hU hUK
  refine ⟨T₀, v, d₀, hv, ?_⟩
  intro W hW hir x hx hnx s hle f hrow
  exact HasRankOneRadialEquation.radialModes hs Y R₀ (hf W hW hir x hx hnx s hle f hrow)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
