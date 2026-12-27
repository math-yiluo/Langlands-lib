import Langlands.TraceFormula.TwistedDiscrete.RankOneFormModes
import Langlands.TraceFormula.TwistedDiscrete.InducedBoundaryMap
import Langlands.TraceFormula.TwistedDiscrete.RadialEigenchain

/-! # From polynomial radial expansions to boundary eigen-sections -/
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

section Sections

variable {L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom] {Y : InducingParabolic 𝓓 L}
  {Γ : Subgroup (AdelicGroupPoints F G)} (R : Y.RealizedAction 1 Γ)

include R in
private theorem section_sum {J : Type} (p : Finset J) {x : J → Y.Space} {φ : J → A → ℂ}
    (h : ∀ j, Y.IsSection (x j) (φ j)) : Y.IsSection (∑ j ∈ p, x j) (∑ j ∈ p, φ j) := by
  choose w hw he using fun j => (R.model.graph _ _).mpr (h j)
  apply (R.model.graph _ _).mp
  refine ⟨∑ j ∈ p, w j, ?_, ?_⟩
  · simp only [Submodule.coe_sum, hw]
  · rw [map_sum]
    simp only [Submodule.coe_sum, he, MonoidHom.one_apply, Circle.coe_one, one_mul]

include R in
private theorem section_zero {x : Y.Space} {φ : A → ℂ} (h : Y.IsSection x φ)
    (hx : x = 0) : φ = 0 := by
  obtain ⟨w, hw, he⟩ := (R.model.graph _ _).mpr h
  have hw' : w = 0 := Subtype.ext (hw.trans hx)
  simpa only [hw', map_zero, Submodule.coe_zero, MonoidHom.one_apply, Circle.coe_one, one_mul]
    using he.symm

private theorem radial_term {X : Fin n → smoothModel F 𝓓.d} {s : ℝ} {r : ℂ}
    {x : ℕ → Y.Space} {φ : ℕ → A → ℂ}
    (h : HasRadialEigenchain 𝓓.hsmooth X R.ρ s r x) (hφ : ∀ k, Y.IsSection (x k) (φ k))
    (N : ℕ) (t : ℝ) (g : A) :
    Complex.exp (-r * t) * (∑ k ∈ Finset.range (N + 1), (t : ℂ) ^ k / k.factorial * φ k g) =
      Real.exp (-r.re * t) • φ 0 g := by
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    by_cases hx : x 0 = 0
    · simp [section_zero R (hφ 0) hx]
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      h.real_rate R.right.norm hx]
  · intro k _ hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [section_zero R (hφ _) (h.vanish R.right.norm l), Pi.zero_apply, mul_zero]
  · simp

end Sections

private theorem group_by_rate {J V : Type} [Fintype J] [AddCommMonoid V] [Module ℝ V]
    (d : J → ℝ) (b : J → V) (s t : ℝ) (hd : ∀ j, 0 < d j) :
    let q := fun j => s + d j ^ 2
    let p := Finset.univ.image q
    (∑ u : p, Real.exp (-Real.sqrt (u.val - s) * t) • (∑ j with q j = u.val, b j)) =
      ∑ j, Real.exp (-d j * t) • b j := by
  classical
  intro q p
  let f (u : ℝ) := Real.exp (-Real.sqrt (u - s) * t) • (∑ j with q j = u, b j)
  rw [Finset.sum_coe_sort p f]
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := p) (g := q)
    (fun j hj => Finset.mem_image_of_mem q hj) (fun j => Real.exp (-d j * t) • b j))
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [f]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← (Finset.mem_filter.mp hj).2, show q j = s + d j ^ 2 from rfl, add_sub_cancel_left,
    Real.sqrt_sq (hd j).le]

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
local notation "B" => Lp ℂ 2 (rankOneBoundaryMeasure 𝓓.hG hi hν hK)

variable {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "ct" => constantTerm F i ν ∅
local notation "z" => rankOneBoundaryPoint 𝓓.hG hi hν (K := 𝓓.K)
local notation "dY" => rankOneBoundaryMeasure 𝓓.hG hi hν hK
local notation "δ" => rankOneDensity 𝓓.hG hi hν

/-- Finite polynomial exponential expansion with complex rates of positive real
part and the coefficient equations in the induced Hilbert space. -/
def HasRankOneRadialModes (D : RelativeRootReflectionData i)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K) (α : characterLattice T)
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (T₀ v : V T) (d₀ s : ℝ) (f : A → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (N : J → ℕ) (r : J → ℂ) (x : J → ℕ → Y.Space)
    (φ : J → ℕ → A → ℂ), (∀ j, (r j).re ≤ d₀) ∧
    (∀ j, HasRadialEigenchain 𝓓.hsmooth (Z ∘ X) R.ρ s (r j) (x j)) ∧
    (∀ j k, Y.IsSection (x j k) (φ j k)) ∧
    (∀ j, ∀ u ∈ U, ∀ g, φ j 0 (g * ofFinite F G u) = φ j 0 g) ∧
    ∀ t : ℝ, 0 < t → ∀ᵐ y ∂(rankOneBoundaryMeasure 𝓓.hG hi hν hK),
      let a := ArthurRelative.weight 𝓓.hG hi ν D Δ α T₀ + ArthurRelative.weight 𝓓.hG hi ν D Δ α v * t
      Real.sqrt (δ a) • ct f (z a y) = ∑ j, Complex.exp (-r j * t) *
        ∑ k ∈ Finset.range (N j + 1), (t : ℂ) ^ k / k.factorial * Y.boundaryRestriction (φ j k) y

/-- Polynomial factors vanish and modes with coincident thresholds can be grouped. -/
theorem HasRankOneRadialModes.eigenModes (Y : InducingParabolic 𝓓 M₀)
    {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ) {T₀ v : V T} {d₀ s : ℝ} {f : A → ℂ}
    (h : HasRankOneRadialModes (hi := hi) (hν := hν) D hK α Y R X U T₀ v d₀ s f) :
    HasBoundaryEigenModes (hi := hi) (hν := hν) D hK α Y R X U T₀ v d₀ s f := by
  classical
  obtain ⟨J, _, N, r, x, φ, hr, he, hφ, hU, hf⟩ := h
  let : CompactSpace (NormOneRationalQuotient F M₀) := (𝓕).compactSpace_normOneRationalQuotient_bot
  obtain ⟨L, hL⟩ := Y.exists_boundaryRestriction
  let d (j : J) := (r j).re
  let q (j : J) := s + d j ^ 2
  let p := Finset.univ.image q
  let W (u : ℝ) := Finset.univ.filter fun j => q j = u
  let b (j : J) : B := L (x j 0)
  have hd (j : J) : 0 < d j := (he j).1
  have hsqrt (j : J) : Real.sqrt (q j - s) = d j := by
    rw [show q j = s + d j ^ 2 from rfl, add_sub_cancel_left, Real.sqrt_sq (hd j).le]
  have hrate (u : p) : 0 < Real.sqrt (u.val - s) ∧ Real.sqrt (u.val - s) ≤ d₀ ∧
      s + Real.sqrt (u.val - s) ^ 2 = u.val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp u.property
    rw [← hj, hsqrt]
    exact ⟨hd j, hr j, rfl⟩
  refine ⟨p, fun u => Real.sqrt (u.val - s), fun u => ∑ j ∈ W u.val, b j,
    ⟨fun u => (hrate u).1, ?_⟩, fun u => (hrate u).2.1, fun u => (hrate u).2.2, ?_⟩
  · intro t ht
    have hgroup := group_by_rate d b s t hd
    dsimp only at hgroup
    dsimp only [W, q, p]
    rw [hgroup]
    have hb : ∀ᵐ y ∂dY, ∀ j, (Real.exp (-d j * t) • b j : B) y =
        Real.exp (-d j * t) • Y.boundaryRestriction (φ j 0) y := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [Lp.coeFn_smul (Real.exp (-d j * t)) (b j), hL (hφ j 0)] with y hy hy'
      exact hy.trans (congrArg (Real.exp (-d j * t) • ·) hy')
    filter_upwards [hf t ht, Lp.coeFn_finsetSum Finset.univ (fun j => Real.exp (-d j * t) • b j),
      hb] with y hy hy' hy''
    refine hy.trans (Eq.trans ?_ hy'.symm)
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy'' j]
    exact radial_term R (he j) (hφ j) (N j) t _
  · intro u
    have hsec := section_sum R (W u.val) (x := fun j => x j 0) (φ := fun j => φ j 0)
      (fun j => hφ j 0)
    refine ⟨_, _, hsec, ?_, ?_, ?_⟩
    · have hres := hL hsec
      rw [map_sum] at hres
      exact hres
    · intro k hk g
      simp only [Finset.sum_apply, hU _ _ hk]
    · apply (smoothEigenblock 𝓓.hsmooth (Z ∘ X) R.ρ (u.val : ℂ)).sum_mem
      intro j hj
      rw [← (Finset.mem_filter.mp hj).2]
      exact (he j).eigenrow R.right.norm

/-- Rank-one trace class under polynomial expansions with radial coefficient equations. -/
theorem canonicalTraceClass_of_rankOneRadialModes (hr : Δ = {α})
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∃ (T₀ v : V T) (d₀ : ℝ), (∀ β ∈ Δ, 0 < eval T β v) ∧
      ∀ W : Submodule ℂ E, W ≤ residualPart 𝓓.hG → IsIrreducibleSubrepresentation π₀ W →
      ∀ x ∈ W, ‖x‖ = 1 → ∀ s : ℝ, 1 ≤ s → ∀ f : S, RepresentsEigenrow 𝓓 X U x s f →
        HasRankOneRadialModes (hi := hi) (hν := hν) D hK α Y R X U T₀ v d₀ s
           (evaluate F G f.val)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  refine canonicalTraceClass_of_rankOneFormModes (hi := hi) (hν := hν) (D := D) (hK := hK)
    hr Y R hX ?_
  intro U hU hUK
  obtain ⟨T₀, v, d₀, hv, hf⟩ := h U hU hUK
  refine ⟨T₀, v, d₀, hv, ?_⟩
  intro W hW hir x hx hnx s hs f hrow
  exact HasRankOneRadialModes.eigenModes Y R (hf W hW hir x hx hnx s hs f hrow)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
