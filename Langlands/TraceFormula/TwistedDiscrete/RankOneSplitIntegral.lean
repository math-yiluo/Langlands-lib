import Langlands.TraceFormula.TwistedDiscrete.RankOneUnfolding
import Langlands.Global.AdelicParabolicQuotientSplitIntegral
import Langlands.Global.AdelicTwistedPairingConvergence

/-! # The rank-one tail integral in one real coordinate -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant R
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "Δ" => simpleRelativeRoots i ν
local notation "ht" => height hi hK hρ
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "W" => minimalTailProduct hG hi D hK hρ
local notation "ct" => constantTerm F i ν ∅
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "J" => (𝓕).bot
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
set_option quotPrecheck false in
local notation "B" => (𝓕).relativeSimpleRoots J
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv J
set_option quotPrecheck false in
local notation "mG" => map F M G ((𝓕).l J ≫ (𝓕).p J)
local notation "hK₀" => isIwasawaCompact_familyBot hG hi hν hK

/-- The point at coroot coordinate `t`, norm-one Levi component `y.1` and compact component `y.2`. -/
def rankOneBoundaryPoint (t : ℝ) (y : Y) : A :=
  (𝓕).relativeSplitPoint J ((eB).symm (fun _ => t)) * (mG y.1.val * y.2.val)

/-- The modular factor for integration in the single coroot coordinate. -/
def rankOneDensity (t : ℝ) : ℝ :=
  ((𝓕).relativeSplitCoordinateDensity J (fun _ => t)).toReal

/-- Product measure on the Levi fundamental domain and the compact subgroup. -/
def rankOneBoundaryMeasure : Measure Y := (𝓕).leviCompactMeasure J hK₀

local notation "z" => rankOneBoundaryPoint hG hi hν (K := K)
local notation "dY" => rankOneBoundaryMeasure hG hi hν hK
local notation "δ" => rankOneDensity hG hi hν

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem mem_boundaryRoot {α : characterLattice T} : α ∈ B ↔ α ∈ Δ := by
  simp only [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset,
    StandardParabolicFamily.bot, Set.notMem_empty, not_false_eq_true, and_true]
  exact Iff.rfl

/-- The fundamental weight reads the real coordinate of the boundary point. -/
theorem weight_rankOneBoundaryPoint {α : characterLattice T} (hα : α ∈ Δ) (t : ℝ) (y : Y) :
    ω α (ht (z t y)) = t := by
  let a : B := ⟨α, (mem_boundaryRoot hG hi hν).mpr hα⟩
  let b := (eB).symm (fun _ => t)
  have hh : ht (z t y) = @HAdd.hAdd (V T) (V T) (V T) _
      ((𝓕).relativeSplitVector J (fun _ => t)) (ht (mG y.1.val)) := by
    have h := (𝓕).minimalHeight_chart J hK₀ 1 b y.1.val y.2.property
    rw [OneMemClass.coe_one, one_mul, mul_assoc, show eB b = (fun _ => t) from
      (eB).apply_symm_apply _] at h
    exact h
  have hv := (𝓕).relativeSplitVector_weight J (fun _ => t) a
  have hm := (𝓕).weightCoordinate_eq_zero_of_mem_corootSubspace J
    ((𝓕).minimalHeight_normOneLevi_mem J hK₀ y.1) a
  rw [(𝓕).weightCoordinate_eq_weight] at hv hm
  rw [hh, map_add, ArthurRelative.weight_eq_of_reflectionData hG hi hν D (𝓕).coroots
    Set.Subset.rfl hα]
  exact (congrArg₂ (· + ·) hv hm).trans (add_zero t)

/-- In relative rank one, the high minimal cutoff is the strict half-line in this coordinate. -/
theorem cutoff_rankOneBoundaryPoint {α : characterLattice T} (hr : Δ = {α})
    (Tp : V T) (t : ℝ) (y : Y) : χ Tp (z t y) = if ω α Tp < t then 1 else 0 := by
  classical
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  have he : (∀ β ∈ Δ \ (∅ : Set (characterLattice T)), 0 < ω β (ht (z t y) - Tp)) ↔ ω α Tp < t := by
    constructor
    · intro h
      have hp := h α ⟨hα, Set.notMem_empty _⟩
      rwa [map_sub, weight_rankOneBoundaryPoint hG hi hν D hK hρ hα, sub_pos] at hp
    · intro h β hβ
      have hb : β = α := Set.mem_singleton_iff.mp (hr ▸ hβ.1)
      rwa [hb, map_sub, weight_rankOneBoundaryPoint hG hi hν D hK hρ hα, sub_pos]
  rw [chamberCutoff, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
  simp only [he, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, Int.cast_one]

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem integral_single_coordinate {α : characterLattice T} (hr : Δ = {α})
    (f : (B → ℝ) → ℂ) : (∫ x, f x) = ∫ t : ℝ, f (fun _ => t) := by
  let a : B := ⟨α, (mem_boundaryRoot hG hi hν).mpr (hr.symm ▸ Set.mem_singleton α)⟩
  let ft : Fintype (↥B) := inferInstance
  let : Unique (↥B) := ⟨⟨a⟩, fun b => Subtype.ext (Set.mem_singleton_iff.mp
    (hr ▸ (mem_boundaryRoot hG hi hν).mp b.property))⟩
  have h := ((volume_preserving_funUnique (↥B) ℝ).symm.integral_comp' f).symm
  rw [show (Unique.fintype : Fintype (↥B)) = ft from Subsingleton.elim _ _] at h
  exact h

/-- A single positive Haar normalization works simultaneously for all truncation parameters
and all pairs. The integration starts at the fundamental weight of the parameter. -/
theorem exists_rankOneSplitIntegral {α : characterLattice T} (hr : Δ = {α}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Tp : V T) (S : Submodule ℂ E) [CompleteSpace S],
      IsCanonicalTruncation hG hi D hK hρ Tp S → HasDisjointMinimalCutoff hG hi D hK hρ Tp →
      ∀ (u v : E) (f g : A → ℂ), LI f → LI g →
        (U u : Q → ℂ) =ᵐ[m] normOneRationalRestriction f →
        (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction g →
        ⟪u - S.starProjection u, v - S.starProjection v⟫_ℂ =
          (c : ℂ) * ∫ t in Set.Ioi (ω α Tp), (δ t : ℂ) *
            ∫ y, star (ct f (z t y)) * ct g (z t y) ∂dY := by
  obtain ⟨c, hc, h⟩ := (𝓕).exists_integral_parabolicQuotient_eq_split J hK₀
  refine ⟨c, hc, ?_⟩
  intro Tp S _ hS hd u v f g hf hg hu hv
  obtain ⟨hint, heq⟩ := hS.unfold_tail_pairing hν hr hd hf hg hu hv
  obtain ⟨hm, hP, hN⟩ := minimalTailProduct_properties hG hi hν D hK hρ Tp hf hg
  have hN' : ∀ (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU J ≫ (𝓕).p J))) (x : A), W Tp f g (n.val * x) = W Tp f g x := by
    have hu' : (𝓕).iU J ≫ (𝓕).p J = Standard.unipotentHom i ν ∅ :=
      Standard.unipotentToParabolic_comp i ν ∅
    rw [hu']
    exact hN
  have hs := (h (W Tp f g) hm hP hN' hint).2
  refine heq.trans (hs.trans ?_)
  congr 1
  rw [integral_single_coordinate hG hi hν hr, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change (δ t : ℂ) * (∫ y, W Tp f g (z t y) ∂dY) = _
  have hw (y : Y) : W Tp f g (z t y) =
      star (ct f (z t y) * χ Tp (z t y)) * (ct g (z t y) * χ Tp (z t y)) := rfl
  by_cases ht' : ω α Tp < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht')]
    simp only [hw, cutoff_rankOneBoundaryPoint hG hi hν D hK hρ hr, ite_eq_left ht', mul_one]
  · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht')]
    simp only [hw, cutoff_rankOneBoundaryPoint hG hi hν D hK hρ hr, ite_eq_right ht', mul_zero,
      integral_zero]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
