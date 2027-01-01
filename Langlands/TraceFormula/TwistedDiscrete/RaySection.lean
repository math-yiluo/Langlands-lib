import Langlands.TraceFormula.TwistedDiscrete.MinimalTailSection
import Langlands.TraceFormula.TwistedDiscrete.RankOneSplitIntegral

/-! # Radial modifications of an automorphic function in a rank-one end -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped TensorProduct CategoryTheory.MonObj Pointwise InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "Γ" => parabolicRationalImage p₀
local notation "I" => ParabolicRationalCosets F p₀
local notation "Δ" => simpleRelativeRoots i ν
local notation "ht" => height hi hK hρ
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ ∅
open Langlands.Global.RestrictionSplitCentre
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (Standard.unipotentHom i ν ∅))
local notation "P" => parabolicRationalPeriodization p₀
local notation "ct" => constantTerm F i ν ∅

variable [IsAffine G.X.left]
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "J" => (𝓕).bot
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
local notation "z" => rankOneBoundaryPoint hG hi hν (K := K)
local notation "LI" => IsLocallyBoundedInvariant R

/-- Multiply the cutoff constant term by a scalar function of the ray coordinate. -/
def raySection (α : characterLattice T) (Tp v : V T) (f : A → ℂ) (r : ℝ → ℂ) (x : A) : ℂ :=
  r ((ω α (ht x) - ω α Tp) / ω α v) * κ Tp f x

/-- Keep `c` times the original function and add the periodized radial correction. -/
def rayExtension (α : characterLattice T) (Tp v : V T) (f : A → ℂ) (c : ℂ) (r : ℝ → ℂ)
    (x : A) : ℂ :=
  c * f x + P (raySection hG hi D hK hρ α Tp v f r) x

variable {hG hi D hK hρ} {Tp v : V T} {α : characterLattice T} {f : AdelicGroupPoints F G → ℂ}
local notation "σ" => raySection hG hi D hK hρ α Tp v f
local notation "extn" => rayExtension hG hi D hK hρ α Tp v f

include hν in
omit [IsAffine G.X.left] in
theorem raySection.isMinimal (hf : LI f) (r : ℝ → ℂ) :
    IsMinimalTailSection hG hi D hK hρ Tp (σ r) := by
  have hcut := chamberCutoff_properties hG hi hν D hK hρ (Set.empty_subset Δ) Tp
  refine ⟨fun x hx => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hx), ?_, ?_⟩
  · intro g hg x
    have hgr := (Idempotence.mem_parabolicRationalImage_iff ∅ g).mp hg
    have hh : ht (g * x) = ht x := by
      obtain ⟨w, rfl⟩ := hgr
      unfold height
      congr 1
      exact hK.height_rational_mul w x
    change r _ * (ct f (g * x) * χ Tp (g * x)) = r _ * (ct f x * χ Tp x)
    rw [hh, Idempotence.constantTerm_parabolicRational_mul hG hi hν (Set.empty_subset Δ) f hf.2.2 hg,
      hcut.2.2.1 g hgr]
  · intro n x
    rw [raySection, raySection, Idempotence.height_radical_mul hG hi hν hK hρ (Set.empty_subset Δ),
      Idempotence.cutoffKernel_radical_mul hG hi hν hK hρ D (Set.empty_subset Δ) Tp f hf.2.2]

omit [IsAffine G.X.left] in
/-- The defect of a pair of extensions is itself a periodized section.
Disjointness reduces all three sums to the same coset. -/
theorem rayExtension.sub_mul (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    (c : ℂ) (r s : ℝ → ℂ) (x : A) :
    extn c s x - c * extn 1 r x = P (σ (fun u => s u - c * r u)) x := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : I, ∀ b : I, b ≠ a → χ Tp ((b.out : R).val * x) = 0 := by
    by_cases he : ∃ a : I, χ Tp ((a.out : R).val * x) ≠ 0
    · obtain ⟨a, ha⟩ := he
      exact ⟨a, fun b hb => Classical.byContradiction fun hb' => hb (hd x b a hb' ha)⟩
    · exact ⟨Quotient.mk _ 1, fun b _ => Classical.byContradiction fun hb => he ⟨b, hb⟩⟩
  have hsum (p : ℝ → ℂ) : P (σ p) x = σ p ((a.out : R).val * x) :=
    tsum_eq_single a (fun b hb => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (ha b hb)))
  rw [rayExtension, rayExtension, hsum, hsum, hsum]
  simp only [raySection]
  ring

include hν in
omit [IsAffine G.X.left] in
/-- In the high region the extension has the prescribed multiplier on the
minimal constant term. -/
theorem rayExtension.constantTerm (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    (hf : LI f) (c : ℂ) (r : ℝ → ℂ) {x : A} (hx : χ Tp x = 1) :
    ct (extn c r) x = (c + r ((ω α (ht x) - ω α Tp) / ω α v)) * ct f x := by
  have hsec : IsMinimalTailSection hG hi D hK hρ Tp (σ r) := raySection.isMinimal hν hf r
  have hcut := chamberCutoff_properties hG hi hν D hK hρ (Set.empty_subset Δ) Tp
  have hn (n : N) : P (σ r) (n.val * x) = σ r x := by
    rw [hsec.periodization_eq hν hd (by rw [hcut.2.2.2 n x, hx]; exact one_ne_zero), hsec.2.2]
  let V₀ := SubgroupFunctor.range (Standard.unipotentHom i ν ∅)
  have hU := (Standard.parabolicStructure i ν hG hi hν ∅ (Set.empty_subset _)).2.2.1.1
  let : IsClosed (N : Set A) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G _
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V₀) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F _
      hU.smooth hU.connectedSpace hU.isUnipotent
  let d := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V₀
  let : IsProbabilityMeasure d :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V₀
  have hp : IsLocallyBoundedInvariant (Γ) f :=
    ⟨hf.1, hf.2.1, by rintro _ ⟨w, _, rfl⟩; exact hf.2.2 _ w.property⟩
  have hint : Integrable (fun y => f ((Quotient.out y : N).val * x)) d :=
    hasConstantTerm_of_locallyBoundedInvariant hG hi hν (Set.empty_subset Δ) hp x
  change (∫ y, (c * f ((Quotient.out y : N).val * x) + P (σ r) ((Quotient.out y : N).val * x)) ∂d) = _
  simp only [hn]
  rw [integral_add (hint.const_mul c) (integrable_const _), integral_const_mul, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, add_mul]
  change c * ct f x + r _ * (ct f x * χ Tp x) = _
  rw [hx, mul_one]

include hν in
theorem rayExtension.constantTerm_boundary (hr : Δ = {α}) (hv : 0 < ω α v)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) (hf : LI f) (c : ℂ) (r : ℝ → ℂ)
    {u : ℝ} (hu : 0 < u) (y : Y) :
    let x := ω α Tp + ω α v * u
    ct (extn c r) (z x y) = (c + r u) * ct f (z x y) := by
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  have hx : χ Tp (z (ω α Tp + ω α v * u) y) = 1 := by
    rw [cutoff_rankOneBoundaryPoint hG hi hν D hK hρ hr, ite_eq_left (lt_add_of_pos_right _ (mul_pos hv hu))]
  dsimp only
  rw [rayExtension.constantTerm hν hd hf c r hx,
    weight_rankOneBoundaryPoint hG hi hν D hK hρ hα, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hv.ne']

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
