import Langlands.TraceFormula.TwistedDiscrete.RankOneUnfolding

/-! # Periodized sections in the kernel of rank-one truncation -/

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
local notation "Δf" => simpleFinset ν hG hi
local notation "ht" => height hi hK hρ
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "Λ" => truncation hG hi D hK hρ
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ ∅
open Langlands.Global.RestrictionSplitCentre
local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (Standard.unipotentHom i ν ∅))
local notation "P" => parabolicRationalPeriodization p₀
local notation "ct" => constantTerm F i ν ∅

/-- A section for the minimal parabolic, supported above the truncation
height and constant on the left adelic unipotent orbits. -/
def IsMinimalTailSection (Tp : V T) (φ : A → ℂ) : Prop :=
  (∀ x, χ Tp x = 0 → φ x = 0) ∧ (∀ r ∈ Γ, ∀ x, φ (r * x) = φ x) ∧
    ∀ n : N, ∀ x, φ (n.val * x) = φ x

variable {hG hi D hK hρ} {Tp : V T} {φ : AdelicGroupPoints F G → ℂ}

include hν in
/-- On the open cutoff region the identity coset gives the entire sum. -/
theorem IsMinimalTailSection.periodization_eq (h : IsMinimalTailSection hG hi D hK hρ Tp φ)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) {x : A} (hx : χ Tp x ≠ 0) :
    P φ x = φ x := by
  let a : I := Quotient.mk _ (1 : R)
  have hm : (a.out : R).val ∈ Γ := by
    have he : QuotientGroup.rightRel (parabolicRationalSubgroup F p₀) (1 : R) (a.out : R) :=
      Quotient.exact (Quotient.out_eq a).symm
    rw [QuotientGroup.rightRel_apply, inv_one, mul_one,
      mem_parabolicRationalSubgroup_iff_mem_parabolicRationalImage] at he
    exact he
  have hcut := chamberCutoff_properties hG hi hν D hK hρ (Set.empty_subset Δ) Tp
  have ha : χ Tp ((a.out : R).val * x) ≠ 0 := by
    rw [hcut.2.2.1 _ ((Idempotence.mem_parabolicRationalImage_iff ∅ _).mp hm)]
    exact hx
  unfold parabolicRationalPeriodization
  rw [tsum_eq_single a, h.2.1 _ hm]
  intro b hb
  exact h.1 _ (Classical.byContradiction fun hn => hb (hd x b a hn ha))

include hν in
/-- The minimal cutoff kernel recovers the inducing section everywhere. -/
theorem IsMinimalTailSection.cutoffKernel_eq (h : IsMinimalTailSection hG hi D hK hρ Tp φ)
    (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp) : κ Tp (P φ) = φ := by
  funext x
  change ct (P φ) x * χ Tp x = φ x
  by_cases hx : χ Tp x = 0
  · rw [hx, mul_zero, h.1 _ hx]
  have h1 : χ Tp x = 1 := by
    rw [chamberCutoff, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl] at hx ⊢
    split
    · simp
    · next hneg => rw [ite_eq_right hneg] at hx; simp at hx
  rw [h1, mul_one]
  have hcut := chamberCutoff_properties hG hi hν D hK hρ (Set.empty_subset Δ) Tp
  have hn (n : N) : P φ (n.val * x) = φ x := by
    rw [h.periodization_eq hν hd (by rw [hcut.2.2.2 n x]; exact hx), h.2.2]
  let V₀ := SubgroupFunctor.range (Standard.unipotentHom i ν ∅)
  have hU := (Standard.parabolicStructure i ν hG hi hν ∅ (Set.empty_subset _)).2.2.1.1
  let : IsClosed (N : Set A) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G _
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V₀) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F _
      hU.smooth hU.connectedSpace hU.isUnipotent
  let : IsProbabilityMeasure (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V₀) :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V₀
  change (∫ y, P φ ((Quotient.out y : N).val * x)
    ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V₀) = φ x
  simp only [hn, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

include hν in
/-- In rank one the periodization is removed by Arthur truncation. -/
theorem IsMinimalTailSection.truncation_eq_zero (h : IsMinimalTailSection hG hi D hK hρ Tp φ)
    {α : characterLattice T} (hr : Δ = {α}) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    (hinv : ∀ r ∈ R, ∀ x, P φ (r * x) = P φ x) : Λ Tp (P φ) = 0 := by
  funext x
  have he := sub_truncation_eq_tsum hG hi hν D hK hρ hr Tp (P φ) hinv x
  rw [h.cutoffKernel_eq hν hd] at he
  change P φ x - Λ Tp (P φ) x = P φ x at he
  exact sub_eq_self.mp he

variable [IsAffine G.X.left]
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "U" => canonicalNormOnePullback hG

include hν in
/-- A square-integrable periodization of a minimal tail section represents a
vector orthogonal to the corresponding canonical projection range. -/
theorem IsMinimalTailSection.mem_orthogonal (h : IsMinimalTailSection hG hi D hK hρ Tp φ)
    {α : characterLattice T} (hr : Δ = {α}) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    {S : Submodule ℂ E} [CompleteSpace S] (hS : IsCanonicalTruncation hG hi D hK hρ Tp S)
    (hf : IsLocallyBoundedInvariant R (P φ)) {e : E}
    (he : (U e : Q → ℂ) =ᵐ[m] normOneRationalRestriction (P φ)) : e ∈ Sᗮ := by
  have hzero : S.starProjection e = 0 := by
    apply (U).injective
    rw [map_zero]
    apply Lp.ext
    have hp := hS.apply_restriction hν hf he
    rw [h.truncation_eq_zero hν hr hd hf.2.2] at hp
    exact hp.trans (Lp.coeFn_zero _ _ _).symm
  simpa only [hzero, sub_zero] using S.sub_starProjection_mem_orthogonal e

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
