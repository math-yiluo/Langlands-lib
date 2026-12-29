import Langlands.TraceFormula.TwistedDiscrete.RankOneUnfolding

/-! # Unfolding one side of an Arthur tail pairing in arbitrary rank -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
variable
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "Δ" => simpleRelativeRoots i ν
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant R
local notation "Λ" => truncation hG hi D hK hρ
open scoped Classical ComplexConjugate
local notation "Δf" => simpleFinset ν hG hi
local notation "J" => Finset (characterLattice T)
local notation "proper" => (Finset.erase (Finset.powerset Δf) Δf)
local notation "p(" S ")" => Standard.parabolicHom i ν (S : Set (characterLattice T))
local notation "Γp(" S ")" => parabolicRationalNormOneSubgroup p(S)
local notation "dP(" S ")" => LeftCosetSpace.haarQuotientMeasure Γp(S) (isDiscrete_parabolicRationalNormOneSubgroup p(S))
local notation "κ(" S ")" => Idempotence.cutoffKernel hG hi D hK hρ (S : Set (characterLattice T))
local notation "σ(" S ")" => (-1 : ℂ) ^ (Finset.card Δf - Finset.card S)

/-- The absolute integrability needed to unfold each proper term separately. -/
def HasIntegrableCutoffPairings (Tp : V T) (f g : A → ℂ) : Prop :=
  ∀ S ∈ proper, Integrable (fun q : LeftCosetSpace Γp(S) =>
    κ(S) Tp g q.out.val * conj (f q.out.val)) dP(S)

omit [IsAffine G.X.left] in
include hν in
/-- Remove the whole-group term before periodizing the proper terms. -/
theorem sub_truncation_eq_proper_sum (Tp : V T) {g : A → ℂ}
    (hg : ∀ a ∈ R, ∀ x, g (a * x) = g x) (x : A) :
    g x - Λ Tp g x = ∑ S ∈ proper, -σ(S) * parabolicRationalPeriodization p(S) (κ(S) Tp g) x := by
  let F₀ := fun S : J => σ(S) * parabolicRationalPeriodization p(S) (κ(S) Tp g) x
  have htop : F₀ Δf = g x := by
    dsimp only [F₀]
    rw [Nat.sub_self, pow_zero, one_mul, coe_simpleFinset hG hi]
    exact tsum_cutoffKernel_full_eq hG hi hν D hK hρ Tp hg x
  have hsum : Λ Tp g x = (∑ S ∈ proper, F₀ S) + F₀ Δf :=
    (Finset.sum_erase_add _ F₀ (Finset.mem_powerset.mpr (Finset.Subset.refl _))).symm
  rw [hsum, htop, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub]
  simp only [neg_mul, Finset.sum_neg_distrib, F₀]

omit [IsAffine G.X.left] in
include hν in
/-- Measurability and rational invariance of the section to be periodized. -/
theorem properCutoff_properties (Tp : V T) {g : A → ℂ} (hg : LI g) {S : J} (hS : S ∈ proper) :
    Measurable (κ(S) Tp g) ∧ IsLeftInvariantUnder F G (rationalImage F p(S)) (κ(S) Tp g) := by
  refine ⟨Idempotence.cutoffKernel_measurable hG hi hν D hK hρ _ Tp g hg, ?_⟩
  have hsub : (S : Set (characterLattice T)) ⊆ Δ := fun _ ha =>
    (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)) ha)
  intro r hr x
  have hc := chamberCutoff_properties hG hi hν D hK hρ hsub Tp
  let χ := chamberCutoff hG hi D hK hρ (S : Set (characterLattice T)) Tp
  change constantTerm F i ν S g (r * x) * χ (r * x) = constantTerm F i ν S g x * χ x
  rw [Idempotence.constantTerm_parabolicRational_mul hG hi hν hsub g hg.2.2
    ((Idempotence.mem_parabolicRationalImage_iff _ r).mpr hr)]
  exact congrArg (_ * ·) (hc.2.2.1 r hr x)

variable {hG hi D hK hρ} {Tp : V T} {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  [CompleteSpace W]

include hν in
/-- Unfold against an untruncated first row. The parabolic supports can overlap. -/
theorem IsCanonicalTruncation.unfold_one_side (hW : IsCanonicalTruncation hG hi D hK hρ Tp W)
    {u v : E} {f g : A → ℂ} (hf : LI f) (hg : LI g)
    (hu : (U u : Q → ℂ) =ᵐ[m] normOneRationalRestriction f)
    (hv : (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction g)
    (hI : HasIntegrableCutoffPairings hG hi D hK hρ Tp f g) :
    ⟪u, v - W.starProjection v⟫_ℂ = ∑ S ∈ proper, -σ(S) *
      ∫ q : LeftCosetSpace Γp(S), κ(S) Tp g q.out.val * conj (f q.out.val) ∂dP(S) := by
  let b (S : J) (q : Q) := parabolicRationalPeriodization p(S) (κ(S) Tp g) q.out.val * conj (f q.out.val)
  have hpair (S : J) (hS : S ∈ proper) : Integrable (b S) m ∧
      (∫ q, b S q ∂m) = ∫ q : LeftCosetSpace Γp(S), κ(S) Tp g q.out.val * conj (f q.out.val) ∂dP(S) := by
    have hp := properCutoff_properties hG hi hν D hK hρ Tp hg hS
    exact integral_parabolicRationalPeriodization_mul_conj p(S) _ _ hp.1 hf.1 hp.2 hf.2.2 (hI S hS)
  have htail : (U (v - W.starProjection v) : Q → ℂ) =ᵐ[m]
      fun q => g q.out.val - Λ Tp g q.out.val := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hv.sub (hW.apply_restriction hν hg hv))
  rw [← (U).inner_map_map, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ q, ∑ S ∈ proper, -σ(S) * b S q ∂m := by
      apply integral_congr_ae
      filter_upwards [hu, htail] with q hq ht
      change U u q = f q.out.val at hq
      rw [RCLike.inner_apply', hq, ht, sub_truncation_eq_proper_sum hG hi hν D hK hρ Tp hg.2.2,
        mul_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => mul_assoc _ _ _
    _ = _ := by
      rw [integral_finsetSum _ (fun S hS => (hpair S hS).1.const_mul _)]
      exact Finset.sum_congr rfl fun S hS => by rw [integral_const_mul, (hpair S hS).2]

/-- The proper standard parabolics omitting exactly one simple root. -/
def maximalCutoffFaces (ν : cocharacterLattice T) (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) : Finset J :=
  let roots := simpleFinset ν hG hi
  roots.powerset.erase roots |>.filter fun S => roots.card - S.card = 1

include hν in
/-- When the smaller constant terms vanish, each remaining summand occurs with
positive sign. Integrability is required only at maximal proper parabolics. -/
theorem IsCanonicalTruncation.unfold_maximal (hW : IsCanonicalTruncation hG hi D hK hρ Tp W)
    {u v : E} {f g : A → ℂ} (hf : LI f) (hg : LI g)
    (hu : (U u : Q → ℂ) =ᵐ[m] normOneRationalRestriction f)
    (hv : (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction g)
    (hz : ∀ S ∈ proper, (Δf).card - S.card ≠ 1 → ∀ x, constantTerm F i ν S g x = 0)
    (hI : ∀ S ∈ maximalCutoffFaces ν hG hi, Integrable (fun q : LeftCosetSpace Γp(S) =>
      κ(S) Tp g q.out.val * conj (f q.out.val)) dP(S)) :
    ⟪u, v - W.starProjection v⟫_ℂ = ∑ S ∈ maximalCutoffFaces ν hG hi,
      ∫ q : LeftCosetSpace Γp(S), κ(S) Tp g q.out.val * conj (f q.out.val) ∂dP(S) := by
  have hzero (S : J) (hS : S ∈ proper) (hn : S ∉ maximalCutoffFaces ν hG hi) (x : A) :
      κ(S) Tp g x = 0 := by
    have hne : (Δf).card - S.card ≠ 1 := fun he => hn (Finset.mem_filter.mpr ⟨hS, he⟩)
    rw [Idempotence.cutoffKernel, hz S hS hne, zero_mul]
  have hint : HasIntegrableCutoffPairings hG hi D hK hρ Tp f g := by
    intro S hS
    by_cases hm : S ∈ maximalCutoffFaces ν hG hi
    · exact hI S hm
    simp only [hzero S hS hm, zero_mul]
    exact integrable_zero _ _ _
  rw [hW.unfold_one_side hν hf hg hu hv hint]
  have hsub : maximalCutoffFaces ν hG hi ⊆ proper := Finset.filter_subset _ _
  refine (Finset.sum_subset hsub ?_).symm.trans (Finset.sum_congr rfl ?_)
  · intro S hS hn
    simp only [hzero S hS hn, zero_mul, integral_zero, mul_zero]
  · intro S hS
    have hc : (Δf).card - S.card = 1 := (Finset.mem_filter.mp hS).2
    rw [hc, pow_one, neg_neg, one_mul]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
