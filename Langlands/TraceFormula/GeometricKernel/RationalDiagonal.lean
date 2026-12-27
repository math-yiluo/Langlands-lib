import Langlands.TraceFormula.GeometricKernel.KernelFamily
import Langlands.TraceFormula.GeometricKernel.RationalSupport
import Langlands.TraceFormula.GeometricKernel.BoundednessProof
import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-! # Compact support of the signed rational diagonal on the canonical quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "H" => RestrictionSplitCentre.canonicalRationalSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "X" => RestrictionSplitCentre.CanonicalQuotient F G
local notation "Δ₀" => simpleFinset ν hG hi

open Endoscopy.Truncation RepresentationGrowth Automorphic.GroupSchemeFunctions
open RestrictionSplitCentre (exists_canonicalSubgroup_mul_projection)

/-- Signed truncation of the sum over rational parabolic points. -/
def rationalDiagonal (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) : A → ℂ :=
  familyDiagonal hG hi D b hK hρ p
    (fun I => rationalKernel hG i ν (roots b.perm I) θ ω f s)

/-- Evaluation of the rational diagonal at quotient representatives. -/
def quotientRationalDiagonal (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (q : X) : ℂ :=
  rationalDiagonal hG hi D b hK hρ p ω f s q.out

include hν in
set_option maxHeartbeats 900000 in
theorem rationalDiagonal_descent (hb : b.Transports) (p : V T)
    (ω : A →* Circle) (hω : Continuous ω) (hΓ : ∀ g ∈ Γ, ω g = 1) (hZ : ∀ z ∈ Z, ω z = 1)
    (f : A → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) (o : Classes θ) :
    let k := rationalDiagonal hG hi D b hK hρ p ω f o.val
    let kX := quotientRationalDiagonal hG hi D b hK hρ p ω f o.val
    IsLocallyBoundedInvariant H k ∧ Measurable kX ∧
    ∀ x : A, kX (LeftCosetSpace.mk H x) = k x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have ht : KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  obtain ⟨C,hC,hfC⟩ := ht.support
  refine familyDiagonal_descent hG hi hν D b hK hρ p
    (fun I => rationalKernel hG i ν (roots b.perm I) θ ω f o.val) ?_ ?_ ?_
  · intro I
    let τ := adelicPointsIso F θ
    have h := ParabolicDescent.summable_continuous_rationalSum (s := o.val) (θ := τ)
      (parabolic_le_rational i ν (roots b.perm I)) hω ht.continuous
      (fun _ _ hL hM => KernelFinitenessProof.finite_support hG hC hfC τ.continuous hL hM)
    exact h.2.comp (show Continuous (fun v : A × A => (v.1,v.2,(1 : A))) from
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  · exact fun I _ ht x => rationalKernel_mul hG hi hν b hb I o hΓ ht x x
  · intro I z hz x
    obtain ⟨-,-,-,-,-,-,-,-,hθZ,-⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
    have hfZ (a : A) (ha : a ∈ Z) (g : A) : average hG f (a * g) = average hG f g := by
      simpa using ht.character ⟨a,ha⟩ g
    exact ParabolicDescent.rationalSum_central (P := parabolic i ν (roots b.perm I))
      (s := o.val) (θ := (adelicPointsIso F θ).toMulEquiv)
      (RestrictionSplitCentre.canonicalSubgroup_le_center F G) (fun w hw => (hθZ w).mpr hw)
      hZ hfZ ⟨z,hz⟩ ⟨z,hz⟩ x x 1

variable (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (T₁ : V T)

include hν hC in
set_option maxHeartbeats 1100000 in
/-- One compact set contains the contributing norm-one points in every
truncated Siegel set, uniformly for tests supported in `Ω` and all masks. -/
theorem rationalRelativeKernel_compact (hθ : FixesPair i ν θ) (hb : b.Transports)
    (p : V T) (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ E : Set A, IsCompact E ∧ ∀ (ω : A →* Circle) (f : A → ℂ), tsupport f ⊆ Ω →
    ∀ (s : Set A) (Q : Finset (characterLattice T)), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ x ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p, x ∈ normOneSubgroup F G →
    rationalRelativeKernel hG hi D b hK hρ Q p ω f s x ≠ 0 → x ∈ E := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨B,hB,hbound⟩ := rationalRelativeKernel_support hG hi hν D b hK hρ hθ hb C hC T₁ p Ω hΩ
  obtain ⟨_, σ, hσ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  let hsm := hG.smoothDimension_spec
  obtain ⟨N, ρ, hN, hclosed, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup σ hσ hsm
    (adelicDifferentialCommutator_of_smooth F G hsm)
  obtain ⟨M,κ,-,-,hh⟩ := exists_siegel_height_bound hG hi hν hK hρ C hC ρ hN
  refine ⟨adelicHeight F G ρ ⁻¹' Set.Icc 1 (M * Real.exp (κ * B)),
    (isProperMap_adelicHeight F G ρ hN hclosed).isCompact_preimage isCompact_Icc, ?_⟩
  intro ω f hf s Q hQ x hx hn hx'
  exact ⟨one_le_adelicHeight F G ρ hN x,
    hh x (mem_siegelSet_empty hi hK hρ C hx.1) hn B hB.le (hbound ω f hf s Q hQ x hx hn hx')⟩

include hν hC in
set_option maxHeartbeats 1800000 in
/-- At sufficient depth, all quotient supports for a fixed test support
lie in the image of one compact set. The descended functions are bounded
and integrable for the canonical measure. -/
theorem quotientRationalDiagonal_integrable (hθ : FixesPair i ν θ) (hb : b.Transports)
    (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hpart : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ Ω : Set A, IsCompact Ω → ∃ E : Set A, IsCompact E ∧
    ∀ ω : A →* Circle, Continuous ω → (∀ g ∈ Γ, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
    ∀ f : A → ℂ, Continuous f → tsupport f ⊆ Ω → ∀ o : Classes θ,
    let kX := quotientRationalDiagonal hG hi D b hK hρ p ω f o.val
    Function.support kX ⊆ LeftCosetSpace.mk H '' E ∧ HasCompactSupport kX ∧
    (∃ M : ℝ, ∀ q, ‖kX q‖ ≤ M) ∧ Integrable kX (RestrictionSplitCentre.canonicalMeasure F G) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c,hexp⟩ := familyExpansion hG hi hν D b hK hρ C T₁ hC hcov hpart
  refine ⟨c, fun p hp Ω hΩ => ?_⟩
  obtain ⟨E,hE,hbound⟩ := rationalRelativeKernel_compact hG hi hν D b hK hρ C hC T₁ hθ hb p Ω hΩ
  refine ⟨E,hE,?_⟩
  intro ω hω hΓ hZ f hf hfΩ o kX
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hΩ
    ((subset_tsupport f).trans hfΩ)
  obtain ⟨hloc,hm,hpull⟩ := rationalDiagonal_descent hG hi hν D b hK hρ hb p ω hω hΓ hZ f hf hc o
  let ker := fun I => rationalKernel hG i ν (roots b.perm I) θ ω f o.val
  obtain ⟨hinv,hexpand⟩ := hexp p hp ker
    (fun I _ ht x => rationalKernel_mul hG hi hν b hb I o hΓ ht x x)
  have hs : Function.support kX ⊆ LeftCosetSpace.mk H '' E := by
    intro q hq
    let x := RestrictionSplitCentre.canonicalNormOneProjection hG q.out
    have hq' : LeftCosetSpace.mk H x.val = q := by
      obtain ⟨a,ha⟩ := exists_canonicalSubgroup_mul_projection hG q.out
      exact (LeftCosetSpace.mk_subgroup_mul H ⟨a.val,(show Z ≤ H from le_sup_left) a.property⟩
        x.val).symm.trans ((congrArg (LeftCosetSpace.mk H) ha.symm).trans (Quotient.out_eq q))
    by_contra hmiss
    apply hq
    change quotientRationalDiagonal hG hi D b hK hρ p ω f o.val q = 0
    rw [← hq',hpull]
    refine (hexpand x.val).2.trans (Finset.sum_eq_zero ?_)
    intro Q hQ
    have hroots : (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
      fun _ ha => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hQ ha)
    let S := truncatedSiegelSet hG hi D hK hρ C Q T₁ p
    let L := rationalRelativeKernel hG hi D b hK hρ Q p ω f o.val
    let W := fun y => (siegelIndicator hG hi D hK hρ C Q T₁ p y : ℂ) * L y
    refine (tsum_congr fun δ => ?_).trans tsum_zero
    change W (δ.out.val * x.val) = 0
    by_contra hne
    have hw : ∃ t ∈ ((parabolic i ν Q).subgroupOf Γ).map (Γ).subtype,
        t * (δ.out.val * x.val) ∈ S := by
      by_contra h
      apply hne
      change ((if ∃ t ∈ ((parabolic i ν Q).subgroupOf Γ).map (Γ).subtype,
        t * (δ.out.val * x.val) ∈ S then (1 : ℤ) else 0 : ℤ) : ℂ) * _ = _
      rw [ite_eq_right h, Int.cast_zero, zero_mul]
    obtain ⟨_,⟨t,ht,rfl⟩,hmem⟩ := hw
    let r : Γ := t * δ.out
    have he : r.val * x.val = t.val * (δ.out.val * x.val) := mul_assoc _ _ _
    have hmem' : r.val * x.val ∈ S := he.symm ▸ hmem
    have hn : r.val * x.val ∈ normOneSubgroup F G :=
      Subgroup.mul_mem _ (rationalSubgroup_le_normOneSubgroup F G r.property) x.property
    have hL : L (r.val * x.val) ≠ 0 := by
      have hw' : W (r.val * x.val) ≠ 0 := by
        rw [he, show W (t.val * _) = _ from hinv Q hQ t.val ht (δ.out.val * x.val)]
        exact hne
      exact right_ne_zero_of_mul hw'
    exact hmiss ⟨_,hbound ω f hfΩ o.val Q hroots _ hmem' hn hL,
      (LeftCosetSpace.mk_subgroup_mul H ⟨r.val,(show Γ ≤ H from le_sup_right) r.property⟩
        x.val).trans hq'⟩
  obtain ⟨M,hM⟩ := hloc.2.1 E hE
  have hB (q : X) : ‖kX q‖ ≤ max M 0 := by
    by_cases hq : kX q = 0
    · rw [hq,norm_zero]
      exact le_max_right _ _
    obtain ⟨x,hx,rfl⟩ := hs hq
    exact (congrArg norm (hpull x)).le.trans ((hM x hx).trans (le_max_left _ _))
  let : T2Space X := RestrictionSplitCentre.canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let := RestrictionSplitCentre.canonicalMeasure_isFiniteMeasure hG
  exact ⟨hs,HasCompactSupport.of_support_subset_isCompact (hE.image (LeftCosetSpace.continuous_mk H)) hs,
    ⟨_,hB⟩,Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hB)⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
