import Langlands.TraceFormula.GeometricKernel.BandBound
import Langlands.TraceFormula.GeometricKernel.RelativeIntegral
import Langlands.Global.AdelicFiniteVolumeProof

/-! # Absolute integrability on parabolic quotients in bounded fixed heights -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

namespace Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))
local notation "g₀" => OrbitCones.shiftGamma hG hi hν D b hK hρ
local notation "k₀" => fun I => kernel i ν hG (R I) θ
local notation "D₀" => relativeDiagonal hG hi hν D b hK hρ

variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}

open AdelicSiegelFactors OrbitCones
open scoped ENNReal Pointwise

local notation "ht" => height hi hK hρ
local notation "v₀" => bandDiagonal hG hi hν D b hK hρ
local notation "f₀" => relativeIntegrand hG hi hν D b hK hρ

omit [LocallyOfFiniteType G.X.hom] in
theorem measurableSet_fixedBand (J : Index b.perm) (t : V T) (L : ℝ) :
    MeasurableSet {x : A | ht x - t ∈ fixedBand hG hi hν D b J L} := by
  let := OrbitCones.orbitFintype hG hi b
  change MeasurableSet {x : A | ∀ o, |orbitWeight hG hi D b.perm o
    (fixedLevel hG hi hν D b J (ht x - t))| ≤ L}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun o => ?_
  let l := (orbitWeight hG hi D b.perm o).comp (ArthurRelative.levelProjection hG hi ν D (R J))
  exact (isClosed_le (continuous_fixedHeight hG hi hν D b hK hρ l t).abs
    (continuous_const (y := L))).measurableSet

theorem measurable_bandDiagonal
    (hk : ∀ I : Index b.perm, Continuous (Function.uncurry (k₀ I ω f s)))
    (J : Index b.perm) (t : V T) (L : ℝ) : Measurable (v₀ J t L ω f s) :=
  Measurable.ite (measurableSet_fixedBand hG hi hν D b hK hρ J t L)
    (measurable_relativeDiagonal hG hi hν D b hK hρ hk J t) measurable_const

variable [IsAffine G.X.left]
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "μQ" => normOneRationalQuotientHaarMeasure F G
local notation "Λ₀" => fun I => parabolicNormOneSubgroup i ν (R I)
local notation "μ₀" => fun I => parabolicNormOneQuotientMeasure i ν (R I) Measure.haar

include hG in
omit [Mono i.hom.hom.left] in
set_option maxHeartbeats 800000 in
/-- Absolute periodization bounded on the norm-one group implies integrability
on the quotient by the rational parabolic. -/
theorem integrable_of_periodization_bound (J : Index b.perm)
    {u : A → ℂ} (hu : Measurable u)
    (hinv : ∀ a : Γ, a ∈ P₀ J → ∀ x, u (a.val * x) = u x)
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ x ∈ H, ∑' c : Cosets b.perm J, ‖u (c.out.val * x)‖ₑ ≤ B) :
    Integrable (fun q : LeftCosetSpace (Λ₀ J) => u q.out.val) (μ₀ J) := by
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G)
  let Δ := parabolic i ν (R J)
  let ρ (c : Cosets b.perm J) : H :=
    ⟨c.out.val, rationalSubgroup_le_normOneSubgroup F G c.out.property⟩
  have hρΓ (c) : ρ c ∈ Γ₁ := (mem_rationalNormOneSubgroup_iff_val _).mpr c.out.property
  have hmem (x : H) (hx : x ∈ Γ₁) : x ∈ Λ₀ J ↔ x.val ∈ Δ := by
    constructor
    · rintro ⟨_, a, ha, he⟩
      change a.val = x.val at he
      rw [← he]
      exact ha
    · intro h
      exact ⟨hx, ⟨x.val, (mem_rationalNormOneSubgroup_iff_val _).mp hx⟩, h, rfl⟩
  have hrep (x : H) (hx : x ∈ Γ₁) : ∃! c, x * (ρ c)⁻¹ ∈ Λ₀ J := by
    refine (existsUnique_congr fun c => hmem _ ((Γ₁).mul_mem hx ((Γ₁).inv_mem (hρΓ c)))).mpr ?_
    exact RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Δ Γ x.val
      ((mem_rationalNormOneSubgroup_iff_val x).mp hx)
  have huΛ (l : Λ₀ J) (x : H) : u (l.val * x).val = u x.val :=
    hinv ⟨l.val.val,(mem_rationalNormOneSubgroup_iff_val _).mp l.property.1⟩
      ((hmem _ l.property.1).mp l.property) x.val
  let g : (H) → ℂ := fun x => u x.val
  have hg : Measurable g := hu.comp continuous_subtype_val.measurable
  have hm : Measurable (fun q : LeftCosetSpace (Λ₀ J) => g q.out) := by
    rw [RankinSelbergGlobal.Unfolding.out_eq_lift (Λ₀ J) g huΛ]
    exact measurable_from_quotient.mpr hg
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  let mH := (Measure.haar : Measure H)
  let hΓ := isDiscrete_rationalNormOneSubgroup F G
  let T' := LeftCosetSpace.fundamentalDomain (Γ₁) hΓ
  have hmT := LeftCosetSpace.measurableSet_fundamentalDomain (Γ₁) hΓ
  have htT := LeftCosetSpace.fundamentalDomain_unique (Γ₁) hΓ
  have hdom : IsFundamentalDomain (Λ₀ J) (⋃ c, ρ c • T') mH :=
    EisensteinConstantTerm.isFundamentalDomain_iUnion_smul
      (show Λ₀ J ≤ Γ₁ from inf_le_left) hmT htT ρ hρΓ hrep mH
  have hvol : mH T' < ⊤ := by
    rw [← LeftCosetSpace.quotientMeasure_univ (Γ₁) mH T']
    exact (isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG).measure_univ_lt_top
  change ∫⁻ q, ‖g q.out‖ₑ ∂LeftCosetSpace.discreteQuotientMeasure (Λ₀ J)
    (isDiscrete_parabolicNormOneSubgroup i ν (R J)) mH < ⊤
  rw [LeftCosetSpace.discreteQuotientMeasure_eq _ _ _ hdom,
    EisensteinConstantTerm.lintegral_unfold mH hmT htT ρ hρΓ hrep hg huΛ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => B) fun x => hbound x.val x.property) ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top hB.lt_top hvol

/-- The band restriction evaluated on representatives of the parabolic quotient. -/
def bandOnQuotient (J : Index b.perm) (t : V T) (L : ℝ) (ω : A →* Circle) (f : A → ℂ)
    (s : Set A) (q : LeftCosetSpace (Λ₀ J)) : ℂ := v₀ J t L ω f s q.out.val

variable (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
  (T₁ : V T)

set_option maxHeartbeats 900000 in
theorem integrable_bandOnQuotient (hθ : FixesPair i ν θ) (hb : b.Transports)
    (hCK : C.compactSubgroup = K) (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hrel : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A), IsAdelicTestFunction F G f →
    Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
    (∀ I : Index b.perm, ∀ d ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      d * adelicPointsIso F θ r.val.val ∈ s ↔ d ∈ s) →
    (∀ a ∈ Γ, ∀ d ∈ Γ, a⁻¹ * d * adelicPointsIso F θ a ∈ s ↔ d ∈ s) →
    ∀ L : ℝ, 0 ≤ L → ∀ J : Index b.perm,
    Integrable (bandOnQuotient hG hi hν D b hK hρ J p L ω f s) (μ₀ J) := by
  obtain ⟨c,hc⟩ := bandBound hG hi hν D b hK hρ C T₁ hθ hb hCK hcov hrel
  refine ⟨c,fun p hp ω f s hf hω hωΓ hωZ hr hs L hL J => ?_⟩
  have hk := parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf.1.1 hf.2.1 hr hs
  have hm := continuous_kernel hG hi hν b hb hω hωΓ hωZ hf.1.1 hf.2.1 hr
  obtain ⟨B,hB,hbound⟩ := hc p hp ω f s hf hr hk L hL
  refine integrable_of_periodization_bound hG b J (u := v₀ J p L ω f s)
    (measurable_bandDiagonal hG hi hν D b hK hρ hm J p L) ?_ hB (hbound J)
  intro a ha x
  simp only [bandDiagonal, fixedBand_mul hG hi hν D b hK hρ J ha,
    relativeDiagonal_mul hG hi hν D b hK hρ hk J p ha]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem norm_shiftGamma_le_one (J : Index b.perm) (t : V T) (x z : A) :
    ‖(g₀ J t x z : ℂ)‖ ≤ 1 := by
  let := orbitFintype hG hi b
  simp only [shiftGamma, gamma, ConeMatrices.transition_apply _ _ (Set.subset_univ J),
    Int.cast_prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun o _ => ?_)
  unfold rootTest weightTest
  split <;> split <;> simp

omit [IsAffine G.X.left] in
/-- A single band dominates the translated terms throughout any compact set
of translations, independently of the truncation parameter. -/
theorem relativeIntegrand_bound (J : Index b.perm) {U : Set A} (hU : IsCompact U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : V T) (z : A), z ∈ U → ∀ (x : A),
      ‖f₀ J t ω f s z x‖ ≤ ‖v₀ J t L ω f s x‖ := by
  let := orbitFintype hG hi b
  obtain ⟨M,hM,hdis⟩ := bounded_displacementSize hG hi hν D b hK hρ J hU
  choose r hr using gamma_projected_bound hG hi hν D b J M hM
  let L := ∑ o, |r o|
  refine ⟨L, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun t z hz x => ?_⟩
  by_cases h : g₀ J t x z = 0
  · simp only [relativeIntegrand, h, Int.cast_zero, mul_zero, norm_zero, norm_nonneg]
  have hband : ht x - t ∈ fixedBand hG hi hν D b J L := by
    intro o
    exact (hr o _ _ (hdis x z hz) h).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |r a|) (fun a _ => abs_nonneg _) (Finset.mem_univ o)))
  rw [bandDiagonal, ite_eq_left hband, relativeIntegrand, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftGamma_le_one hG hi hν D b hK hρ J t x z)

set_option maxHeartbeats 900000 in
/-- One truncation threshold works for every parabolic and every translation. -/
theorem integrable_relativeIntegrand (hθ : FixesPair i ν θ) (hb : b.Transports)
    (hCK : C.compactSubgroup = K) (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hrel : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A), IsAdelicTestFunction F G f →
    Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
    (∀ I : Index b.perm, ∀ d ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      d * adelicPointsIso F θ r.val.val ∈ s ↔ d ∈ s) →
    (∀ a ∈ Γ, ∀ d ∈ Γ, a⁻¹ * d * adelicPointsIso F θ a ∈ s ↔ d ∈ s) →
    ∀ (J : Index b.perm) (z : A),
    Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J p ω f s z q.out.val) (μ₀ J) := by
  obtain ⟨c,hc⟩ := integrable_bandOnQuotient hG hi hν D b hK hρ C T₁ hθ hb hCK hcov hrel
  refine ⟨c,fun p hp ω f s hf hω hωΓ hωZ hr hs J z => ?_⟩
  obtain ⟨L,hL,hbound⟩ := relativeIntegrand_bound hG hi hν D b hK hρ
    (ω := ω) (f := f) (s := s) J (isCompact_singleton (x := z))
  refine (hc p hp ω f s hf hω hωΓ hωZ hr hs L hL J).mono ?_
    (Filter.Eventually.of_forall fun q => hbound p z rfl q.out.val)
  have hk := parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf.1.1 hf.2.1 hr hs
  have hm := continuous_kernel hG hi hν b hb hω hωΓ hωZ hf.1.1 hf.2.1 hr
  have hm' := measurable_relativeIntegrand hG hi hν D b hK hρ hm J p z
  refine (LeftCosetSpace.measurable_out_of_invariant (Λ₀ J)
    (f := fun x : H => f₀ J p ω f s z x.val) (hm'.comp continuous_subtype_val.measurable) ?_).aestronglyMeasurable
  rintro a ⟨_, d, hd, he⟩ x
  change d.val = a.val at he
  change f₀ J p ω f s z (a.val * x.val) = _
  rw [← he]
  exact relativeIntegrand_mul hG hi hν D b hK hρ hk J p hd z x.val

end Adelic
end Langlands.TraceFormula.GeometricKernel
