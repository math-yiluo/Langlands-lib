import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryModes
import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundarySpectrum

/-! # Discrete trace class from orthogonal modes of minimal constant terms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)

variable [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
local notation "Δ" => simpleRelativeRoots i ν
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "B" => Lp ℂ 2 (rankOneBoundaryMeasure hG hi hν hK)
local notation "m₁" => normOneRationalQuotientHaarMeasure F G
local notation "Q" => NormOneRationalQuotient F G
local notation "P" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G)

/-- Spectral rows and normalized minimal constant terms at one finite level.
Each row has its own finite support of real thresholds. The dimension bound
is on the common span of boundary coefficients for low rows. -/
def HasRankOneModeSpectrum (α : characterLattice T) (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (U : OpenSubgroup Hf) : Prop :=
  ∃ (T₀ v : V T) (I : Type) (e : I → E) (f : I → A → ℂ) (s : I → ℝ)
    (p : I → Finset ℝ) (r : I → ℝ → ℝ) (b : I → ℝ → B),
    (∀ β ∈ Δ, 0 < eval T β v) ∧ Orthonormal ℂ e ∧
    fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ (Cusp)ᗮ ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
    (∀ j, e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U (s j)) ∧
    (∀ j, LI (f j)) ∧ (∀ j, (P (e j) : Q → ℂ) =ᵐ[m₁] normOneRationalRestriction (f j)) ∧
    (∀ i q, 0 < r i q) ∧ (∀ i q, q ∉ p i → b i q = 0) ∧
    (∀ i, HasRankOneBoundaryModes hG hi hν D hK α T₀ v (f i)
      (fun q : p i => r i q) (fun q => b i q)) ∧
    (∀ i q, b i q ≠ 0 → s i + r i q ^ 2 = q) ∧
    (∀ i k q q', q ≠ q' → ⟪b i q, b k q'⟫_ℂ = 0) ∧
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ W : Submodule ℂ B, FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ m₀ ∧
        ∀ i, ‖(s i : ℂ)‖ ≤ R → ∀ q, b i q ∈ W

variable {hG hi hν D hK} {α : characterLattice T}

/-- A row can be expanded on any larger finite set of thresholds by adding zero modes. -/
theorem HasRankOneBoundaryModes.extend {T₀ v : V T} {f : A → ℂ}
    {p p' : Finset ℝ} {r : ℝ → ℝ} {b : ℝ → B}
    (h : HasRankOneBoundaryModes hG hi hν D hK α T₀ v f
      (fun q : p => r q) (fun q => b q)) (hle : p ⊆ p') (hr : ∀ q, 0 < r q)
    (hz : ∀ q, q ∉ p → b q = 0) :
    HasRankOneBoundaryModes hG hi hν D hK α T₀ v f (fun q : p' => r q) (fun q => b q) := by
  refine ⟨fun q => hr q, fun t ht => ?_⟩
  let g (q : ℝ) := Real.exp (-r q * t) • b q
  have he : (∑ q : p, g q) = ∑ q : p', g q := by
    rw [Finset.sum_coe_sort, Finset.sum_coe_sort]
    exact Finset.sum_subset hle fun q _ hq => by simp [g, hz q hq]
  filter_upwards [h.2 t ht] with y hy
  exact hy.trans (congrArg (fun x : B => x y) he)

/-- A common Arthur compression works for all finite selections of low rows.
Use the finite union of their threshold sets to apply the tail comparison. -/
theorem HasRankOneModeSpectrum.eigenrowBound {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    (hr : Δ = {α}) (hmax : IsMaximalCompactSubgroup F G K)
    (h : HasRankOneModeSpectrum hG hi hν D hK α hs X U) (hle : finiteLevel U ≤ K)
    (hU : IsCompact (U : Set Hf))
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (k : ℕ), EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U (Cusp)ᗮ C k := by
  classical
  obtain ⟨T₀, v, I, e, f, s, p, r, b, hv, he, hcover, hrow, hf, hrep, hpos, hz, hb,
    hq, ho, C₀, m₀, hC₀, hcount⟩ := h
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨C, hC⟩ := exists_arthurProjectionRay hG hi hν D hK hρ
  obtain ⟨C', hC'⟩ := exists_thresholdExpansion_of_boundaryModes hG hi hν D hK hρ hr
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  obtain ⟨a, ha⟩ := exists_gt (max 0 ((max C C' - eval T α T₀) / eval T α v))
  have ha₀ := (le_max_left _ _).trans_lt ha
  let T₁ := truncationAlong T₀ v a
  have hT (β) (hβ : β ∈ Δ) : max C C' < eval T β T₁ := by
    have heq : β = α := Set.mem_singleton_iff.mp (hr ▸ hβ)
    rw [heq, show T₁ = T₀ + a • v from rfl, map_add, map_smul, smul_eq_mul, add_comm]
    exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ (hv α hα)).mp ((le_max_right _ _).trans_lt ha))
  obtain ⟨S, hSc, hS⟩ := hC T₁ (fun β hβ => (le_max_left _ _).trans_lt (hT β hβ)) v hv
  obtain ⟨k, _, hk⟩ := hC' T₁ (fun β hβ => (le_max_right _ _).trans_lt (hT β hβ)) v S hS
  refine (hS.2.1 0 le_rfl).2.eigenrowBound_of_thresholds hU hs hX he hcover
    (s := s) (fun i => (hrow i).2) hC₀ (m := m₀) ?_
  intro R hR N _ u hu
  let J := Finset.univ.biUnion (fun i => p (u i))
  have hsub (i : N) : p (u i) ⊆ J := fun _ hq' =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩
  let d' (q : J) (i : N) := r (u i) q
  let b' (q : J) (i : N) := Real.exp (-d' q i * a) • b (u i) q
  have hm (i : N) := ((hb (u i)).extend (hsub i) (hpos _) (hz _)).shift ha₀.le
  have htail := hk (e ∘ u) (f ∘ u) (s ∘ u) (fun q : J => q.val) d' b'
    (fun i => hf _) (fun i => hrep _) hm (fun q i hne => hq (u i) q.val (fun hz' => hne (by
      simp only [b', hz', smul_zero]))) (fun q q' hne i l => by
        simp only [b', inner_smul_left_eq_smul, inner_smul_right_eq_smul,
          ho (u i) (u l) q q' (fun heq => hne (Subtype.ext heq)), smul_zero])
  refine ⟨?_, J, B, inferInstance, inferInstance, inferInstance,
    fun t i => rayTail S t (e (u i)), fun q i => k • b' q i, fun q => q.val, d',
    fun _ => rfl, htail, ?_, ?_⟩
  · intro i x hx
    specialize hle (show ofFinite F G x ∈ finiteLevel U from ⟨x, hx, rfl⟩)
    change π₀ (ofFinite F G x) ((S 0).starProjection (e (u i))) = (S 0).starProjection (e (u i))
    rw [← hS.project_compact le_rfl hle, (hrow (u i)).1.2 (ofFinite F G x) ⟨x, hx, rfl⟩]
  · obtain ⟨W, hfd, hdim, hmem⟩ := hcount R hR
    have hle' : LinearMap.range (Fintype.linearCombination ℂ (fun i => ∑ q, k • b' q i)) ≤ W := by
      rintro _ ⟨x, rfl⟩
      rw [Fintype.linearCombination_apply]
      refine W.sum_mem fun i _ => W.smul_mem _ (W.sum_mem fun q _ => ?_)
      exact (W.restrictScalars ℝ).smul_mem k ((W.restrictScalars ℝ).smul_mem _
        (hmem (u i) (hu i) q))
    exact (Nat.cast_le.mpr (Submodule.finrank_mono hle')).trans hdim
  · intro j c hc
    obtain ⟨A₀, hA₀, hshift⟩ := hS.shifted_orthogonality hν hmax hc
    exact ⟨A₀, hA₀, hshift.mono fun _ ht i => ht (e (u i))⟩

/-- Orthogonal mode expansions and a polynomial boundary span estimate at compact
open levels inside the maximal compact imply discrete trace class. -/
theorem canonicalTraceClass_of_rankOneModeSpectrum (hr : Δ = {α})
    (hmax : IsMaximalCompactSubgroup F G K) {Kinf : Subgroup M} {J : Finset (Fin n)}
    (hX : AdaptedFrame hs Kinf X J) (hKinf : IsCompact (Kinf : Set M))
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ K →
      HasRankOneModeSpectrum hG hi hν D hK α hs X U) : CanonicalDiscreteTraceClass hG := by
  apply (residualCount_iff_canonicalTraceClass hX hKinf).mp
  intro U hU
  obtain ⟨L, hL, hLU, hLK⟩ := exists_finiteLevel_le_maximalCompact hmax hU
  obtain ⟨C, k, hC⟩ := (h L hL hLK).eigenrowBound hr hmax hLK hL hX.1
  exact ⟨C, k, hC.of_le_level hLU⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
