import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryValues
import Langlands.TraceFormula.TwistedDiscrete.RankOneResidualExpansion
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof

/-! # Discrete trace class from a rank-one boundary spectrum -/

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

/-- Compact open levels with adelic image inside a given maximal compact are cofinal. -/
theorem exists_finiteLevel_le_maximalCompact (hmax : IsMaximalCompactSubgroup F G K)
    {U : OpenSubgroup Hf} (hU : IsCompact (U : Set Hf)) :
    ∃ L : OpenSubgroup Hf, IsCompact (L : Set Hf) ∧ L ≤ U ∧ finiteLevel L ≤ K := by
  let Kf : OpenSubgroup Hf := ⟨K.map (finite F G).toMonoidHom, hmax.isOpen_finite F G K⟩
  refine ⟨U ⊓ Kf, hU.inter_right Kf.isClosed, inf_le_left, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [IsMaximalCompactSubgroup.eq_comap_prod F G K hmax]
  change infinite F G (ofFinite F G x) ∈ K.map (infinite F G).toMonoidHom ∧
    finite F G (ofFinite F G x) ∈ K.map (finite F G).toMonoidHom
  rw [infinite_ofFinite, finite_ofFinite]
  exact ⟨one_mem _, hx.2⟩

/-- Bounding rows at a smaller subgroup suffices for the larger subgroup. -/
theorem EigenrowBoundOn.of_le_level {ρ : Representation ℂ (AdelicGroupPoints F G)
      (Lp ℂ 2 (canonicalMeasure F G))}
    {L U : OpenSubgroup Hf} {W : Submodule ℂ E} {C : ℝ} {k : ℕ}
    (h : EigenrowBoundOn hs X ρ L W C k) (hle : L ≤ U) : EigenrowBoundOn hs X ρ U W C k := by
  intro R hR I _ e he hW hrow
  refine h R hR I e he hW fun j => ?_
  obtain ⟨s, hs', hj⟩ := hrow j
  refine ⟨s, hs', ⟨hj.1.1, fun g hg => hj.1.2 g ?_⟩, hj.2⟩
  obtain ⟨l, hl, rfl⟩ := hg
  exact ⟨l, hle hl, rfl⟩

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
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "Q" => NormOneRationalQuotient F G
local notation "P" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G)

/-- At one finite level, spectral data on the original quotient and on the minimal Levi
boundary. Only the span of the boundary values has a polynomial dimension hypothesis. -/
def HasRankOneBoundarySpectrum (α : characterLattice T) (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (U : OpenSubgroup Hf) : Prop :=
  ∃ (T₀ v : V T) (I : Type) (e : I → E) (f : I → A → ℂ) (s r : I → ℝ) (b : I → B),
    (∀ β ∈ Δ, 0 < eval T β v) ∧ Orthonormal ℂ e ∧
    fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ (Cusp)ᗮ ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
    (∀ j, e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U (s j)) ∧
    (∀ j, LI (f j)) ∧ (∀ j, (P (e j) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (f j)) ∧
    (∀ j, HasRankOneBoundaryValue hG hi hν D hK α T₀ v (f j) (r j) (b j)) ∧
    (∀ j l, s j + r j ^ 2 ≠ s l + r l ^ 2 → ⟪b j, b l⟫_ℂ = 0) ∧
    ∃ (D₀ C : ℝ) (k : ℕ), 1 ≤ D₀ ∧ 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ W : Submodule ℂ B, FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ k ∧
        ∀ j, ‖(s j : ℂ)‖ ≤ R → s j + r j ^ 2 ≤ (D₀ * R) ^ 2 ∧ b j ∈ W

variable {hG hi hν D hK} {α : characterLattice T}

/-- Moving the base along its own ray rescales each boundary row by its own rate. -/
theorem HasRankOneBoundaryValue.shift {T₀ v : V T} {f : A → ℂ} {r : ℝ} {b : B}
    (h : HasRankOneBoundaryValue hG hi hν D hK α T₀ v f r b) {a : ℝ} (ha : 0 ≤ a) :
    HasRankOneBoundaryValue hG hi hν D hK α (truncationAlong T₀ v a) v f r
      (Real.exp (-r * a) • b) := by
  refine ⟨h.1, fun t ht => ?_⟩
  filter_upwards [h.2 (a + t) (add_pos_of_nonneg_of_pos ha ht),
    Lp.coeFn_smul (Real.exp (-r * a)) b] with y hy hy'
  dsimp only [truncationAlong, Pi.smul_apply] at hy hy' ⊢
  rw [map_add, map_smul, smul_eq_mul, mul_comm a, add_assoc, ← mul_add, hy, hy', smul_smul,
    ← Real.exp_add, mul_add (-r), add_comm (-r * a)]

/-- Construct the compression and all projected tail data at a sufficiently high base. -/
theorem HasRankOneBoundarySpectrum.expansion {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    (hr : Δ = {α}) (hmax : IsMaximalCompactSubgroup F G K)
    (h : HasRankOneBoundarySpectrum hG hi hν D hK α hs X U) (hle : finiteLevel U ≤ K) :
    ∃ (S : Submodule ℂ E) (_ : CompleteSpace S), HasTraceClassCompressions hG S ∧
      HasRankOneResidualExpansion hG hs X U S := by
  obtain ⟨T₀, v, I, e, f, s, r, b, hv, he, hcover, hrow, hf, hrep, hb, ho, hcount⟩ := h
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨C, hC⟩ := exists_arthurProjectionRay hG hi hν D hK hρ
  obtain ⟨C', hC'⟩ := exists_exponentialTails_of_boundaryValues hG hi hν D hK hρ hr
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
  let b' (j : I) := Real.exp (-r j * a) • b j
  have htail := hk e f r b' hf hrep (fun j => (hb j).shift ha₀.le)
  refine ⟨S 0, inferInstance, (hS.2.1 0 le_rfl).2, I, B, inferInstance, inferInstance,
    e, fun j => k • b' j, s, r, fun t j => rayTail S t (e j), he, hcover, fun j => (hrow j).2,
    ?_, fun _ => rfl, htail, ?_, ?_, ?_⟩
  · intro j x hx
    specialize hle (show ofFinite F G x ∈ finiteLevel U from ⟨x, hx, rfl⟩)
    rw [← hS.project_compact le_rfl hle, (hrow j).1.2 (ofFinite F G x) ⟨x, hx, rfl⟩]
  · intro j l hjl
    simp only [b', inner_smul_left_eq_smul, inner_smul_right_eq_smul, ho j l hjl, smul_zero]
  · intro j c hc
    obtain ⟨A₀, hA₀, hshift⟩ := hS.shifted_orthogonality hν hmax hc
    exact ⟨A₀, hA₀, hshift.mono fun _ ht j => ht (e j)⟩
  · obtain ⟨D₀, C₀, n₀, hD₀, hC₀, hW⟩ := hcount
    refine ⟨D₀, C₀, n₀, hD₀, hC₀, fun R hR => ?_⟩
    obtain ⟨W, hfd, hrank, hm⟩ := hW R hR
    refine ⟨W, hfd, hrank, fun j hj => ⟨(hm j hj).1, ?_⟩⟩
    exact (W.restrictScalars ℝ).smul_mem k ((W.restrictScalars ℝ).smul_mem _ (hm j hj).2)

/-- Boundary spectral data at levels in the maximal compact imply discrete trace class
for all compact tests. No truncation spaces or tail pairings occur in the hypotheses. -/
theorem canonicalTraceClass_of_rankOneBoundarySpectrum (hr : Δ = {α})
    (hmax : IsMaximalCompactSubgroup F G K) {Kinf : Subgroup M} {J : Finset (Fin n)}
    (hX : AdaptedFrame hs Kinf X J) (hKinf : IsCompact (Kinf : Set M))
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ K →
      HasRankOneBoundarySpectrum hG hi hν D hK α hs X U) : CanonicalDiscreteTraceClass hG := by
  apply (residualCount_iff_canonicalTraceClass hX hKinf).mp
  intro U hU
  obtain ⟨L, hL, hLU, hLK⟩ := exists_finiteLevel_le_maximalCompact hmax hU
  have hE := (h L hL hLK).expansion hr hmax hLK
  obtain ⟨S, hSc, ht, he⟩ := hE
  obtain ⟨C, k, hC⟩ := he.eigenrowBound ht hL hX.1
  exact ⟨C, k, hC.of_le_level hLU⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
