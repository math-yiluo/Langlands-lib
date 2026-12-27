import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows
import Langlands.TraceFormula.TwistedDiscrete.RankOneModeSpectrum

/-! # Finite mode expansions of individual residual eigenforms in relative rank one -/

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
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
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

/-- A normalized minimal constant term with finitely many decay modes, each
realized by a level-fixed eigen-section of normalized induction at the indicated
threshold. The bound on the decay rates is shared across the given level. -/
def HasBoundaryEigenModes (D : RelativeRootReflectionData i)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K) (α : characterLattice T)
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (T₀ v : V T) (d₀ s : ℝ) (f : A → ℂ) : Prop :=
  ∃ (p : Finset ℝ) (r : p → ℝ) (b : p → Lp ℂ 2 (rankOneBoundaryMeasure 𝓓.hG hi hν hK)),
    HasRankOneBoundaryModes 𝓓.hG hi hν D hK α T₀ v f r b ∧
    (∀ q, r q ≤ d₀) ∧ (∀ q, s + r q ^ 2 = q.val) ∧
    ∀ q : p, IsBoundaryEigenSection (Y := Y) R 𝓓.hsmooth (Z ∘ X) U (b q) (q.val : ℂ)

omit [Mono i.hom.hom.left] in
/-- The entire collection of mode vectors is controlled by the spectrum of
minimal induction, allowing different supports for different rows. -/
theorem boundaryMode_spanBound (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A}
    (R : Y.RealizedAction 1 Γ) (hU : IsCompact (U : Set Hf))
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤)
    {I : Type} {p : I → Finset ℝ} {b : ∀ j, p j → B}
    (hsec : ∀ (j : I) (q : p j), IsBoundaryEigenSection (Y := Y) R 𝓓.hsmooth
      (Z ∘ X) U (b j q) (q.val : ℂ)) :
    (∀ j l (q : p j) (q' : p l), q.val ≠ q'.val → ⟪b j q, b l q'⟫_ℂ = 0) ∧
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∃ W : Submodule ℂ B,
      FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * L ^ k ∧
        ∀ j (q : p j), |q.val| ≤ L → b j q ∈ W := by
  have hM := Y.r.isCompatible.levi.isConnectedReductive
  let : CompactSpace (NormOneRationalQuotient F M₀) := (𝓕).compactSpace_normOneRationalQuotient_bot
  have hc := (canonicalNormOneQuotientHomeomorph F M₀ hM).compactSpace
  have ht := Ordinary.inducingTests_of_compact Y R.right hc
  let N := Σ j, ↥(p j)
  let w (a : N) := b a.1 a.2
  let s (a : N) : ℂ := a.2.val
  obtain ⟨z, hz, hu, hg⟩ := boundarySection_gram (Y := Y) (R := R) (hs := 𝓓.hsmooth) (U := U)
    (X := Z ∘ X) (s := s) (b := w)
    (fun a => hsec a.1 a.2)
  obtain ⟨ho, C, k, hC, hbound⟩ := ht.gramBound R.right.norm 𝓓.hG R.right.continuous
    (Ordinary.induced_centre R) hU 𝓓.hsmooth hX hz hu hg
  refine ⟨fun j l q q' hne => ho ⟨j,q⟩ ⟨l,q'⟩ (fun heq => hne (Complex.ofReal_injective heq)),
    C, k, hC, fun L hL => ?_⟩
  obtain ⟨W, hW, hdim, hmem⟩ := hbound L hL
  refine ⟨W, hW, hdim, fun j q hq => hmem ⟨j,q⟩ ?_⟩
  simpa only [s, Complex.norm_real, Real.norm_eq_abs] using hq

private theorem mode_threshold_bound {s r d₀ q L : ℝ} (hr : 0 < r) (hb : r ≤ d₀)
    (hq : s + r ^ 2 = q) (hL : 1 ≤ L) (hs : ‖(s : ℂ)‖ ≤ L) : |q| ≤ (1 + d₀ ^ 2) * L := by
  rw [Complex.norm_real, Real.norm_eq_abs] at hs
  rw [← hq]
  calc
    _ ≤ |s| + |r ^ 2| := abs_add_le _ _
    _ ≤ L + d₀ ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg r)]
      exact add_le_add hs (pow_le_pow_left₀ hr.le hb _)
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg d₀) (sub_nonneg.mpr hL)]

/-- Discrete trace class follows from finite eigen-section expansions of individual
unit eigenforms in irreducible residual subrepresentations. -/
theorem canonicalTraceClass_of_rankOneFormModes (hr : Δ = {α})
    (Y : InducingParabolic 𝓓 M₀) {Γ : Subgroup A} (R : Y.RealizedAction 1 Γ)
    {J : Finset (Fin n)} (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∃ (T₀ v : V T) (d₀ : ℝ), (∀ β ∈ Δ, 0 < eval T β v) ∧
      ∀ W : Submodule ℂ E, W ≤ residualPart 𝓓.hG → IsIrreducibleSubrepresentation π₀ W →
      ∀ x ∈ W, ‖x‖ = 1 → ∀ s : ℝ, 1 ≤ s → ∀ f : S, RepresentsEigenrow 𝓓 X U x s f →
        HasBoundaryEigenModes (hi := hi) (hν := hν) D hK α Y R X U T₀ v d₀ s
           (evaluate F G f.val)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  classical
  obtain ⟨𝓑, hB, ho, hd⟩ := exists_residualSummands 𝓓.hG
  refine canonicalTraceClass_of_rankOneModeSpectrum (hi := hi) (hν := hν) (D := D) (hK := hK)
    hr 𝓓.hmax hX 𝓓.hmax.isMaximalCompact_comap_ofInfinite.1 ?_
  intro U hU hUK
  obtain ⟨T₀, v, d₀, hv, hform⟩ := h U hU hUK
  obtain ⟨I, e, s, lab, he, hspan, hj⟩ := exists_jointFiniteBasis 𝓓.hG 𝓓.hmax hX hU 𝓑
    (fun W hW => (hB W hW).1) ho hd
  have hW (j : I) := hB (lab j).val (lab j).property
  choose f hf using fun j : I => exists_representative_of_joint (𝓓 := 𝓓) (X := X) (U := U)
    (s := s j) (x := e j) (W := (lab j).val) (hW j).1 (hj j).2
  have hmode (j : I) := hform (lab j).val (hW j).2 (hW j).1 (e j)
    (hj j).2.1.1 (he.norm_eq_one j) (s j) (hj j).1 (f j) (hf j)
  unfold HasBoundaryEigenModes at hmode
  choose p r b hb hr' hq hsec using hmode
  obtain ⟨hort, C, k, hC, hcount⟩ := boundaryMode_spanBound
    (hi := hi) (hν := hν) (hK := hK) (X := X) (b := b) Y R hU hX.1 hsec
  let r' (j : I) (q : ℝ) := if h : q ∈ p j then r j ⟨q,h⟩ else 1
  let b' (j : I) (q : ℝ) := if h : q ∈ p j then b j ⟨q,h⟩ else 0
  let a := 1 + d₀ ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨T₀, v, I, e, fun j => evaluate F G (f j).val, s, p, r', b', hv, he, hspan,
    fun j => (hj j).2.2, fun j => (hf j).restrict.1, fun j => (hf j).restrict.2,
    ?_, ?_, ?_, ?_, ?_, C * a ^ k, k, mul_nonneg hC (pow_nonneg (zero_le_one.trans ha) _), ?_⟩
  · intro j q
    dsimp only [r']
    split
    · exact (hb j).1 _
    · exact zero_lt_one
  · intro j q hq'
    exact dite_eq_right hq'
  · intro j
    simpa [r', b'] using hb j
  · intro j q hne
    have hm : q ∈ p j := Classical.byContradiction fun hn => hne (dite_eq_right hn)
    simpa only [r', dite_eq_left hm] using hq j ⟨q,hm⟩
  · intro j l q q' hne
    by_cases hm : q ∈ p j
    · by_cases hm' : q' ∈ p l
      · simpa only [b', dite_eq_left hm, dite_eq_left hm'] using hort j l ⟨q,hm⟩ ⟨q',hm'⟩ hne
      · simp [b', hm']
    · simp [b', hm]
  · intro L hL
    obtain ⟨W, hfd, hdim, hmem⟩ := hcount (a * L) (one_le_mul_of_one_le_of_one_le ha hL)
    refine ⟨W, hfd, by rwa [mul_pow, ← mul_assoc] at hdim, ?_⟩
    intro j hj' q
    dsimp only [b']
    split
    · rename_i hq'
      exact hmem j ⟨q,hq'⟩ (mode_threshold_bound ((hb j).1 _) (hr' j _) (hq j _) hL hj')
    · exact W.zero_mem

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
