import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceGrowth
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSpan
import Langlands.TraceFormula.TwistedDiscrete.ProperLeviTraceInduction

/-! # Discrete counting on sectors supported on maximal proper faces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.RealTorusSpace


namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Stabilization.Spectral
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  {𝓓 : InductionData F G}
local notation "Δ" => simpleRelativeRoots i ν
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "C" => FinitePlotSmoothRationalFunctions F G
set_option quotPrecheck false in
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν 𝓓.hG hi)
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom

/-- Uniform choice of frame for counting in every discrete sector covered by
represented rows whose lower constant terms vanish. -/
def HasMaximalSectorCount (𝓓 : InductionData F G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) {n : ℕ} (X : Fin n → smoothModel F 𝓓.d) : Prop :=
  let π := canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
  let H := normOneTangent 𝓓.hsmooth 𝓓.hG ∘ X
  ∀ {U : OpenSubgroup Hf}, finiteLevel U ≤ 𝓓.K → IsCompact (U : Set Hf) →
    ∀ {W : Submodule ℂ E} {I : Type} {e : I → E} {s : I → ℝ} {f : I → C},
    Orthonormal ℂ e →
    fixedIn π (discretePart π) (finiteLevel U : Set A) ⊓ W ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure →
    (∀ j, e j ∈ discreteEigenblock 𝓓.hsmooth H π U (s j)) →
    (∀ j, RepresentsEigenrow 𝓓 X U (e j) (s j) (f j)) →
    (∀ j, VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G (f j).val)) →
    ∃ (B : ℝ) (k : ℕ), EigenrowBoundOn 𝓓.hsmooth H π U W B k

variable (hs : InducedFormSmoothStatement) (hb : BoundaryRestrictionStatement)
  (hc : CuspidalHeightSectionStatement) (hr : MaximalRadialStatement)
  (hI : MaximalCutoffIntegrabilityStatement)

include hs hb hc hr hI in
/-- All diagonal ray and level estimates follow from the five analytic inputs
and discrete trace class on the maximal standard Levis. -/
theorem IsMaximalFaceCompact.sector_count (h : IsMaximalFaceCompact hi hν 𝓓)
    (ht : ∀ S : Faces, CanonicalDiscreteTraceClass
      ((𝓕).isCompatible (maximalFaceIndex 𝓓.hG hi S)).levi.isConnectedReductive) :
    ∃ (n : ℕ) (X : Fin n → smoothModel F 𝓓.d) (J : Finset (Fin n)),
      AdaptedFrame 𝓓.hsmooth K∞ X J ∧ HasMaximalSectorCount 𝓓 hi ν X := by
  obtain ⟨n, X, J, hX, heq⟩ := h.exists_frame hr
  refine ⟨n, X, J, hX, ?_⟩
  intro U hle hU W I e s f he hcover hrow hf hz
  have hρ := bijective_restrictToTorus_minimal F G T i ν 𝓓.hG hi hν
  let D : RelativeRootReflectionData i := (𝓕).coroots
  have hint := h.high_integrals hI D hρ hf hz
  refine hint.eigenrowBound (hν := hν) hle hU hX he hcover hrow hf hz ?_
  intro S b
  obtain ⟨w, hw, hheight⟩ := heq S
  obtain ⟨d, hd⟩ := hint.radial_bounds hν hf S hw
  exact h.polynomial_modes S hs hb hc (ht S) hX hU hle hw hheight hf hz b (d := d)
    (fun j => (hd j).mono fun _ hy => hy b)

/-- Counting in the residual sector suffices when the represented joint
finite vectors in every irreducible residual summand have vanishing lower terms. -/
theorem HasMaximalSectorCount.traceClass {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
    {J : Finset (Fin n)} (hc : HasMaximalSectorCount 𝓓 hi ν X) (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (hz : ∀ {U : OpenSubgroup Hf}, IsCompact (U : Set Hf) → finiteLevel U ≤ 𝓓.K →
      ∀ {W : Submodule ℂ E}, IsIrreducibleSubrepresentation π₀ W → W ≤ residualPart 𝓓.hG →
      ∀ {x : E} {s : ℝ} {f : C}, x ∈ W → ‖x‖ = 1 → 1 ≤ s → RepresentsEigenrow 𝓓 X U x s f →
        VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G f.val)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  obtain ⟨𝓑, hB, ho, hd⟩ := exists_residualSummands 𝓓.hG
  apply (residualCount_iff_canonicalTraceClass hX 𝓓.hmax.isMaximalCompact_comap_ofInfinite.1).mp
  intro U hU
  obtain ⟨L, hL, hLU, hLK⟩ := exists_finiteLevel_le_maximalCompact 𝓓.hmax hU
  obtain ⟨I, e, s, lab, he, hspan, hj⟩ := exists_jointFiniteBasis 𝓓.hG 𝓓.hmax hX hL 𝓑
    (fun W hW => (hB W hW).1) ho hd
  have hW (j : I) := hB (lab j).val (lab j).property
  choose f hf using fun j : I => exists_representative_of_joint (𝓓 := 𝓓) (X := X) (U := L)
    (s := s j) (x := e j) (W := (lab j).val) (hW j).1 (hj j).2
  obtain ⟨B, k, hcount⟩ := hc hLK hL he hspan (s := s) (fun j => (hj j).2.2) hf
    (fun j => hz hL hLK (hW j).1 (hW j).2 (hj j).2.1.1 (he.norm_eq_one j) (hj j).1 (hf j))
  exact ⟨B, k, hcount.of_le_level hLU⟩

local notation "Δf" => simpleFinset ν 𝓓.hG hi

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem simple_card (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) : (simpleFinset ν hG hi).card = (simpleRelativeRoots i ν).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  exact mem_simpleFinset hG hi

omit [IsAffine G.X.left] in
/-- Up to relative semisimple rank one every proper face is maximal. -/
theorem lower_vanishing_of_rank_le_one (hG : IsConnectedReductive G)
    (hrank : (Δ).ncard ≤ 1) (f : A → ℂ) : VanishingLowerConstantTerms hG hi (ν := ν) f := by
  intro Q hQ hn
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hQ), (Finset.mem_erase.mp hQ).1⟩)
  rw [← simple_card hG hi ν] at hrank
  exact (hn (by omega)).elim

include hs hb hc hr hI in
/-- In rank at most one the induction terminates at the minimal Levi.
No extra residual vanishing or frame existence premise is needed. -/
theorem canonicalTraceClass_of_maximal_faces (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hrank : (simpleRelativeRoots i ν).ncard ≤ 1) : CanonicalDiscreteTraceClass hG := by
  obtain ⟨D, hD⟩ := exists_maximalFaceCompact hi hν hG
  let fam := StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν
  have ht (S : ↥(maximalCutoffFaces ν D.hG hi)) : CanonicalDiscreteTraceClass
      (fam.isCompatible (maximalFaceIndex D.hG hi S)).levi.isConnectedReductive := by
    have hm : (simpleFinset ν D.hG hi).card - S.val.card = 1 := (Finset.mem_filter.mp S.property).2
    rw [simple_card] at hm
    have he : S.val = ∅ := Finset.card_eq_zero.mp (by omega)
    have hbot : maximalFaceIndex D.hG hi S = fam.bot := by
      apply Subtype.ext
      change (S.val : Set (characterLattice T)) = ∅
      rw [he, Finset.coe_empty]
    rw [hbot]
    exact canonicalTraceClass_minimalLevi fam
  obtain ⟨n, X, J, hX, hcount⟩ := hD.sector_count hs hb hc hr hI ht
  apply hcount.traceClass hX
  intro U hU hle W hW hw x s f hx hnorm hv hf
  exact lower_vanishing_of_rank_le_one D.hG hrank _

include hs hb hc hr hI in
/-- In rank at most two all maximal standard Levis have rank at most one.
Consequently the sector estimate requires no further Levi trace hypotheses. -/
theorem IsMaximalFaceCompact.sector_count_of_rank_le_two (h : IsMaximalFaceCompact hi hν 𝓓)
    (hrank : (Δ).ncard ≤ 2) :
    ∃ (n : ℕ) (X : Fin n → smoothModel F 𝓓.d) (J : Finset (Fin n)),
      AdaptedFrame 𝓓.hsmooth K∞ X J ∧ HasMaximalSectorCount 𝓓 hi ν X := by
  apply h.sector_count hs hb hc hr hI
  intro S
  let Q := maximalFaceIndex 𝓓.hG hi S
  have hm : (Δf).card - S.val.card = 1 := (Finset.mem_filter.mp S.property).2
  rw [simple_card] at hm
  let hM := ((𝓕).isCompatible Q).levi.isConnectedReductive
  let := hM.isAffineHom
  obtain ⟨ht, hg, hΔ, -⟩ := (𝓕).intrinsicStandardRootData Q
  let := ht.isSplitSubtorus.mono
  apply canonicalTraceClass_of_maximal_faces hs hb hc hr hI hM ht hg
  rw [hΔ]
  change (S.val : Set (characterLattice T)).ncard ≤ 1
  rw [Set.ncard_coe_finset]
  omega

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
