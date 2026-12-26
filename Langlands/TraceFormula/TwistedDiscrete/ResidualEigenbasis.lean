import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass
import Langlands.Global.AdelicRestrictionSplitCentreFiniteVolumeProof
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # A residual eigenbasis before spectral counting -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.CompactIwasawa Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.QuotientIntegration InnerProductSpace

/-- Orthonormalization inside pairwise orthogonal, possibly incomplete subspaces.
Keeping the vectors inside each subspace preserves algebraic regularity conditions. -/
theorem orthonormal_of_orthogonal_submodules {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [SecondCountableTopology V] {S : Type} (W : S → Submodule ℂ V)
    (ho : Pairwise fun s t => W s ⟂ W t) :
    ∃ (I : Type) (e : I → V) (p : I → S), Orthonormal ℂ e ∧ (∀ i, e i ∈ W (p i)) ∧
      (⨆ s, W s).topologicalClosure ≤ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
  let u (s : S) := TopologicalSpace.denseSeq (W s)
  let v (s : S) := gramSchmidtNormed ℂ (u s)
  let J (s : S) := {n : ℕ | v s n ≠ 0}
  let I := Σ s : S, J s
  let e (i : I) : V := v i.1 i.2.val
  have he : Orthonormal ℂ e :=
    (orthogonalFamily_iff_pairwise.mpr ho).orthonormal_sigma_orthonormal
      (fun s => gramSchmidtNormed_orthonormal' (𝕜 := ℂ) (u s))
  refine ⟨I, e, Sigma.fst, he, fun i => (v i.1 i.2.val).property, ?_⟩
  let B := Submodule.span ℂ (Set.range e)
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  refine iSup_le fun s => ?_
  have hspan : Submodule.span ℂ (Set.range (u s)) ≤ B.comap (W s).subtype := by
    rw [← span_gramSchmidt ℂ (u s), ← span_gramSchmidtNormed_range (𝕜 := ℂ) (u s)]
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change v s n ∈ B.comap (W s).subtype
    by_cases h : v s n = 0
    · rw [h]; exact zero_mem _
    exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨s, n, h⟩, rfl⟩ : (v s n : V) ∈ Set.range e)
  intro x hx
  have hd := TopologicalSpace.denseRange_denseSeq (W s) ⟨x, hx⟩
  change (W s).subtype ⟨x, hx⟩ ∈ closure (B : Set V)
  refine closure_mono ?_ (mem_closure_image (W s).subtypeₗᵢ.continuous.continuousAt hd)
  rintro _ ⟨y, hy, rfl⟩
  exact hspan (Submodule.subset_span hy)


variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "U₀" => FiniteAdelicGroupPoints F G

/-- The smooth block of the fixed residual space for a projected elliptic frame. -/
def residualEigenblock (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (U : OpenSubgroup U₀) (s : ℂ) : Submodule ℂ E :=
  discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U s ⊓ (Cusp)ᗮ

theorem residualEigenblock_dense (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (U : OpenSubgroup U₀) : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
      (⨆ s, residualEigenblock hG hs X U s).topologicalClosure := by
  have hρ := norm_canonicalL2RightAction hG
  let S := Cusp
  let : CompleteSpace S := (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
    parabolicDynamic hG).completeSpace_coe
  have hi : ∀ g, ∀ y ∈ S, π₀ g y ∈ S := fun g _ hy =>
    (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter parabolicDynamic hG
      ).apply_mem_toSubmodule g hy
  let Z := normOneTangent hs hG ∘ X
  let W := discreteEigenblock hs Z π₀ U
  have hd : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ≤ (⨆ s, W s).topologicalClosure :=
    discreteEigenblock_dense hρ (hX.discretePart_le_normOne hG hK hρ
      fun y => (continuous_canonicalL2RightAction_orbit hG y).comp (ofInfinite F G).continuous)
  have hm : (⨆ s, W s).map Sᗮ.starProjection.toLinearMap ≤ ⨆ s, residualEigenblock hG hs X U s := by
    rw [Submodule.map_iSup]
    refine iSup_le fun s => le_iSup_of_le s ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, Sᗮ.starProjection_apply_mem x⟩
    change Sᗮ.starProjection x ∈ W s
    rw [Submodule.starProjection_orthogonal_val]
    refine (W s).sub_mem hx ?_
    have hy : SmoothEigenrow hs Z π₀ x s := hx.2
    refine ⟨⟨cuspidal_le_discretePart hG (S.starProjection_apply_mem x), fun g hg => ?_⟩,
      hy.starProjection hρ hi⟩
    rw [← starProjection_map_comm π₀ hρ hi, hx.1.2 g hg]
  intro x hx
  exact Submodule.topologicalClosure_mono hm (Submodule.topologicalClosure_map Sᗮ.starProjection _
    ⟨x, hd hx.1, Submodule.starProjection_eq_self_iff.mpr (show x ∈ Sᗮ from hx.2)⟩)

/-- No trace class, finite multiplicity or counting hypothesis is needed for a
spanning orthonormal family of level-fixed residual eigenrows. -/
theorem exists_residualEigenbasis (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (U : OpenSubgroup U₀) : ∃ (I : Type) (e : I → E) (s : I → ℝ), Orthonormal ℂ e ∧
      fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
        (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
      ∀ j, 1 ≤ s j ∧ e j ∈ residualEigenblock hG hs X U (s j) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology (CanonicalQuotient F G) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable _
  have hρ := norm_canonicalL2RightAction hG
  have ho : Pairwise fun s t => residualEigenblock hG hs X U s ⟂ residualEigenblock hG hs X U t := by
    intro s t hst
    exact (discreteEigenblock_orthogonal (hs := hs) (X := normOneTangent hs hG ∘ X) (U := U)
      hρ hst).mono inf_le_left inf_le_left
  obtain ⟨I, e, p, he, hm, hd⟩ := orthonormal_of_orthogonal_submodules _ ho
  refine ⟨I, e, fun j => (p j).re, he, (residualEigenblock_dense hG hX hK U).trans hd, ?_⟩
  intro j
  have hy : SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e j) (p j) := (hm j).1.2
  refine ⟨hy.one_le_re _ _ hρ (he.norm_eq_one j), ?_⟩
  rw [Complex.conj_eq_iff_re.mp (hy.real hρ (he.ne_zero j))]
  exact hm j

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
