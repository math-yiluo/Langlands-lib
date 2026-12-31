import Langlands.TraceFormula.TwistedDiscrete.RepresentedFaceRows
import Langlands.Analysis.EigenimageRank

/-! # Counting by successive vanishing of lower constant terms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.RealTorusSpace Langlands.Archimedean
namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Stabilization.Spectral
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (𝓓 : InductionData F G)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {n : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "C" => FinitePlotSmoothRationalFunctions F G
open Langlands.QuotientIntegration
set_option quotPrecheck false
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom
local notation "Δ" => simpleFinset ν 𝓓.hG hi
local notation "CT" => standardFaceMap 𝓓 hi hν
local notation "H" => normOneTangent 𝓓.hsmooth 𝓓.hG
local notation "Face" => Finset (characterLattice T)

/-- Faces of codimension at least two in the simple root indexing set. -/
def lowerCutoffFaces {α : Type} (D : Finset α) : Finset (Finset α) :=
  D.powerset.filter fun S => S.card + 2 ≤ D.card

/-- Images at one face of represented discrete eigenrows whose constant terms
vanish on every strict subface. The functions in the image are unnormalized. -/
def cuspidalFaceImages (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (S : Face) (s : ℝ) (y : A → ℂ) : Prop :=
  ∃ (x : E) (f : C), x ∈ discreteEigenblock 𝓓.hsmooth (H ∘ X) π₀ U s ∧
    RepresentsEigenrow 𝓓 X U x s f ∧
    (∀ R : Face, R ⊂ S → constantTerm F i ν R (evaluate F G f.val) = 0) ∧
    y = constantTerm F i ν S (evaluate F G f.val)

/-- Projection to Hilbert vectors of the pairs meeting a family of conditions. -/
def representedFaceRows (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (D : Finset Face) (s : ℝ) : Submodule ℂ E :=
  (representedFacePairs 𝓓 hi hν X U D s).map (LinearMap.fst ℂ E C)

variable {𝓓 hi hν} {X : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

local notation "D₀" => lowerCutoffFaces Δ

omit [Mono i.hom.hom.left] in
theorem mem_representedFaceRows {D : Finset Face} {s : ℝ} {x : E} :
    x ∈ representedFaceRows 𝓓 hi hν X U D s ↔ x ∈ discreteEigenblock 𝓓.hsmooth (H ∘ X) π₀ U s ∧
      ∃ f : C, RepresentsEigenrow 𝓓 X U x s f ∧ ∀ S ∈ D, CT S f = 0 := by
  constructor
  · rintro ⟨⟨z, f⟩, h, rfl⟩
    exact ⟨h.1, f, h.2⟩
  · rintro ⟨hx, f, hf⟩
    exact ⟨(x, f), ⟨hx, hf⟩, rfl⟩

/-- Counting in the maximal sector controls the span of *all* represented
rows with vanishing lower constant terms, including nonorthogonal families. -/
theorem HasMaximalSectorCount.lower_kernel (hν : IsGenericCocharacter i ν)
    (hc : HasMaximalSectorCount 𝓓 hi ν X) (hle : finiteLevel U ≤ 𝓓.K)
    (hU : IsCompact (U : Set Hf)) :
    HasPolynomialRowSpan (fun s x => x ∈ representedFaceRows 𝓓 hi hν X U D₀ s) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter 𝓓.hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G 𝓓.hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology (CanonicalQuotient F G) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable _
  let V := representedFaceRows 𝓓 hi hν X U D₀
  have hρ := norm_canonicalL2RightAction 𝓓.hG
  have hsub (s : ℝ) : V s ≤ discreteEigenblock 𝓓.hsmooth (H ∘ X) π₀ U s :=
    fun _ hx => (mem_representedFaceRows.mp hx).1
  have ho : Pairwise fun s t => V s ⟂ V t := by
    intro s t hst
    exact (discreteEigenblock_orthogonal (hs := 𝓓.hsmooth) (X := H ∘ X) (U := U)
      hρ (show (s : ℂ) ≠ (t : ℂ) from fun h => hst (Complex.ofReal_injective h))).mono (hsub s) (hsub t)
  obtain ⟨I, e, s, he, hm, hd⟩ := orthonormal_of_orthogonal_submodules V ho
  choose f hf hz using fun j => (mem_representedFaceRows.mp (hm j)).2
  have hvan (j : I) : VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G (f j).val) := by
    intro S hS hne z
    obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp hS
    have hleS := Finset.mem_powerset.mp hmem
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hleS, hne'⟩)
    have hz' := hz j S (Finset.mem_filter.mpr ⟨hmem, by omega⟩)
    rw [standardFaceMap_apply 𝓓 hi hν S hleS] at hz'
    exact congrFun hz' z
  obtain ⟨B, k, hcount⟩ := hc hle hU (W := ⨆ s, V s) he
    (inf_le_right.trans ((Submodule.le_topologicalClosure _).trans hd))
    (s := s) (fun j => hsub _ (hm j)) hf hvan
  refine ⟨B, hcount.nonneg, k, ?_⟩
  intro R hR J _ t v ht hv
  exact hcount.span hρ hR v (fun j => (le_iSup V (t j)) (hv j))
    (fun j => ⟨t j, ht j, hsub _ (hv j)⟩)

/-- Counting the boundary images on each lower face, restricted to rows
vanishing on all of its strict subfaces, removes all lower constraints. -/
theorem HasMaximalSectorCount.of_lower_images (hν : IsGenericCocharacter i ν)
    (hc : HasMaximalSectorCount 𝓓 hi ν X) (hle : finiteLevel U ≤ 𝓓.K)
    (hU : IsCompact (U : Set Hf))
    (him : ∀ S ∈ D₀, HasPolynomialRowSpan (cuspidalFaceImages (i := i) (ν := ν) 𝓓 X U S)) :
    HasPolynomialRowSpan (fun s x => x ∈ representedFaceRows 𝓓 hi hν X U ∅ s) := by
  obtain ⟨L, hL⟩ := exists_standardFaceOperator 𝓓 hi hν X
  refine HasPolynomialRowSpan.of_flag D₀ Finset.card
    (fun D s x => x ∈ representedFaceRows 𝓓 hi hν X U D s) (hc.lower_kernel hν hle hU) ?_
  intro D S _ hS _ hsub hker
  obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hS
  have hleS := Finset.mem_powerset.mp hmem
  let B := (LinearMap.fst ℂ E C).prod ((standardFaceMap 𝓓 hi hν S).comp (LinearMap.snd ℂ E C))
  refine HasPolynomialRowSpan.of_image hker (him S hS)
    (fun s => (representedFacePairs 𝓓 hi hν X U D s).map B) L ?_ ?_
  · rintro s x ⟨⟨z, f⟩, hp, hxy⟩
    obtain ⟨rfl, hz⟩ := Prod.mk.inj (show (z, standardFaceMap 𝓓 hi hν S f) = (x, 0) from hxy)
    refine mem_representedFaceRows.mpr ⟨hp.1, f, hp.2.1, ?_⟩
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | h
    · exact hz
    · exact hp.2.2 _ h
  · intro s x hx
    obtain ⟨hrow, f, hf, hz⟩ := mem_representedFaceRows.mp hx
    refine ⟨standardFaceMap 𝓓 hi hν S f, ⟨(x, f), ⟨hrow, hf, hz⟩, rfl⟩, hL S hf,
      x, f, hrow, hf, ?_, standardFaceMap_apply 𝓓 hi hν S hleS f⟩
    intro R hR
    have hlt := Finset.card_lt_card hR
    have hleR := Finset.Subset.trans hR.1 hleS
    have hd := hsub R (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hleR, by omega⟩) hlt
    rw [← standardFaceMap_apply 𝓓 hi hν R hleR]
    exact hz R hd

/-- A polynomial bound for each of the lower images at each level, together
with the count for the maximal sector, gives the discrete trace class estimate. -/
theorem HasMaximalSectorCount.traceClass_of_lower_images (hν : IsGenericCocharacter i ν)
    {J : Finset (Fin n)} (hc : HasMaximalSectorCount 𝓓 hi ν X) (hX : AdaptedFrame 𝓓.hsmooth K∞ X J)
    (him : ∀ {U : OpenSubgroup Hf}, finiteLevel U ≤ 𝓓.K → IsCompact (U : Set Hf) →
      ∀ S ∈ D₀, HasPolynomialRowSpan (cuspidalFaceImages (i := i) (ν := ν) 𝓓 X U S)) :
    CanonicalDiscreteTraceClass 𝓓.hG := by
  obtain ⟨𝓑, hB, ho, hd⟩ := exists_residualSummands 𝓓.hG
  apply (residualCount_iff_canonicalTraceClass hX 𝓓.hmax.isMaximalCompact_comap_ofInfinite.1).mp
  intro U hU
  obtain ⟨L, hL, hLU, hLK⟩ := exists_finiteLevel_le_maximalCompact 𝓓.hmax hU
  obtain ⟨I, e, s, lab, he, hspan, hj⟩ := exists_jointFiniteBasis 𝓓.hG 𝓓.hmax hX hL 𝓑
    (fun W hW => (hB W hW).1) ho hd
  choose f hf using fun j : I => exists_representative_of_joint (𝓓 := 𝓓) (X := X) (U := L)
    (s := s j) (x := e j) (W := (lab j).val) (hB _ (lab j).property).1 (hj j).2
  obtain ⟨B, _, k, hcount⟩ := hc.of_lower_images hν hLK hL (him hLK hL)
  refine ⟨B, k, EigenrowBoundOn.of_le_level ?_ hLU⟩
  refine eigenrowBoundOn_of_spanning hspan (s := s) (fun j => (hj j).2.2.2) ?_
  intro R hR N _ u hu
  have hdim := hcount R hR N (s ∘ u) (e ∘ u) hu (fun j =>
    mem_representedFaceRows.mpr ⟨(hj (u j)).2.2, f (u j), hf (u j), by simp⟩)
  rw [finrank_span_eq_card (he.comp u u.injective).linearIndependent] at hdim
  exact hdim

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
