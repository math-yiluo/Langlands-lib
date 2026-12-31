import Langlands.TraceFormula.TwistedDiscrete.LowerConstantTermFiltration
import Langlands.TraceFormula.TwistedDiscrete.CorootSectionRecovery
import Langlands.TraceFormula.TwistedDiscrete.CorootCountingFrame

/-! # Discrete trace class from the lower scalar modes -/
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
  {ν : cocharacterLattice T} {𝓓 : InductionData F G}
  {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  {n : ℕ} {X : Fin n → smoothModel F 𝓓.d} {J : Finset (Fin n)}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "Face" => Finset (characterLattice T)
set_option quotPrecheck false
local notation "Δ" => simpleFinset ν 𝓓.hG hi
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν

/-- The scalar mode bounds required by the lower stages of the filtration.
Each finite level and each face may have its own constants and power. -/
def HasLowerFaceModes (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (X : Fin n → smoothModel F D.d) : Prop :=
  ∀ {U : OpenSubgroup Hf}, finiteLevel U ≤ D.K → IsCompact (U : Set Hf) →
    ∀ Q : Langlands.Global.StandardIndex F G fam.i fam.ν,
      Q.val.ncard + 2 ≤ (simpleRelativeRoots fam.i fam.ν).ncard →
        HasPolynomialCorootModes D fam Q X U

variable (hi hν)

private theorem faceIndex_val {S : Face} (hS : S ⊆ Δ) :
    ((𝓕).finsetIndex S).val = (S : Set (characterLattice T)) :=
  Set.inter_eq_left.mpr fun _ ha => (mem_simpleFinset 𝓓.hG hi).mp (hS ha)

/-- The vanishing conditions on finite sets of simple roots give the
vanishing conditions for all strict subindices of the standard family. -/
theorem cuspidalFaceImages.toFamily {S : Face} (hS : S ⊆ Δ) {U : OpenSubgroup Hf}
    {s : ℝ} {ψ : A → ℂ} (h : cuspidalFaceImages (i := i) (ν := ν) 𝓓 X U S s ψ) :
    IsCuspidalFaceTerm 𝓓 (𝓕) ((𝓕).finsetIndex S) X U s ψ := by
  obtain ⟨x, f, hx, hf, hz, rfl⟩ := h
  refine ⟨x, f, hx, hf, ?_, constantTerm_eq_familyConstantTerm 𝓓.hG hi hν hS _⟩
  intro I hI
  have hlt : I.val ⊂ (S : Set (characterLattice T)) := by
    rw [← faceIndex_val (𝓓 := 𝓓) hi hν hS]
    exact hI
  let hfin := S.finite_toSet.subset hlt.1
  have hle : hfin.toFinset ⊂ S :=
    Finset.coe_ssubset.mp (by rw [hfin.coe_toFinset]; exact hlt)
  have he := hz hfin.toFinset hle
  have hsub := hle.1.trans hS
  have hidx : (𝓕).finsetIndex hfin.toFinset = I :=
    Subtype.ext ((faceIndex_val (𝓓 := 𝓓) hi hν hsub).trans hfin.coe_toFinset)
  rw [constantTerm_eq_familyConstantTerm 𝓓.hG hi hν hsub, hidx] at he
  exact he

variable {hi hν}

/-- On the same frame, the maximal sector bound and lower scalar estimates
give the discrete trace class conclusion assuming it for smaller Levis. -/
theorem IsCorootCountingFrame.traceClass (hX : IsCorootCountingFrame 𝓓 X J)
    (h : IsMaximalFaceCompact hi hν 𝓓) (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (hc : CuspidalHeightSectionStatement)
    (hI : MaximalCutoffIntegrabilityStatement) (hir : InducingRadialStatement)
    (ht : ∀ Q : Langlands.Global.StandardIndex F G i ν,
      Q.val.ncard < (simpleRelativeRoots i ν).ncard →
        CanonicalDiscreteTraceClass ((𝓕).isCompatible Q).levi.isConnectedReductive)
    (hm : HasLowerFaceModes 𝓓 (𝓕) X) : CanonicalDiscreteTraceClass 𝓓.hG := by
  have hcard : (Δ).card = (simpleRelativeRoots i ν).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    exact mem_simpleFinset 𝓓.hG hi
  have hmax : HasMaximalSectorCount 𝓓 hi ν X := by
    apply hX.sector_count h hs hb hc hI
    intro S
    apply ht
    change (S.val : Set (characterLattice T)).ncard < _
    rw [Set.ncard_coe_finset, ← hcard]
    have hs' : (Δ).card - S.val.card = 1 := (Finset.mem_filter.mp S.property).2
    omega
  apply hmax.traceClass_of_lower_images hν hX.1
  intro U hle hU S hS
  obtain ⟨hsub, hd⟩ := Finset.mem_filter.mp hS
  have hleS := Finset.mem_powerset.mp hsub
  let Q := (𝓕).finsetIndex S
  have hr : Q.val.ncard + 2 ≤ (simpleRelativeRoots i ν).ncard := by
    rw [← hcard, faceIndex_val (𝓓 := 𝓓) hi hν hleS, Set.ncard_coe_finset]
    exact hd
  have hbot := isIwasawaCompact_familyBot 𝓓.hG hi hν h.1
  have hK := (𝓕).isIwasawaCompact_index hbot Q
  obtain ⟨_, _, hv⟩ := hX.2 (𝓕) Q hK hbot h.2.2.2
  have hp := HasPolynomialCorootModes.rowSpan (𝓕) Q hK hir hbot h.2.2.2 hX.1 hle hU hv
    (ht Q (by omega)) (hm hle hU Q hr)
  exact hp.mono fun _ _ => cuspidalFaceImages.toFamily hi hν hleS

/-- Induction on the number of simple relative roots. The scalar hypothesis
only concerns faces missing at least two roots, so it is empty in the two
smallest ranks. -/
theorem canonicalTraceClass_of_lower_modes (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (hc : CuspidalHeightSectionStatement)
    (hI : MaximalCutoffIntegrabilityStatement) (hir : InducingRadialStatement)
    (hframe : ∀ {H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
      {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H} [Mono j.hom.hom.left]
      {ν' : cocharacterLattice S}, IsConnectedReductive H →
      ∀ (hj : IsMaximalSplitTorus j) (hν' : IsGenericCocharacter j ν'),
      ∃ (D : InductionData F H) (m : ℕ) (Y : Fin m → smoothModel F D.d) (I : Finset (Fin m)),
        IsMaximalFaceCompact hj hν' D ∧ IsCorootCountingFrame D Y I ∧
        HasLowerFaceModes D (StandardParabolicFamily.ofMaximalSplitTorus D.hG j hj ν' hν') Y)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) :
    CanonicalDiscreteTraceClass hG := by
  generalize hn : (simpleRelativeRoots i ν).ncard = r
  induction r using Nat.strong_induction_on generalizing G T with
  | h r ih =>
    obtain ⟨D, m, Y, I, hD, hY, hm⟩ := hframe hG hi hν
    refine hY.traceClass hD hs hb hc hI hir ?_ hm
    intro Q hQ
    let fam := StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν
    let hM := (fam.isCompatible Q).levi.isConnectedReductive
    let := hM.isAffineHom
    obtain ⟨ht, hg, hΔ, -⟩ := fam.intrinsicStandardRootData Q
    let := ht.isSplitSubtorus.mono
    exact ih _ (hQ.trans_eq hn) hM ht hg (congrArg Set.ncard hΔ)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
