import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceIntegral
import Langlands.TraceFormula.TwistedDiscrete.LowRankTraceClass
import Langlands.Stabilization.Spectral.CuspidalHeightSection
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermCompact

/-! # Simultaneous compact data and lower constant terms of a maximal face -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
local notation "A" => AdelicGroupPoints F G

/-- Simultaneous Iwasawa, positive-torus and Levi compactness properties used in
the maximal boundary calculation. -/
def IsMaximalFaceCompact (𝓓 : InductionData F G) : Prop :=
  let fam := StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
  IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K ∧
    (∀ L : ArthurTruncation.StandardIndex 𝓓.hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν L.roots) 𝓓.K) ∧
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j 𝓓.K) ∧
    ∀ L : Langlands.Global.StandardIndex F G i ν, IsMaximalCompactSubgroup F (fam.M L)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)

/-- A single choice of induction data works for all maximal faces. -/
theorem exists_maximalFaceCompact (hG : IsConnectedReductive G) :
    ∃ 𝓓 : InductionData F G, IsMaximalFaceCompact hi hν 𝓓 := by
  obtain ⟨K, hmax, hK, hI, hpos, hM⟩ := exists_mainTermSplittingCompact F G T i ν hG hi hν
  obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
  obtain ⟨N, ρ, hρ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization G hG
  exact ⟨⟨hG, K, hmax, N, ρ, hρ, d, hd, adelicDifferentialCommutator_of_smooth F G hd⟩,
    hK, hI, hpos, hM⟩

variable {hi hν} {hG : IsConnectedReductive G} {𝓓 : InductionData F G}
local notation "Δf" => simpleFinset ν hG hi

omit [IsAffine G.X.left] in
/-- Every strict subface of a maximal face misses at least two simple roots. -/
theorem VanishingLowerConstantTerms.strict {f : A → ℂ}
    (hz : VanishingLowerConstantTerms hG hi (ν := ν) f)
    (S : ↥(maximalCutoffFaces ν hG hi)) {I : Finset (characterLattice T)} (hI : I ⊂ S.val) :
    ∀ x, constantTerm F i ν I f x = 0 := by
  have hS := Finset.mem_filter.mp S.property
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS.1)
  have hlt := Finset.card_lt_card hI
  have hc : (Δf).card - S.val.card = 1 := hS.2
  have hn : I ≠ Δf := fun he => (by rw [he] at hlt; omega)
  exact hz I (Finset.mem_erase.mpr ⟨hn, Finset.mem_powerset.mpr (hI.1.trans hsub)⟩) (by omega)

variable (hν)
local notation "fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- Pass from finite root sets in truncation to all smaller indices in the standard family. -/
theorem VanishingLowerConstantTerms.below {f : A → ℂ}
    (hz : VanishingLowerConstantTerms hG hi (ν := ν) f)
    (S : ↥(maximalCutoffFaces ν hG hi)) (I : Langlands.Global.StandardIndex F G i ν)
    (hI : I < maximalFaceIndex hG hi S) : (fam).constantTerm I f = 0 := by
  have hlt : I.val ⊂ (S.val : Set (characterLattice T)) := hI
  let hfin := S.val.finite_toSet.subset hlt.1
  have hle : hfin.toFinset ⊂ S.val := Finset.coe_ssubset.mp (by rw [hfin.coe_toFinset]; exact hlt)
  have he := hz.strict S hle
  rw [hfin.coe_toFinset] at he
  have hcomp : (fam).iU I ≫ (fam).p I = Standard.unipotentHom i ν I.val :=
    Standard.unipotentToParabolic_comp i ν I.val
  exact (congrFun (Idempotence.subgroupConstantTerm_congr_hom (F := F) hcomp) f).trans (funext he)

variable {hν}
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν 𝓓.hG hi)

/-- The Iwasawa compact for a maximal face, using its standard family index. -/
theorem IsMaximalFaceCompact.iwasawa (h : IsMaximalFaceCompact hi hν 𝓓) (S : Faces) :
    IsIwasawaCompact ((𝓕).p (maximalFaceIndex 𝓓.hG hi S)) 𝓓.K :=
  h.2.1 ⟨S.val, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.property).1⟩

/-- At every split height a represented row with lower terms zero supplies an inducing form. -/
theorem IsMaximalFaceCompact.section_mem (h : IsMaximalFaceCompact hi hν 𝓓)
    (hs : CuspidalHeightSectionStatement) (S : Faces) {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
    {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : Lp ℂ 2 (canonicalMeasure F G)}
    {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G} (hf : RepresentsEigenrow 𝓓 X U x s f)
    (hz : VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G f.val)) :
    let J := maximalFaceIndex 𝓓.hG hi S
    ∀ b, heightSection (𝓕) J (h.iwasawa S) ((𝓕).constantTerm J (evaluate F G f.val)) b ∈
      inducingForms (InducingParabolic.ofStandard 𝓓 (𝓕) J (h.iwasawa S)) := by
  intro J b
  exact (hs 𝓓 (𝓕) J (h.iwasawa S) (isIwasawaCompact_familyBot 𝓓.hG hi hν h.1)
    h.2.2.2 f.val hf.1 (hz.below hν S) b).2.1

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
