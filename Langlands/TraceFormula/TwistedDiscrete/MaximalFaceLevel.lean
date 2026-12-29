import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceCount
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSections
import Langlands.Global.ArthurTruncationRay
import Langlands.Stabilization.Spectral.MaximalCutoffIntegrability

/-! # Maximal-face counting at a fixed finite level -/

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

open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  {𝓓 : InductionData F G} (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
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
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG

/-- A common regularity threshold for the one-sided integrals of a family. -/
def HasHighMaximalIntegrals {I : Type} (f : I → C) : Prop :=
  ∃ c : ℝ, ∀ Tp : V T, (∀ α ∈ Δ, c < eval T α Tp) → ∀ j l,
    HasMaximalCutoffIntegrals 𝓓.hG hi D hK hρ Tp (f j).val (f l).val

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The cocharacter gives an arbitrarily deep base and a positive direction,
including the vacuous case of no simple roots. -/
theorem exists_high_positive_ray (c : ℝ) :
    ∃ T₀ v : V T, (∀ α ∈ Δ, c < eval T α T₀) ∧ ∀ α ∈ Δ, 0 < eval T α v := by
  let v := (1 : ℝ) ⊗ₜ[ℤ] ν
  refine ⟨(max c 0 + 1) • v, v, ?_, fun _ h => cocharacter_simple_pos h⟩
  intro α hα
  have hpos := (simpleRelativeRoots_subset_positive i ν hα).2
  have hone : 1 ≤ eval T α v := by
    rw [show v = (1 : ℝ) ⊗ₜ[ℤ] ν from rfl, eval_tmul, one_mul]
    exact_mod_cast (Int.add_one_le_of_lt hpos)
  rw [map_smul, smul_eq_mul]
  exact (lt_add_of_le_of_pos (le_max_left c 0) zero_lt_one).trans_le
    (le_mul_of_one_le_right (by positivity) hone)

variable {D hK hρ}

/-- Absorb the integrability and projection thresholds by choosing a common ray. -/
theorem HasHighMaximalIntegrals.exists_ray {I : Type} {f : I → C}
    (h : HasHighMaximalIntegrals (𝓓 := 𝓓) (hi := hi) D hK hρ f)
    (hgen : IsGenericCocharacter i ν) :
    ∃ (T₀ v : V T) (S : ℝ → Submodule ℂ E) (_ : ∀ a, CompleteSpace (S a)),
      IsArthurProjectionRay 𝓓.hG hi D hK hρ T₀ v S ∧
      ∀ a : ℝ, 0 ≤ a → ∀ j l, HasMaximalCutoffIntegrals 𝓓.hG hi D hK hρ
        (truncationAlong T₀ v a) (f j).val (f l).val := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := exists_arthurProjectionRay 𝓓.hG hi hgen D hK hρ
  obtain ⟨T₀, v, hT, hv⟩ := exists_high_positive_ray (i := i) (ν := ν) (max c d)
  obtain ⟨S, hSc, hS⟩ := hd T₀ (fun α hα => (le_max_right _ _).trans_lt (hT α hα)) v hv
  refine ⟨T₀, v, S, hSc, hS, fun a ha => hc _ ?_⟩
  intro α hα
  rw [truncationAlong, map_add, map_smul, smul_eq_mul]
  exact ((le_max_left _ _).trans_lt (hT α hα)).trans_le
    (le_add_of_nonneg_right (mul_nonneg ha (hv α hα).le))

/-- A polynomial count for any covered discrete sector of represented rows with
vanishing lower constant terms. Mode estimates can be established separately for
each face and each starting coordinate. -/
theorem HasHighMaximalIntegrals.eigenrowBound {I : Type} {f : I → C}
    (h : HasHighMaximalIntegrals (𝓓 := 𝓓) (hi := hi) D hK hρ f)
    {U : OpenSubgroup Hf} (hle : finiteLevel U ≤ 𝓓.K) (hU : IsCompact (U : Set Hf))
    {n : ℕ} {X : Fin n → smoothModel F 𝓓.d} {J : Finset (Fin n)}
    (hX : AdaptedFrame 𝓓.hsmooth (𝓓.K.comap (ofInfinite F G).toMonoidHom) X J)
    {W : Submodule ℂ E} {e : I → E} {s : I → ℝ} (he : Orthonormal ℂ e)
    (hcover : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ W ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (hrow : ∀ j, e j ∈ discreteEigenblock 𝓓.hsmooth (Z ∘ X) π₀ U (s j))
    (hrep : ∀ j, RepresentsEigenrow 𝓓 X U (e j) (s j) (f j))
    (hz : ∀ j, VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G (f j).val))
    (hm : ∀ (j : Faces) (b : ℝ),
      HasPolynomialFaceModes 𝓓.hG hi hν hK j b (fun l => (f l).val) s) :
    ∃ (B : ℝ) (k : ℕ), EigenrowBoundOn 𝓓.hsmooth (Z ∘ X) π₀ U W B k := by
  obtain ⟨T₀, v, S, hSc, hS, hI⟩ := h.exists_ray hν
  exact hS.eigenrowBound_of_maximal hν 𝓓.hmax hle hU 𝓓.hsmooth hX.1 he hcover hrow
    (fun l => (f l).val) (fun j => (hrep j).restrict.2) hz hI (fun j => hm j _)

open Langlands.Stabilization.Spectral

/-- The common threshold of the one-sided integrability statement works
simultaneously for all ordered pairs of represented rows in the family. -/
theorem IsMaximalFaceCompact.high_integrals (h : IsMaximalFaceCompact hi hν 𝓓)
    (hI : MaximalCutoffIntegrabilityStatement) (D : RelativeRootReflectionData i)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    {I : Type} {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
    {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {e : I → Lp ℂ 2 (canonicalMeasure F G)} {s : I → ℝ}
    {f : I → FinitePlotSmoothRationalFunctions F G}
    (hrep : ∀ j, RepresentsEigenrow 𝓓 X U (e j) (s j) (f j))
    (hz : ∀ j, VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G (f j).val)) :
    HasHighMaximalIntegrals (𝓓 := 𝓓) (hi := hi) D h.1 hρ f := by
  obtain ⟨c, hc⟩ := hI 𝓓 hi hν D h.1 hρ h.2.1 h.2.2.1
  refine ⟨c, ?_⟩
  intro Tp hT j l S hS
  have hs := Finset.mem_filter.mp hS
  exact hc Tp hT (hrep j) (hrep l) S
    (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hs.1)) hs.2
    (fun _ hlt => (hz l).strict ⟨S, hS⟩ hlt)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
