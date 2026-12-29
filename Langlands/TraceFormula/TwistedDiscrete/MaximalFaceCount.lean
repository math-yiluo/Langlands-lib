import Langlands.TraceFormula.TwistedDiscrete.RayBoundaryModes
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceIntegral

/-! # Polynomial spectral counting with only maximal proper constant terms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G

set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν hG hi)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
open Langlands.Analysis Langlands.Global.InfiniteAdelicGroupPoints
local notation "pb" => canonicalNormOnePullback hG
local notation "C" => ContinuousRationalFunctions F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "ω" => ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν)

/-- Uniform polynomial bound on finite selections of low boundary modes for a single
maximal parabolic, in a normal coordinate of speed `w` starting at `b`. -/
def HasPolynomialFaceModes (j : Faces) (b : ℝ) {I : Type} (f : I → C) (s : I → ℝ) : Prop :=
  ∃ (w K₀ : ℝ) (k : ℕ), 0 < w ∧ 0 ≤ K₀ ∧
    ∀ R : ℝ, 1 ≤ R → ∀ (N : Type) [Fintype N] (u : N ↪ I),
      (∀ i, ‖(s (u i) : ℂ)‖ ≤ R) → ∀ c : ℝ, 0 < c →
        HasBoundaryModePairing (fun t i l => c • maximalFacePairing hG hi hν hK j
          (f (u i)) (f (u l)) (b + w * t)) (s ∘ u) (K₀ * R ^ k)

variable {hG hi D hK hρ} {T₀ v : V T} {S : ℝ → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  [∀ a, CompleteSpace (S a)]

omit [IsAffineHom G.X.hom] in
theorem HasRayBoundaryData.mono {I : Type} [Fintype I] {e : I → E} {s : I → ℝ}
    {b c : ℝ} (h : HasRayBoundaryData S e s b) (hle : b ≤ c) : HasRayBoundaryData S e s c := by
  obtain ⟨J, B, _, _, _, f, q, u, r, hu, hr, hq, ho, hp, hdim⟩ := h
  exact ⟨J, B, inferInstance, inferInstance, inferInstance, f, q, u, r, hu, hr, hq, ho, hp, hdim.trans hle⟩

open private affine_tail_integral from Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryValues

private theorem moving_integral (g : ℝ → ℂ) (s v a : ℝ) {w : ℝ} (hw : 0 < w) (c : ℝ≥0) :
    (c : ℂ) * (∫ x in Set.Ioi (s + a * v), g x) =
      ∫ t in Set.Ioi (v / w * a), ((c : ℝ) * w) • g (s + w * t) := by
  have h := affine_tail_integral g s (v / w * a) hw
  rw [show v / w * a * w = a * v by field_simp] at h
  rw [h, integral_smul, ← smul_smul]
  exact Complex.real_smul.symm

include hν in
/-- Individual polynomial mode estimates give the joint one-sided data on a ray.
The face velocities need not agree with the normalizations of the radial equations. -/
theorem IsArthurProjectionRay.maximal_boundary (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
    {I : Type} {e : I → E} (f : I → C) (s : I → ℝ)
    (hrep : ∀ i, (pb (e i) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (evaluate F G (f i)))
    (hz : ∀ i, VanishingLowerConstantTerms hG hi (ν := ν) (evaluate F G (f i)))
    (hI : ∀ a : ℝ, 0 ≤ a → ∀ i l,
      HasMaximalCutoffIntegrals hG hi D hK hρ (truncationAlong T₀ v a) (f i) (f l))
    (hm : ∀ j : Faces, HasPolynomialFaceModes hG hi hν hK j (ω (maximalFaceRoot hG hi j) T₀) f s) :
    ∃ (K₀ : ℝ) (k : ℕ), 0 ≤ K₀ ∧ ∀ R : ℝ, 1 ≤ R → ∀ (N : Type) [Fintype N] (u : N ↪ I),
      (∀ i, ‖(s (u i) : ℂ)‖ ≤ R) → HasRayBoundaryData S (e ∘ u) (s ∘ u) (K₀ * R ^ k) := by
  classical
  obtain ⟨c, hc, hpair⟩ := exists_integral_maximalFaces hG hi hν D hK hρ
  unfold HasPolynomialFaceModes at hm
  choose w B k hw hB hmode using hm
  refine ⟨∑ j, B j, Finset.univ.sup k, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro R hR N _ u hu
  let r (j : Faces) := ω (maximalFaceRoot hG hi j) v / w j
  let g (j : Faces) (t : ℝ) (i l : N) := ((c j : ℝ) * w j) •
    maximalFacePairing hG hi hν hK j (f (u i)) (f (u l)) (ω (maximalFaceRoot hG hi j) T₀ + w j * t)
  have hr (j : Faces) : 0 ≤ r j := by
    have ha := ((mem_maximalFace_complement hG hi j).mpr rfl).1
    exact div_nonneg (fullWeight_pos_of_simple_pos hG hi hν D hS.1 ha).le (hw j).le
  have hg (j : Faces) : HasBoundaryModePairing (g j) (s ∘ u) (B j * R ^ k j) :=
    hmode j R hR N u hu _ (mul_pos (NNReal.coe_pos.mpr (hc j)) (hw j))
  refine (HasRayBoundaryData.of_faces g r _ hr hg (e := e ∘ u) (S := S) ?_).mono ?_
  · intro a ha i l
    simp only [Function.comp_apply]
    rw [rayTail, hpair _ _ (hS.2.1 a ha).1 _ _ _ _ (hrep (u i)) (hrep (u l)) (hz _) (hI a ha _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [truncationAlong, map_add, map_smul, smul_eq_mul]
    exact moving_integral _ _ _ _ (hw j) _
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (Finset.le_sup hj)) (hB j)

variable {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {d n : ℕ} {X : Fin n → smoothModel F d}

include hν in
/-- Count a sector of the discrete spectrum covered by orthonormal rows with
vanishing lower terms and individually controlled maximal constant terms. -/
theorem IsArthurProjectionRay.eigenrowBound_of_maximal (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
    (hmax : IsMaximalCompactSubgroup F G K) (hle : finiteLevel U ≤ K)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤)
    {W : Submodule ℂ E} {I : Type} {e : I → E} {s : I → ℝ} (he : Orthonormal ℂ e)
    (hcover : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ W ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (hrow : ∀ j, e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U (s j))
    (f : I → C)
    (hrep : ∀ i, (pb (e i) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (evaluate F G (f i)))
    (hz : ∀ i, VanishingLowerConstantTerms hG hi (ν := ν) (evaluate F G (f i)))
    (hI : ∀ a : ℝ, 0 ≤ a → ∀ i l,
      HasMaximalCutoffIntegrals hG hi D hK hρ (truncationAlong T₀ v a) (f i) (f l))
    (hm : ∀ j : Faces, HasPolynomialFaceModes hG hi hν hK j (ω (maximalFaceRoot hG hi j) T₀) f s) :
    ∃ (D : ℝ) (n : ℕ), EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U W D n := by
  obtain ⟨K₀, k, hK₀, hdata⟩ := hS.maximal_boundary hν f s hrep hz hI hm
  exact hS.eigenrowBound hν hmax hle hU hs hX he hcover hrow hK₀ hdata

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
