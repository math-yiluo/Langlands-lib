import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceDecay
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceModes
import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof

/-! # Joint polynomial bounds from trace class on a maximal Levi -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Global.AdelicSiegelFactors
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

variable {I : Type}

/-- A joint polynomial bound on the dimension required for the coefficients
of all low rows, with orthogonality at distinct spectral thresholds. -/
def HasPolynomialProfileModes {Ω : Type} [MeasurableSpace Ω] (ν₀ : Measure Ω)
    (p : I → Ω → ℝ → ℂ) (s : I → ℝ) : Prop :=
  ∃ (P : I → Finset ℝ) (r : I → ℝ → ℝ) (b : I → ℝ → Lp ℂ 2 ν₀),
    (∀ i q, 0 < r i q) ∧ (∀ i q, q ∉ P i → b i q = 0) ∧
    (∀ i q, b i q ≠ 0 → s i + r i q ^ 2 = q) ∧
    (∀ i (t : ℝ), ∀ᵐ y ∂ν₀, p i y t = (∑ q ∈ P i, Real.exp (-r i q * t) • b i q : Lp ℂ 2 ν₀) y) ∧
    (∀ i j q q', q ≠ q' → ⟪b i q, b j q'⟫_ℂ = 0) ∧
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ W : Submodule ℂ (Lp ℂ 2 ν₀),
      FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ k ∧
        ∀ i, ‖(s i : ℂ)‖ ≤ R → ∀ q, b i q ∈ W

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G} {n : ℕ} {X : Fin n → smoothModel F 𝓓.d} {J : Finset (Fin n)}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {s : I → ℝ}
local notation "Hf" => FiniteAdelicGroupPoints F G
set_option quotPrecheck false in
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG

section Induction

variable {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (Y : InducingParabolic 𝓓 M)
local notation "Ω" => normOneSubgroup F M × 𝓓.K
local notation "dm" => Measure.restrict (Measure.haar : Measure (normOneSubgroup F M))
  (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M) (isDiscrete_rationalNormOneSubgroup F M))
set_option quotPrecheck false in
local notation "μ" => Measure.prod dm (compactHaarProbability F G 𝓓.K Y.hK.isCompact)

/-- The same bound on the backward exponents works for the whole family. The
cost of changing from the row cutoff to the Levi cutoff is a constant factor. -/
theorem HasPolynomialProfileModes.of_decay {Γ : Subgroup (AdelicGroupPoints F G)}
    (R : Y.RealizedAction 1 Γ) (ht : HasHilbertSchmidtTests R.ρ)
    (hX : AdaptedFrame 𝓓.hsmooth K∞ X J) (hU : IsCompact (U : Set Hf))
    {d : ℝ} {p : I → Ω → ℝ → ℂ}
    (h : ∀ i, HasDecayingEigenSections R X U d (s i) (p i)) :
    HasPolynomialProfileModes μ p s := by
  unfold HasDecayingEigenSections at h
  choose P r b hr hz hq hsec he using h
  let w (a : I × ℝ) := b a.1 a.2
  let v (a : I × ℝ) := (a.2 : ℂ)
  obtain ⟨z, hrow, hfix, hg⟩ := boundarySection_gram (Y := Y) (R := R) (hs := 𝓓.hsmooth)
    (X := Z ∘ X) (U := U) (b := w) (s := v) (fun a => hsec a.1 a.2)
  obtain ⟨ho, C, k, hC, hdim⟩ := ht.gramBound R.right.norm 𝓓.hG R.right.continuous
    (Ordinary.induced_centre R) hU 𝓓.hsmooth hX.1 hrow hfix hg
  let a := 1 + d ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨P, r, b, hr, hz, fun i q hn => (hq i q (Classical.byContradiction fun heq => hn (hz i q heq))).2,
    he, fun i j q q' hne => ho (i,q) (j,q') (fun heq => hne (Complex.ofReal_injective heq)),
    C * a ^ k, k, mul_nonneg hC (pow_nonneg (zero_le_one.trans ha) _), ?_⟩
  intro L hL
  obtain ⟨W, hfin, hdim', hw⟩ := hdim (a * L) (one_le_mul_of_one_le_of_one_le ha hL)
  rw [mul_pow, ← mul_assoc] at hdim'
  refine ⟨W, hfin, hdim', fun i hi q => ?_⟩
  by_cases hmem : q ∈ P i
  · apply hw (i,q)
    obtain ⟨hb, heq⟩ := hq i q hmem
    rw [Complex.norm_real, Real.norm_eq_abs] at hi
    change ‖(q : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, ← heq]
    calc
      _ ≤ |s i| + |r i q ^ 2| := abs_add_le _ _
      _ ≤ L + d ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg (r i q))]
        exact add_le_add hi (pow_le_pow_left₀ (hr i q).le hb.le _)
      _ ≤ _ := by unfold a; nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hL)]
  · rw [hz i q hmem]
    exact W.zero_mem

/-- Trace class on the actual Levi provides the induced spectral estimate.
One realization of the induced right action is used for every row. -/
theorem HasPolynomialProfileModes.of_inducing (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement)
    (ht : CanonicalDiscreteTraceClass Y.r.isCompatible.levi.isConnectedReductive)
    (hX : AdaptedFrame 𝓓.hsmooth K∞ X J) (hU : IsCompact (U : Set Hf))
    {d : ℝ} {p : I → Ω → ℝ → ℂ}
    (hr : ∀ i, HasInducingRadialExpansion Y X U (s i) (p i))
    (h₂ : ∀ i, ∀ᵐ y ∂μ, HasRadialL2Bound d (p i y)) :
    HasPolynomialProfileModes μ p s := by
  obtain ⟨-, ⟨ρ, hρ⟩, hm⟩ := inducedRealization F G Y
  let Γ := parabolicQuotientSubgroup F Y.p Y.iU Y.l
  obtain ⟨⟨R, hR⟩, hnorm, _, hm'⟩ := hm hρ 1 (by exact continuous_const) Γ rfl (fun _ _ => rfl)
  let R₀ : Y.RealizedAction 1 Γ := ⟨ρ, hρ, R, hR, hm'⟩
  exact HasPolynomialProfileModes.of_decay Y R₀ (Y.hasHilbertSchmidtTests hρ ht) hX hU
    (fun i => (hr i).decay R₀ hs hb (h₂ i))

end Induction

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
  (h : IsMaximalFaceCompact hi hν 𝓓)
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν 𝓓.hG hi)
set_option quotPrecheck false in
local notation "hBot" => isIwasawaCompact_familyBot 𝓓.hG hi hν h.1

/-- The two ray estimates on normalized constant terms imply the polynomial
face bound when the discrete trace estimate is known on its Levi. -/
theorem IsMaximalFaceCompact.polynomial_modes (S : Faces) (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (hc : CuspidalHeightSectionStatement)
    (ht : CanonicalDiscreteTraceClass
      ((𝓕).isCompatible (maximalFaceIndex 𝓓.hG hi S)).levi.isConnectedReductive)
    (hX : AdaptedFrame 𝓓.hsmooth K∞ X J) (hU : IsCompact (U : Set Hf)) (hle : finiteLevel U ≤ 𝓓.K)
    {w : ℝ} (hw : 0 < w)
    (he : MaximalHeightEquation (D := 𝓓) X (𝓕) (maximalFaceIndex 𝓓.hG hi S) (h.iwasawa S) w)
    {e : I → Lp ℂ 2 (canonicalMeasure F G)} {f : I → FinitePlotSmoothRationalFunctions F G}
    (hf : ∀ j, RepresentsEigenrow 𝓓 X U (e j) (s j) (f j))
    (hz : ∀ j, VanishingLowerConstantTerms 𝓓.hG hi (ν := ν) (evaluate F G (f j).val))
    (b : ℝ) {d : ℝ}
    (h₂ : ∀ j, ∀ᵐ y ∂((𝓕).leviCompactMeasure (maximalFaceIndex 𝓓.hG hi S) hBot),
      HasRadialL2Bound d (fun t =>
        Real.sqrt (maximalFaceDensity 𝓓.hG hi hν S (b + w * t)) •
          (𝓕).constantTerm (maximalFaceIndex 𝓓.hG hi S) (evaluate F G (f j).val)
            (maximalBoundaryPoint 𝓓.hG hi hν S (K := 𝓓.K) (b + w * t) y))) :
    HasPolynomialFaceModes 𝓓.hG hi hν h.1 S b (fun j => (f j).val) s := by
  let Y := InducingParabolic.ofStandard 𝓓 (𝓕) (maximalFaceIndex 𝓓.hG hi S) (h.iwasawa S)
  obtain ⟨P, r, u, hr, hu, hq, hexp, ho, C, k, hC, hspan⟩ :=
    HasPolynomialProfileModes.of_inducing Y hs hb ht hX hU
      (fun j => h.radial_expansion hc S he hle (hf j) (hz j) b) h₂
  exact HasPolynomialFaceModes.of_boundary hw (p := P) (r := r) (u := u)
    (fun j => ⟨hr j, hu j, hq j, fun t _ => hexp j t⟩) ho hC hspan

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
