import Langlands.TraceFormula.TwistedDiscrete.AdelicFlowDerivative
import Langlands.TraceFormula.TwistedDiscrete.RadialFlowIdentity
import Langlands.Global.AdelicSmoothIwasawaHeight
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.AdelicLocalFinitenessChamberWeights
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof

/-! # Divergence of the gradient of a parabolic height -/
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
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
variable (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
local notation "H" => RealCharacterDual F (fam.P Q)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "π" => AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)
open scoped Manifold ContDiff
local notation "P" => fam.P Q
local notation "B" => FiniteAdelicGroupPoints F G
local notation "Γ" => parabolicQuotientSubgroup F (fam.p Q) (fam.iU Q) (fam.l Q)
local notation "η" => dualEval F P (Lie.adjointDeterminantCharacter P)
local notation "ht" => hK.height

/-- The frame gradient of the height paired with `ℓ` acts on smooth
functions on the parabolic quotient by the left split direction `v`. -/
def HasSplitHeightGradient (ℓ : H →ₗ[ℝ] ℝ) (v : H) (c : Fin n → ℝ → M) : Prop :=
  ∃ a : ℝ → AdelicGroupPoints F P, (∀ t, a t ∈ fam.positiveSplitComponent Q) ∧
    (∀ t, characterLog F P (a t) = t • v) ∧
    ∀ (g : A) (φ : A → ℂ), IsAdelicSmoothFunction F G φ → IsLeftInvariantUnder F G Γ φ →
      ∑ i, (realFlowDeriv (c i) (fun y => ℓ (ht y)) g : ℂ) *
        deriv (fun s => φ (adelicFlowPath g (c i) s)) 0 =
          deriv (fun s => φ (π (a s) * g)) 0

variable {fam Q hK} {X : Fin n → smoothModel F 𝓓.d}
  {c : Fin n → ℝ → InfiniteAdelicGroupPoints F G} {v : RealCharacterDual F (fam.P Q)}
  {ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ}

private theorem height_smooth_level (hK : IsIwasawaCompact (fam.p Q) 𝓓.K) :
    ∃ L : OpenSubgroup B, ∀ m : H →ₗ[ℝ] ℝ, IsRealSmoothAtLevel 𝓓.hsmooth L (fun g => m (ht g)) := by
  let := fam.isClosedImmersion_p Q
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G 𝓓.hsmooth
  let L : OpenSubgroup B := ⟨𝓓.K.map (finite F G).toMonoidHom, 𝓓.hmax.isOpen_finite F G 𝓓.K⟩
  refine ⟨L, fun m => ⟨?_, ?_⟩⟩
  · let : Module.Free ℤ (rationalCharacters P) :=
      ((fam.standardPresentation Q).rationalCharacters_free_finite 𝓓.hG).1
    let : Module.Finite ℤ (rationalCharacters P) :=
      ((fam.standardPresentation Q).rationalCharacters_free_finite 𝓓.hG).2
    obtain ⟨z, rfl⟩ := realParameterPairing_surjective F P m
    intro b
    have h := hK.hasSmoothHeightPairings_of_maximalCompact 𝓓.hsmooth 𝓓.hmax
      (realToComplexParameter P z) b
    simp only [complexParameterPairing_realToComplex] at h
    exact Complex.reCLM.contMDiff.comp h
  intro l hl g
  apply congrArg m
  apply hK.height_mul_right
  rw [IsMaximalCompactSubgroup.eq_comap_prod F G 𝓓.K 𝓓.hmax]
  change infinite F G (ofFinite F G l) ∈ 𝓓.K.map (infinite F G).toMonoidHom ∧
    finite F G (ofFinite F G l) ∈ 𝓓.K.map (finite F G).toMonoidHom
  rw [infinite_ofFinite, finite_ofFinite]
  exact ⟨one_mem _, hl⟩

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
private theorem invariant_flowDeriv (c : ℝ → M) {f : A → ℝ} {z : A} {r : ℝ}
    (h : ∀ g, f (z * g) = r + f g) (g : A) : realFlowDeriv c f (z * g) = realFlowDeriv c f g := by
  simp only [realFlowDeriv, adelicFlowPath, mul_assoc, h, deriv_const_add]

private theorem height_gradient_real (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (hc : ∀ i, DirectionalFlow 𝓓.hsmooth (X i) (c i))
    {L : OpenSubgroup B} {w : A → ℝ} (hw : IsRealSmoothAtLevel 𝓓.hsmooth L w)
    (hi : ∀ z ∈ Γ, ∀ y, w (z * y) = w y) (g : A) {r : ℝ}
    (hr : ∀ a : ℝ → AdelicGroupPoints F P, (∀ t, a t ∈ fam.positiveSplitComponent Q) →
      (∀ t, characterLog F P (a t) = t • v) → HasDerivAt (fun t => w (π (a t) * g)) r 0) :
    ∑ i, realFlowDeriv (c i) (fun y => ℓ (ht y)) g * realFlowDeriv (c i) w g = r := by
  obtain ⟨a, ha, hal, hg⟩ := h
  have he := hg g _ hw.ofReal (fun z hz y => congrArg Complex.ofReal (hi z hz y))
  have hd (i : Fin n) := ((hw.contDiff_path (hc i) g).differentiable (by simp) 0).hasDerivAt.ofReal_comp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, realFlowDeriv]
  simpa only [fun i => (hd i).deriv, (hr a ha hal).ofReal_comp.deriv, realFlowDeriv] using he

/-- The gradient identity on the height itself computes its squared speed. -/
theorem HasSplitHeightGradient.squared_speed (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (hc : ∀ i, DirectionalFlow 𝓓.hsmooth (X i) (c i)) (g : A) :
    ∑ i, realFlowDeriv (c i) (fun y => ℓ (ht y)) g ^ 2 = ℓ v := by
  let := fam.isClosedImmersion_p Q
  obtain ⟨L, hL⟩ := height_smooth_level (𝓓 := 𝓓) (fam := fam) (Q := Q) hK
  simp only [pow_two]
  refine height_gradient_real h hc (hL ℓ) (fun z hz y => congrArg ℓ
    (hK.height_leftInvariant_parabolic (fam.iU Q) (fam.l Q) (fam.isUnipotentRadical Q).1.isUnipotent
      z hz y)) g ?_
  intro a _ hal
  simp only [hK.height_map_mul, hal, map_add, map_smul, smul_eq_mul]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (ℓ v)).add_const (ℓ (ht g)))

private theorem modulus_exp (p : AdelicGroupPoints F P) :
    Real.exp (η (characterLog F P p)) = (Measure.modularCharacter p : ℝ) := by
  rw [adelicModularCharacterAdjointDeterminant F P (fam.isCompatible Q).parabolic.smooth
    (fam.isCompatible Q).levi.connectedSpace p]
  change Real.exp (Real.log _) = _
  apply Real.exp_log
  exact_mod_cast pos_iff_ne_zero.mpr
    (characterNorm F P (Lie.adjointDeterminantCharacter P).toMul p).ne_zero

/-- The sum of second derivatives of the scalar height is minus the
logarithmic derivative of the full modular character in the split direction. -/
theorem HasSplitHeightGradient.divergence (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (hc : ∀ i, DirectionalFlow 𝓓.hsmooth (X i) (c i)) (x : A) :
    ∑ i, realFlowDeriv (c i) (realFlowDeriv (c i) (fun y => ℓ (ht y))) x = -η v := by
  let := fam.isClosedImmersion_p Q
  obtain ⟨L, hL⟩ := height_smooth_level (𝓓 := 𝓓) (fam := fam) (Q := Q) hK
  let b (i : Fin n) := realFlowDeriv (c i) (fun y => ℓ (ht y))
  let d (i : Fin n) := realFlowDeriv (c i) (b i)
  let δ (g : A) := Real.exp (η (ht g))
  let W (g : A) := δ g * ((∑ i, d i g) + η v)
  have hb (i : Fin n) : IsRealSmoothAtLevel 𝓓.hsmooth L (b i) := (hL ℓ).flowDeriv (hc i)
  have hw : IsRealSmoothAtLevel 𝓓.hsmooth L W := ((hL η).exp).mul
    ((IsRealSmoothAtLevel.sum fun i => (hb i).flowDeriv (hc i)).add_const _)
  have hinv (i : Fin n) (p : AdelicGroupPoints F P) (g : A) : b i (π p * g) = b i g := by
    refine invariant_flowDeriv (c i) (r := ℓ (characterLog F P p)) ?_ g
    intro y
    simp only [hK.height_map_mul, map_add]
  have hd (i : Fin n) (p : AdelicGroupPoints F P) (g : A) : d i (π p * g) = d i g :=
    invariant_flowDeriv (c i) (r := 0) (fun y => (hinv i p y).trans (zero_add _).symm) g
  have hm (p : AdelicGroupPoints F P) (g : A) : W (π p * g) = Real.exp (η (characterLog F P p)) * W g := by
    simp only [W, δ, hK.height_map_mul, hd, map_add, Real.exp_add, mul_assoc]
  have hΓ (z : A) (hz : z ∈ Γ) (g : A) : W (z * g) = W g := by
    have hh := hK.height_leftInvariant_parabolic (fam.iU Q) (fam.l Q)
      (fam.isUnipotentRadical Q).1.isUnipotent z hz
    have hi (i : Fin n) (y : A) : b i (z * y) = b i y :=
      invariant_flowDeriv (c i) (r := 0) (fun u => by simp only [hh, zero_add]) y
    have hd' (i : Fin n) (y : A) : d i (z * y) = d i y :=
      invariant_flowDeriv (c i) (r := 0) (fun u => (hi i u).trans (zero_add _).symm) y
    simp only [W, δ, hd', hh]
  let : CompactSpace 𝓓.K := isCompact_iff_compactSpace.mp hK.isCompact
  let : BorelSpace 𝓓.K := inferInstanceAs (BorelSpace (𝓓.K : Set A))
  let : (Measure.haar : Measure A).IsMulRightInvariant := adelicHaarUnimodularity.2 F G 𝓓.hG
  refine divergence_eq_neg_of_modular («ι» := (π).toMonoidHom) (K := 𝓓.K)
    (isClosedEmbedding_map F P G (fam.p Q)) hK.isCompact hK.exists_eq Measure.haar Measure.haar
    (c := fun i s => ofInfinite F G (c i s)) (b := b) (d := d) (w := fun i => realFlowDeriv (c i) W)
    (W := W) (δ := δ) (a := η v) ?_ ?_ (fun i => (hb i).hasRightFlowDerivative (hc i))
    (fun i => hw.hasRightFlowDerivative (hc i)) hinv ?_ (fun g => Real.exp_pos _) (fun _ => rfl) ?_ x
  · let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F G 𝓓.hsmooth
    exact fun i => (ofInfinite F G).continuous.comp (hc i).1.continuous
  · intro i
    rw [(hc i).2.1, map_one]
  · intro p g
    exact (hm p g).trans (by rw [modulus_exp (fam := fam) (Q := Q)])
  intro g
  refine height_gradient_real h hc hw hΓ g ?_
  intro a _ hal
  simp only [hm, hal, map_smul, smul_eq_mul]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (η v)).exp.mul_const (W g))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
