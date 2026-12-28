import Langlands.TraceFormula.TwistedDiscrete.SplitHeightGradient
import Langlands.Global.AdelicCharacteristicRegionCovering
import Langlands.Global.AdelicRelativeTruncationCoordinates
import Langlands.Global.AdelicRelativeIwasawaHeight

/-! # Radial balance of a split gradient in relative rank one -/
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
local notation "η" => dualEval F P (Lie.adjointDeterminantCharacter P)
local notation "ht" => hK.height

/-- All heights of norm-one points are multiples of this vector. -/
def IsNormOneHeightAxis (v : H) : Prop :=
  ∀ x ∈ normOneSubgroup F G, ∃ t : ℝ, ht x = t • v

/-- With at most one relative simple root, any nonzero scalar times the
sum of relative coroots is a height axis. -/
theorem isNormOneHeightAxis_corootHeight (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
    (hr : Subsingleton ↥(fam.relativeSimpleRoots Q)) {r : ℝ} (hr0 : r ≠ 0) :
    IsNormOneHeightAxis (𝓓 := 𝓓) fam Q hK (corootHeight fam Q (fun _ => r)) := by
  intro x hx
  have hm : fam.minimalHeight hI x ∈ fam.coroots.realCorootSpan :=
    height_mem_realCorootSpan_of_normOne fam.connectedReductive fam.maximalSplit fam.coroots
      (fam.isIwasawaCompact_standardBot hI) fam.bijective_restrictToTorus_bot hx
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ j, fam.weightCoordinate Q (fam.minimalHeight hI x) j = b := by
    by_cases h : Nonempty (fam.relativeSimpleRoots Q)
    · obtain ⟨j⟩ := h
      exact ⟨_, fun k => congrArg (fam.weightCoordinate Q (fam.minimalHeight hI x))
        (Subsingleton.elim k j)⟩
    · exact ⟨0, fun k => (h ⟨k⟩).elim⟩
  refine ⟨b / r, ?_⟩
  calc
    _ = fam.splitDual Q (fam.minimalHeight hI x) := (fam.splitDual_minimalHeight Q hI x).symm
    _ = _ := by
      rw [fam.splitDual_eq_sum_relativeCoroot Q hm]
      simp only [corootHeight, LinearMap.coe_mk, AddHom.coe_mk, hb, Finset.smul_sum,
        smul_smul, div_mul_cancel₀ b hr0]

variable {fam Q hK} {X : Fin n → smoothModel F 𝓓.d}
  {c : Fin n → ℝ → InfiniteAdelicGroupPoints F G} {v : RealCharacterDual F (fam.P Q)}
  {ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ}

theorem IsNormOneHeightAxis.increment (ha : IsNormOneHeightAxis (𝓓 := 𝓓) fam Q hK v)
    (hℓ : ℓ v = 1) (g : A) {x : A} (hx : x ∈ normOneSubgroup F G) :
    ht (g * x) = ht g + (ℓ (ht (g * x)) - ℓ (ht g)) • v := by
  let := fam.isClosedImmersion_p Q
  obtain ⟨k, hk, he⟩ := hK.exists_height_mul_eq_add g x
  obtain ⟨r, hr⟩ := ha _ ((normOneSubgroup F G).mul_mem
    (compactSubgroup_le_normOneSubgroup F G 𝓓.K hK.isCompact hk) hx)
  rw [he, hr, map_add, map_smul, hℓ, smul_eq_mul, mul_one, add_sub_cancel_left]

private theorem smooth_height_path (hK : IsIwasawaCompact (fam.p Q) 𝓓.K) (ℓ : H →ₗ[ℝ] ℝ)
    {Y : smoothModel F 𝓓.d} {a : ℝ → M} (ha : DirectionalFlow 𝓓.hsmooth Y a) (g : A) :
    ContDiff ℝ 2 (fun t => ℓ (ht (adelicFlowPath g a t))) := by
  let := fam.isClosedImmersion_p Q
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G 𝓓.hsmooth
  let := smoothLieGroup F G 𝓓.hsmooth
  let : Module.Free ℤ (rationalCharacters P) :=
    ((fam.standardPresentation Q).rationalCharacters_free_finite 𝓓.hG).1
  let : Module.Finite ℤ (rationalCharacters P) :=
    ((fam.standardPresentation Q).rationalCharacters_free_finite 𝓓.hG).2
  obtain ⟨z, rfl⟩ := realParameterPairing_surjective F P ℓ
  have h := hK.hasSmoothHeightPairings_of_maximalCompact 𝓓.hsmooth 𝓓.hmax
    (realToComplexParameter P z) (finite F G g)
  simp only [complexParameterPairing_realToComplex] at h
  have he (s : ℝ) : adelicFlowPath g a s = pair F G (infinite F G g * a s) (finite F G g) := by
    rw [adelicFlowPath, ofInfinite_eq_pair, ← mul_one (finite F G g), ← pair_mul, pair_projections]
  simp only [he]
  rw [← contMDiff_iff_contDiff]
  exact (Complex.reCLM.contMDiff.comp
    (h.comp (contMDiff_const.mul ha.1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, smoothModel F 𝓓.d) ∞
      (fun t => infinite F G g * a t)))).of_le (by simp)

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
private theorem flow_second_deriv {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
    {Y : smoothModel F d} {a : ℝ → M} (ha : DirectionalFlow hs Y a) (g : A) (f : A → ℝ) :
    deriv (deriv (fun s => f (adelicFlowPath g a s))) 0 = realFlowDeriv a (realFlowDeriv a f) g := by
  have he (s : ℝ) : realFlowDeriv a f (adelicFlowPath g a s) =
      deriv (fun t => f (adelicFlowPath g a t)) s := by
    have ht' : (fun t => f (adelicFlowPath (adelicFlowPath g a s) a t)) =
        fun t => f (adelicFlowPath g a (s + t)) := by
      funext t
      simp only [adelicFlowPath, ha.2.2.1, map_mul, mul_assoc]
    rw [realFlowDeriv, ht', deriv_comp_const_add (f := fun t => f (adelicFlowPath g a t)), add_zero]
  exact congrArg (fun u : ℝ → ℝ => deriv u 0) (funext he).symm

private theorem equivariant_split_deriv {φ : A → ℂ}
    (hφ : IsSplitComponentEquivariant (fam.p Q) (fam.l Q) φ) (g : A)
    {a : ℝ → AdelicGroupPoints F P} (ha : ∀ s, a s ∈ fam.positiveSplitComponent Q)
    (hal : ∀ s, characterLog F P (a s) = s • v) :
    deriv (fun s => φ (π (a s) * g)) 0 = ((η v / 2 : ℝ) : ℂ) * φ g := by
  have he : (fun s => φ (π (a s) * g)) = fun s => (Real.exp (s * (η v / 2)) : ℂ) * φ g := by
    funext s
    have hh := fam.positive_mul_of_splitCentre_mul Q (x := halfModulusParameter F P) (f := φ)
      hφ _ (ha s) g
    rw [hh, parameterPower, halfModulusParameter, complexParameterPairing_tmul, hal, Complex.ofReal_exp]
    congr 2
    change (1 / 2 : ℂ) * ((s * η v : ℝ) : ℂ) = _
    push_cast
    ring
  rw [he]
  simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (η v / 2)).exp.ofReal_comp.mul_const (φ g)).deriv)

/-- The full modular drift cancels twice the half-modulus from the
split action on normalized sections. -/
theorem HasSplitHeightGradient.balanced (h : HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c)
    (hc : ∀ i, DirectionalFlow 𝓓.hsmooth (X i) (c i))
    (hn : ∀ i t, ofInfinite F G (c i t) ∈ normOneSubgroup F G)
    (ha : IsNormOneHeightAxis (𝓓 := 𝓓) fam Q hK v) (hℓ : ℓ v = 1) :
    BalancedHeightFlows (𝓓 := 𝓓) fam Q hK v c := by
  intro g
  let f (x : A) := ℓ (ht x)
  let q (i : Fin n) (t : ℝ) := f (adelicFlowPath g (c i) t) - f g
  have hd (i) : deriv (q i) = deriv (fun s => f (adelicFlowPath g (c i) s)) :=
    deriv_sub_const_fun (f g)
  have h1 (i) : deriv (q i) 0 = realFlowDeriv (c i) f g := congrFun (hd i) 0
  have h2 (i) : deriv (deriv (q i)) 0 = realFlowDeriv (c i) (realFlowDeriv (c i) f) g := by
    rw [hd, flow_second_deriv (hc i)]
  refine ⟨q, fun i => (smooth_height_path (fam := fam) (Q := Q) (𝓓 := 𝓓) hK ℓ (hc i) g).sub
    contDiff_const, fun i => ?_, fun i s => ha.increment hℓ g (hn i s), ?_, ?_⟩
  · simp only [q, (hc i).adelicFlowPath_zero, sub_self]
  · simp only [h1, f, h.squared_speed hc, hℓ]
  intro φ hφ he
  apply RadialPathBalance.of_gradient (ρ := η v / 2)
  · simp only [h2, f, h.divergence hc]
    ring
  obtain ⟨a, ham, hal, hg⟩ := h
  simp only [h1, f]
  exact (hg g φ hφ.2.1 hφ.1).trans (equivariant_split_deriv he g ham hal)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
