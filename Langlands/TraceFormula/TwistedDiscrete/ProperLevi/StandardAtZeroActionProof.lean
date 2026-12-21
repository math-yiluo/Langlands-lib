import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroAction
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.Global.AdelicNormalizedConvolutionImaginarySpanProof
import Langlands.Global.AdelicNormalizedConvolutionHolomorphy
import Langlands.Global.RightTranslationTestFunctionSeparationProof
import Langlands.Global.LeftCosetHaarMeasure
import Langlands.Analysis.L2BochnerRepresentative

/-! # Equivariance at zero by averaging the right actions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y : InducingParabolic D M}

local notation "Ad" => AdelicGroupPoints F G
local notation "dh" => (Measure.haar : Measure Ad)
private abbrev IsTest (D : InductionData F G) (φ : Ad → ℂ) :=
  IsLeftFiniteTestFunction F G (D.K.comap (ofInfinite F G).toMonoidHom) φ

private theorem sigmaFinite_measure (X : InducingParabolic D M) : SigmaFinite X.measure := by
  let := LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure
    (rationalSubgroup F M) (isDiscrete_rationalSubgroup F M) X.μM
  unfold measure inducedL2Measure
  infer_instance

private theorem Represents.sum {m : ℕ} {v : Fin m → Ad → ℂ} {x : Fin m → X.Space}
    (hv : ∀ i, X.Represents (x i) (v i)) (c : Fin m → ℂ) :
    X.Represents (∑ i, c i • x i) (fun g => ∑ i, c i * v i g) := by
  unfold Represents
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  have terms : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ⇑(c i • (x i : Lp ℂ 2 X.measure) : Lp ℂ 2 X.measure) =ᵐ[X.measure]
        c i • inducedRestriction D.K X.p X.l (v i) :=
    fun i _ => (Lp.coeFn_smul _ _).trans ((hv i).const_smul (c i))
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum terms).trans ?_)
  exact Filter.Eventually.of_forall fun g => by simp [inducedRestriction, Finset.sum_apply]

private theorem Represents.eq_sum {m : ℕ} {v : Fin m → Ad → ℂ} {x : X.Space}
    (hv : ∀ i, X.IsForm (v i)) (c : Fin m → ℂ)
    (hx : X.Represents x (fun g => ∑ i, c i * v i g)) :
    ∃ z : Fin m → X.Space, (∀ i, X.Represents (z i) (v i)) ∧ x = ∑ i, c i • z i := by
  have hm (i : Fin m) : MemLp (inducedRestriction D.K X.p X.l (v i)) 2 X.measure :=
    inducedRestrictionMemLp F G X.P M X.U X.A X.p X.iU X.l X.a X.r X.hA X.hT X.π
      D.hG X.hUR X.hMul X.hπ D.K X.hK D.rho D.hsmooth D.hcalc D.hmax D.hrho
      X.μM X.hμM X.e X.β X.hβ.1 X.hβ.2.1 X.hβ.2.2.1 _ (hv i)
  let z (i : Fin m) : X.Space :=
    ⟨(hm i).toLp _, toLp_mem_inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth
      D.hcalc X.p X.iU X.l X.μM X.e X.β (hv i) (hm i)⟩
  have hz (i : Fin m) : X.Represents (z i) (v i) := (hm i).coeFn_toLp
  exact ⟨z, hz, Subtype.ext (Lp.ext (hx.trans (Represents.sum hz c).symm))⟩

variable {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}
  {σ : Representation ℂ (AdelicGroupPoints F G) Y.Space}
  {φ : AdelicGroupPoints F G → ℂ}

private theorem integrable_orbit (hρ : X.IsRightAction ρ) (hφ : IsTest D φ) (x : X.Space) :
    Integrable (fun y : Ad => φ y • (ρ y x : X.Space)) dh :=
  (hφ.1.smul (hρ.continuous x)).integrable_of_hasCompactSupport («μ» := dh)
    (hφ.2.1.smul_right (f' := fun y => ρ y x))

private theorem translate_zero (X : InducingParabolic D M) (y : Ad) (v : Ad → ℂ) (g : Ad) :
    X.hK.inducedRightTranslate 0 y v g = v (g * y) := by
  simp [IsIwasawaCompact.inducedRightTranslate, IsIwasawaCompact.parameterTwist,
    IsIwasawaCompact.heightPower]

set_option maxHeartbeats 800000 in
/-- Taking the Hilbert integral of a continuous orbit gives the function
obtained by integrating the translates of its representative. -/
private theorem represents_average (hρ : X.IsRightAction ρ) (hφ : IsTest D φ)
    {x : X.Space} {v : Ad → ℂ} (hv : Continuous v)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F X.p X.iU X.l) v)
    (hx : ∀ y, X.Represents (ρ y x) (fun g => v (g * y))) :
    X.Represents (∫ y : Ad, φ y • (ρ y x : X.Space) ∂dh)
      (fun g => ∫ y, φ y * X.hK.inducedRightTranslate 0 y v g ∂dh) := by
  let := sigmaFinite_measure X
  let J : X.Space →L[ℂ] Lp ℂ 2 X.measure := Submodule.subtypeL _
  let f (z : Ad × D.K) (m : AdelicGroupPoints F M) :=
    φ z.1 * v (map F X.P G X.p (map F M X.P X.l m) * (z.2.val * z.1))
  have cf : Continuous (fun z : (Ad × D.K) × AdelicGroupPoints F M => f z.1 z.2) :=
    (hφ.1.comp (continuous_fst.comp continuous_fst)).mul
      (hv.comp (((map F X.P G X.p).continuous.comp
        ((map F M X.P X.l).continuous.comp continuous_snd)).mul
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
          (continuous_fst.comp continuous_fst))))
  have cm := LeftCosetSpace.continuous_out_of_invariant (rationalSubgroup F M) f cf
    (fun z _ hd m => congrArg (φ z.1 * ·)
      (InducedInnerProductIntegrable.form_rational_mul hinv hd m (z.2.val * z.1)))
  let r (z : Ad × (D.K × RationalQuotient F M)) :=
    φ z.1 * inducedRestriction D.K X.p X.l (fun g => v (g * z.1)) z.2
  have cr : Continuous r := by
    simpa only [Function.comp_def, r, f, inducedRestriction, mul_assoc] using
      cm.comp (show Continuous (fun z : Ad × (D.K × RationalQuotient F M) =>
        ((z.1, z.2.1), z.2.2)) by fun_prop)
  have hi := integrable_orbit hρ hφ x
  change ⇑(J (∫ y : Ad, φ y • (ρ y x : X.Space) ∂dh)) =ᵐ[X.measure] _
  rw [← J.integral_comp_comm hi]
  simp_rw [translate_zero]
  refine Langlands.Analysis.coeFn_integral_l2_ae_eq (f := r)
    (J.integrable_comp hi) cr.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y =>
    (Lp.coeFn_smul _ _).trans ((hx y).const_smul (φ y))

set_option maxHeartbeats 800000 in
private theorem represents_average_sum (hρ : X.IsRightAction ρ) (hφ : IsTest D φ)
    {m : ℕ} {v : Fin m → Ad → ℂ} {x : X.Space}
    (hv : ∀ i, X.IsForm (v i)) (c : Fin m → ℂ)
    (hx : X.Represents x (fun g => ∑ i, c i * v i g)) :
    X.Represents (∫ y : Ad, φ y • (ρ y x : X.Space) ∂dh)
      (fun g => ∑ i, c i * ∫ y, φ y * X.hK.inducedRightTranslate 0 y (v i) g ∂dh) := by
  have hc := fun i => (hv i).1.2.1.1
  simp_rw [← X.hK.integral_translate_sum_mul hφ.1 hφ.2.1 0 v hc c]
  refine represents_average hρ hφ (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hc i)) ?_ ?_
  · intro y hy g
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ((hv i).1.1 y hy g)
  · obtain ⟨z, hz, rfl⟩ := Represents.eq_sum hv c hx
    intro y
    rw [map_sum]
    simp only [map_smul]
    exact Represents.sum (fun i => hρ.translate (hv i) (hz i) y) c

private theorem finite_convolution (X : InducingParabolic D M) {v : Ad → ℂ}
    (hv : X.IsForm v) (hφ : IsTest D φ) :
    ∃ (k : ℕ) (u : Fin k → Ad → ℂ) (b : Fin k → ComplexCharacterParameter F X.P → ℂ),
      (∀ i, X.IsForm (u i)) ∧ IsFiniteNormalizedConvolutionExpansion X.hK φ v u b :=
  normalizedConvolutionFiniteSpan_of_imaginarySpan normalizedConvolutionImaginarySpan
    F G X.P M X.U X.A X.p X.iU X.l X.a X.r X.hA X.hT X.π D.hG X.hUR X.hMul X.hπ
    D.K X.hK D.rho D.hsmooth D.hcalc D.hmax D.hrho X.μM X.hμM v hv φ hφ

set_option maxHeartbeats 1600000 in
private theorem intertwine_average (h : X.Compatible Y) (hρ : X.IsRightAction ρ)
    (hσ : Y.IsRightAction σ) {T : X.Space →L[ℂ] Y.Space} (hT : X.IsStandardAtZero Y T)
    {x : X.Space} {v : Ad → ℂ} (hv : X.IsForm v) (hx : X.Represents x v)
    (hφ : IsTest D φ) :
    T (∫ y : Ad, φ y • (ρ y x : X.Space) ∂dh) =
      ∫ y : Ad, φ y • (σ y (T x) : Y.Space) ∂dh := by
  obtain ⟨m, ψ, c, Ω, e⟩ := h.expansion v hv
  obtain ⟨k, u, b, hu, hcu⟩ := finite_convolution X hv hφ
  choose n ξ d Ω' e' using fun j => h.expansion (u j) (hu j)
  choose l υ a _ha hcv using fun i => finite_convolution Y (e.1 i) hφ
  have src := represents_average hρ hφ hv.1.2.1.1 hv.1.1 (hρ.translate hv hx)
  have tgt := represents_average_sum hσ hφ e.1 (fun i => c i 0) (hT hv hx e)
  simp_rw [hcu.2 0] at src
  simp_rw [fun i => (hcv i).2 0] at tgt
  obtain ⟨z, hz, hz'⟩ := Represents.eq_sum hu (fun j => b j 0) src
  rw [hz', map_sum]
  simp only [map_smul]
  have hsrc := Represents.sum (fun j => hT (hu j) (hz j) (e' j)) (fun j => b j 0)
  have hvals (g : Ad) : (∑ j, b j 0 * ∑ t, d j t 0 * ξ j t g) =
      ∑ i, c i 0 * ∑ t, a i t 0 * υ i t g := by
    simpa only [map_zero] using
      continuedIntertwining_integral_translate X.hK Y.hK D.rho D.hsmooth D.hcalc
        X.iU X.l X.r X.hA X.hT Y.iU Y.l Y.π 1 (𝟙 M) D.hG X.hUR
        Y.r.isCompatible.parabolic Y.hUR Y.r.isCompatible.levi Y.hMul Y.hπ h.weyl
        D.hmax D.hrho hφ.1 hφ.2.1 hv.1 e (fun j => (hu j).1) hcu e' hcv 0 g
  rw [funext hvals] at hsrc
  exact Subtype.ext (Lp.ext (hsrc.trans tgt.symm))

private theorem zero_of_averages {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (hK : IsCompact (D.K : Set Ad))
    (f : Ad → E) (hf : Continuous f)
    (ha : ∀ φ : Ad → ℂ, IsTest D φ → (∫ y, φ y • f y ∂dh) = 0) (g : Ad) :
    f g = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine eq_zero_of_forall_leftFiniteTestFunction hK
    (Φ := fun y => ⟪f y, f g⟫_ℂ) (hf.inner continuous_const) ?_ g
  intro φ hφ
  have hi : Integrable (fun y => φ y • f y) dh :=
    (hφ.1.smul hf).integrable_of_hasCompactSupport («μ» := dh)
      (hφ.2.1.smul_right (f' := f))
  calc
    _ = ∫ y, conj ⟪f g, φ y • f y⟫_ℂ ∂dh := by
      simp only [inner_conj_symm, inner_smul_left]
    _ = 0 := by
      rw [integral_conj, integral_inner hi, ha φ hφ, inner_zero_right, map_zero]

set_option maxHeartbeats 800000 in
private theorem intertwine_on_form (h : X.Compatible Y) (hρ : X.IsRightAction ρ)
    (hσ : Y.IsRightAction σ) {T : X.Space →L[ℂ] Y.Space} (hT : X.IsStandardAtZero Y T)
    {x : X.Space} {v : Ad → ℂ} (hv : X.IsForm v) (hx : X.Represents x v)
    (g : Ad) : T (ρ g x) = σ g (T x) := by
  apply sub_eq_zero.mp
  refine zero_of_averages (D := D) X.hK.isCompact (fun y => T (ρ y x) - σ y (T x))
    ((T.continuous.comp (hρ.continuous x)).sub (hσ.continuous (T x))) ?_ g
  intro φ hφ
  have hi := integrable_orbit hρ hφ x
  simp only [smul_sub, ← T.map_smul]
  exact (integral_sub (T.integrable_comp hi) (integrable_orbit hσ hφ (T x))).trans
    (sub_eq_zero.mpr ((T.integral_comp_comm hi).trans (intertwine_average h hρ hσ hT hv hx hφ)))

set_option maxHeartbeats 800000 in
theorem IsStandardAtZero.intertwine (h : X.Compatible Y) (hρ : X.IsRightAction ρ)
    (hσ : Y.IsRightAction σ) {T : X.Space →L[ℂ] Y.Space} (hT : X.IsStandardAtZero Y T)
    (g : Ad) (x : X.Space) : T (ρ g x) = σ g (T x) := by
  let A : X.Space →ₗᵢ[ℂ] X.Space := ⟨ρ g, hρ.norm g⟩
  let B : Y.Space →ₗᵢ[ℂ] Y.Space := ⟨σ g, hσ.norm g⟩
  have he : T.comp A.toContinuousLinearMap = B.toContinuousLinearMap.comp T :=
    ext_on_forms fun _ hv _ hx => intertwine_on_form h hρ hσ hT hv hx g
  exact congrArg (fun L : X.Space →L[ℂ] Y.Space => L x) he

end InducingParabolic

theorem standardAtZeroAction : StandardAtZeroActionStatement := by
  intro F _ _ G M _ _ _ _ _ D X Y h ρ σ hρ hσ T hT
  have hi : IsIntertwiner ρ σ T := hT.intertwine h hρ hσ
  refine ⟨hi, ?_⟩
  intro ξ g x
  rw [characterTwist_apply, characterTwist_apply, map_smul, hi]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
