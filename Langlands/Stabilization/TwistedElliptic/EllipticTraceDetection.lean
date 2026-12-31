import Langlands.Stabilization.TwistedElliptic.OrbitalConvergenceProof
import Langlands.Global.AdelicTestKernelNonvanishing
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Analysis.Local.QuotientMass

/-! # Detecting a prescribed rational elliptic class by the trace -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic.EllipticStabilization

open GroupScheme Global Centralizer QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency false

private theorem re_integral_nonneg {X : Type*} [MeasurableSpace X] {m : Measure X}
    {g : X → ℂ} (hi : Integrable g m) (hn : ∀ x, 0 ≤ (g x).re) :
    0 ≤ (∫ x, g x ∂m).re := by
  have h : (∫ x, (g x).re ∂m) = (∫ x, g x ∂m).re := integral_re hi
  rw [← h]
  exact integral_nonneg hn

private theorem re_integral_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} [m.IsOpenPosMeasure] {g : X → ℂ}
    (hi : Integrable g m) (hn : ∀ x, 0 ≤ (g x).re)
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) (hp : ∀ x ∈ U, 0 < (g x).re) :
    0 < (∫ x, g x ∂m).re := by
  have h : (∫ x, (g x).re ∂m) = (∫ x, g x ∂m).re := integral_re hi
  rw [← h]
  have hi' : Integrable (fun x => (g x).re) m := hi.re
  apply (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hn) hi').mpr
  exact lt_of_lt_of_le (ho.measure_pos m hu) (measure_mono fun x hx => (hp x hx).ne')

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

/-- Nonnegativity and detection at the rational point for the trivial character. -/
theorem orbital_detects
    (hθ : IsQuasiSemisimple θ 1) (hreg : SplitRegular θ)
    (M : EllipticMeasures hG θ) {f : Test G} (hf : IsTest hG f) (hn : ∀ x, 0 ≤ (f x).re)
    (p : EllipticPoint hG θ) :
    0 ≤ (M.orbital p 1 (fixedAverage M.dz f)).re ∧
    (0 < (f (adelicPoint p.val)).re → 0 < (M.orbital p 1 (fixedAverage M.dz f)).re) := by
  classical
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hG.smooth
  let : MeasurableSpace (RationalOrbit p) := borel _
  let : BorelSpace (RationalOrbit p) := ⟨rfl⟩
  let := M.split.1
  obtain ⟨hm, hc⟩ := (M.quotient p).2.2
  let : (M.dq p).IsOpenPosMeasure := hc.isOpenPosMeasure
  obtain ⟨hz, hq⟩ := orbitalConvergence hG θ hθ hreg M 1 f (fun _ _ => rfl) hf
  have ht : TrivialOnStable 1 p := fun _ _ => rfl
  obtain ⟨he, hi⟩ := hq p ht
  have hfn : Continuous f := hf.1.1
  have havg (y : AdelicGroupPoints F G) (hy : 0 < (f y).re) :
      0 < (fixedAverage M.dz f y).re := by
    let V := {z : positiveTwistedCentre θ | 0 < (f (z.val * y)).re}
    have hv : IsOpen V := isOpen_lt continuous_const
      (Complex.continuous_re.comp (hfn.comp (continuous_subtype_val.mul continuous_const)))
    apply re_integral_pos (hz y) (fun _ => hn _) hv _ (fun _ h => h)
    exact ⟨1, by simpa [V] using hy⟩
  have he' (x : AdelicGroupPoints F G) :
      orbitIntegrand p 1 (fixedAverage M.dz f) (toOrbit (stableι hG θ p.val) x) =
        fixedAverage M.dz f (adelicEndpoint θ p.val x) := by
    rw [he]
    simp
  have hn' (q : RationalOrbit p) :
      0 ≤ (orbitIntegrand p 1 (fixedAverage M.dz f) q).re := by
    induction q using Quotient.inductionOn with
    | h x =>
      change 0 ≤ (orbitIntegrand p 1 (fixedAverage M.dz f) (toOrbit (stableι hG θ p.val) x)).re
      rw [he' x]
      exact re_integral_nonneg (hz _) (fun _ => hn _)
  rw [EllipticMeasures.orbital, ite_eq_left ht]
  refine ⟨re_integral_nonneg hi hn', fun hp => ?_⟩
  let U := {x : AdelicGroupPoints F G | 0 < (f (adelicEndpoint θ p.val x)).re}
  have hc' : Continuous (adelicEndpoint θ p.val) :=
    (continuous_inv.mul continuous_const).mul (AdelicGroupPoints.map F G G θ.hom).continuous
  have hu : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (hfn.comp hc'))
  have hne : U.Nonempty := ⟨1, by simpa [U, adelicEndpoint] using hp⟩
  have hopen : IsOpenMap (toOrbit (stableι hG θ p.val)) :=
    (leftQuotient_isOpenQuotientMap _).isOpenMap
  apply re_integral_pos hi hn' (hopen U hu) (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  rw [he' x]
  exact havg _ hx

/-- One may choose the actual point as a representative of its class. -/
theorem gamma_mem (p : EllipticPoint hG θ) : ∃ Γ, IsGamma hG θ Γ ∧ p ∈ Γ := by
  classical
  let s := RationalExpansion.conjugacySetoid hG θ
  let r (c : Quotient s) := if c = Quotient.mk s p then p else c.out
  have hr (c : Quotient s) : Quotient.mk s (r c) = c := by
    unfold r
    split
    · exact ‹c = _›.symm
    · exact Quotient.out_eq _
  refine ⟨Set.range r, fun q => ?_, Quotient.mk s p, by simp [r]⟩
  refine ⟨⟨r (Quotient.mk s q), _, rfl⟩, Quotient.exact (hr (Quotient.mk s q)).symm, ?_⟩
  rintro ⟨_, c, rfl⟩ h
  have e : Quotient.mk s q = Quotient.mk s (r c) := Quotient.sound h
  rw [hr] at e
  exact Subtype.ext (congrArg r e.symm)

/-- A nonnegative test with support in a prescribed neighbourhood. -/
theorem test_near (hG : IsConnectedReductive G) (y : AdelicGroupPoints F G)
    {U : Set (AdelicGroupPoints F G)} (hU : U ∈ 𝓝 y) :
    ∃ f : Test G, IsTest hG f ∧ (∀ x, 0 ≤ (f x).re) ∧ 0 < (f y).re ∧
      ∀ x, x ∉ U → f x = 0 := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hG.smooth
  obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
  have hv : (y * ·) ⁻¹' U ∈ 𝓝 (1 : AdelicGroupPoints F G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨g, hg, hs, hn, hp⟩ := AdelicGroupPoints.exists_nonnegativeTestKernel hd _ hv
  refine ⟨fun x => (g (y⁻¹ * x * 1) : ℂ),
    AdelicGroupPoints.isAdelicTestFunction_comp_mul_mul hd hg y⁻¹ 1, fun x => hn _,
    by simpa using hp, fun x hx => ?_⟩
  have hz : g (y⁻¹ * x * 1) = 0 := by
    by_contra h
    exact hx (by simpa using hs (subset_tsupport g h))
  simp only [hz, Complex.ofReal_zero]

/-- Summability and positivity on a single representative force a nonzero trace.
No rational expansion identity or finiteness hypothesis is required. -/
theorem trace_pos (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (M : EllipticMeasures hG θ) {f : Test G} (hf : IsTest hG f) (hn : ∀ x, 0 ≤ (f x).re)
    {Γ : Set (EllipticPoint hG θ)} (hs : Summable fun p : Γ => M.term 1 f p.val)
    (p : Γ) (hp : 0 < (f (adelicPoint p.val.val)).re) :
    0 < (M.ellipticTrace Γ 1 f).re := by
  have ht (q : Γ) : 0 ≤ (M.term 1 f q.val).re ∧
      (0 < (f (adelicPoint q.val.val)).re → 0 < (M.term 1 f q.val).re) := by
    have hτ : 0 < M.tau q.val := (M.centralizer q.val).choose_spec.2.2.1
    have hι : (0 : ℝ) < iota hG θ q.val.val :=
      Nat.cast_pos.mpr (stableCentralizer hG θ q.val.val).2.2.2.2.2.2.2
    have h := orbital_detects hθ hr M hf hn q.val
    rw [EllipticMeasures.term, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact ⟨mul_nonneg (div_pos hτ hι).le h.1, fun he => mul_pos (div_pos hτ hι) (h.2 he)⟩
  have hs' : Summable fun q : Γ => (M.term 1 f q.val).re := Complex.reCLM.summable hs
  rw [EllipticMeasures.ellipticTrace, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_tsum hs]
  exact mul_pos (jacobian_pos θ hr) (hs'.tsum_pos (fun q => (ht q).1) p ((ht p).2 hp))

end Langlands.Stabilization.TwistedElliptic.EllipticStabilization
