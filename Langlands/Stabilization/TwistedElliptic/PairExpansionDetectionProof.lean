import Langlands.Stabilization.TwistedElliptic.PairExpansionDetection
import Langlands.Stabilization.TwistedElliptic.PairExpansionCriterionProof
import Langlands.Stabilization.TwistedElliptic.RationalSummability
import Langlands.Stabilization.TwistedElliptic.RegularPrenormProof
import Langlands.Global.AdelicTestKernelNonvanishing
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Analysis.Local.QuotientMass

/-! # Detection by the trivial character and nonnegative tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer QuotientIntegration

universe u

namespace PairExpansion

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

theorem exists_positive_test (hG : IsConnectedReductive G) (y : AdelicGroupPoints F G) :
    ∃ f : Test G, IsTest hG f ∧ (∀ x, 0 ≤ (f x).re) ∧ 0 < (f y).re := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hG.smooth
  obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
  obtain ⟨g, hg, -, hn, hp⟩ :=
    AdelicGroupPoints.exists_nonnegativeTestKernel hd Set.univ Filter.univ_mem
  refine ⟨fun x => (g (y⁻¹ * x * 1) : ℂ),
    AdelicGroupPoints.isAdelicTestFunction_comp_mul_mul hd hg y⁻¹ 1, fun x => hn _, ?_⟩
  simpa using hp

/-- Nonnegativity and detection at the rational point for the trivial character. -/
theorem orbital_detects (hx : RationalExpansionStatement.{u})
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
  obtain ⟨Γ, hΓ⟩ := (ellipticClasses hG θ).2.1
  obtain ⟨hz, hq, -⟩ := (hx hG θ hθ hreg).2.2 M Γ hΓ 1 f (fun _ _ => rfl) hf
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

private theorem kernel_nonempty (p : EllipticPoint hG θ) :
    Nonempty (RationalKernel hG θ p.val) := by
  refine ⟨⟨GaloisH1.neutral _, ?_⟩⟩
  apply Quotient.sound
  refine ⟨1, fun σ => ?_⟩
  change 1 = (1 : Geom G)⁻¹ * GaloisH1.onPoints (stableι hG θ p.val) 1 * σ • (1 : Geom G)
  simp

variable {Γ S : Set (EllipticPoint hG θ)}

/-- A single positive test on any one rational class suffices for strict
positivity of the entire stable rational block. -/
theorem rationalBlock_detects (hx : RationalExpansionStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hreg : SplitRegular θ)
    (M : EllipticMeasures hG θ) (r : GroupedClasses hG θ S → Γ)
    {f : Test G} (hf : IsTest hG f) (hn : ∀ x, 0 ≤ (f x).re)
    (p : S) (hs : Summable fun k => M.kernelTerm r 1 f ⟨p, k⟩) :
    0 ≤ (M.rationalBlock r 1 f p).re ∧
    (∀ k, 0 < (f (adelicPoint (r ⟨p, k⟩).val.val)).re → 0 < (M.rationalBlock r 1 f p).re) := by
  have hk (k : RationalKernel hG θ p.val.val) :
      0 ≤ (M.kernelTerm r 1 f ⟨p, k⟩).re ∧
      (0 < (f (adelicPoint (r ⟨p, k⟩).val.val)).re → 0 < (M.kernelTerm r 1 f ⟨p, k⟩).re) := by
    have ht : 0 < M.tau (r ⟨p, k⟩).val :=
      (M.centralizer (r ⟨p, k⟩).val).choose_spec.2.2.1
    have ho := orbital_detects hx hθ hreg M hf hn (r ⟨p, k⟩).val
    simp only [EllipticMeasures.kernelTerm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact ⟨mul_nonneg ht.le ho.1, fun hp => mul_pos ht (ho.2 hp)⟩
  have hι : (0 : ℝ) < tildeIota hG θ p.val.val :=
    Nat.cast_pos.mpr (stableIndex hG θ p.val.val).2.1
  have hs' : Summable fun k => (M.kernelTerm r 1 f ⟨p, k⟩).re := Complex.reCLM.summable hs
  unfold EllipticMeasures.rationalBlock
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_tsum hs]
  refine ⟨div_nonneg (tsum_nonneg fun k => (hk k).1) hι.le, ?_⟩
  exact fun k hp => div_pos (hs'.tsum_pos (fun i => (hk i).1) k ((hk k).2 hp)) hι

/-- A nonempty subset of the stable representatives can be detected by
the real part of its sum of rational blocks. -/
theorem exists_positive_sum (hx : RationalExpansionStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hreg : SplitRegular θ)
    (M : EllipticMeasures hG θ) (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S)
    (r : GroupedClasses hG θ S → Γ) (hr : IsClassMap hG θ r) (T : Set S) (hT : T.Nonempty) :
    ∃ f : Test G, IsTest hG f ∧ 0 < (∑' p : T, M.rationalBlock r 1 f p.val).re := by
  obtain ⟨p, hp⟩ := hT
  obtain ⟨k⟩ := kernel_nonempty p.val
  obtain ⟨f, hf, hn, hfpos⟩ := exists_positive_test hG (adelicPoint (r ⟨p, k⟩).val.val)
  have hb : RationalBlocksStatement.{u} :=
    rationalBlocks_of_summability (rationalSummability_of_expansion hx)
  obtain ⟨-, -, hk, hs, -⟩ := hb hG θ hθ hreg M Γ S hΓ hS r hr 1 f (fun _ _ => rfl) hf
  have hd (s : S) := rationalBlock_detects hx hθ hreg M r hf hn s (hk s)
  refine ⟨f, hf, ?_⟩
  have ht : Summable fun s : T => M.rationalBlock r 1 f s.val := hs.subtype T
  have ht' : Summable fun s : T => (M.rationalBlock r 1 f s.val).re := Complex.reCLM.summable ht
  rw [Complex.re_tsum ht]
  exact ht'.tsum_pos (fun s => (hd s.val).1) ⟨p, hp⟩ ((hd p).2 k hfpos)

theorem ellipticPrenorms_of_vanishing (hx : RationalExpansionStatement.{u})
    (hm : HomogeneousMeasureStatement.{u}) (hi : EllipticIndexStatement.{u})
    (he : OrbitalSignStatement.{u}) (hp : OrbitalPoissonStatement.{u})
    (hv : OmittedBlocksVanish.{u}) : EllipticPrenorms.{u} := by
  intro F _ _ G hG θ L D hθ hreg x
  obtain ⟨M⟩ := (hx hG θ hθ hreg).1
  obtain ⟨N⟩ := StableMeasures.exists_of_measures hm hG θ
  obtain ⟨Γ, hΓ⟩ := (ellipticClasses hG θ).2.1
  obtain ⟨S, hS⟩ := (ellipticClasses hG θ).2.2.1
  obtain ⟨r, hr, -⟩ := (ellipticClasses hG θ).2.2.2 Γ S hΓ hS
  obtain ⟨p, hst, -⟩ := hS x
  by_contra hmiss
  let T : Set S := {s | ¬ ∃ q, D.SpecialPrenorm s.val.val q}
  have hT : p ∈ T := by
    rintro ⟨q, hq⟩
    exact hmiss ⟨q, D.specialPrenorm_of_stablyConjugate hG ((stableConjugacy hG θ).1.symm hst) hq⟩
  obtain ⟨f, hf, hpos⟩ := exists_positive_sum hx hθ hreg M hΓ hS r hr T ⟨p, hT⟩
  have hw : TrivialOnRational (1 : Character G) := fun _ _ => rfl
  have hz : (∑' s : T, M.characterBlock N 1 f s.val.val) = 0 :=
    hv hG D hθ hreg M N S hS 1 f hw hf
  have hzero : (∑' s : T, M.rationalBlock r 1 f s.val) = 0 := by
    simp_rw [M.block_eq N hi he hp hθ hreg r hr 1 f hw hf]
    rw [tsum_mul_left, hz, mul_zero]
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

theorem vanishing_of_ellipticPrenorms (ha : EllipticPrenorms.{u}) : OmittedBlocksVanish.{u} := by
  intro F _ _ G hG θ L D hθ hreg M N S hS ω f hw hf
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  exact fun s => (s.property (ha hG D hθ hreg s.val.val)).elim

open Endoscopy.SimultaneousTransfer in
/-- At points with a regular model the special prenorm already follows
from the strongly regular case. -/
theorem ellipticPrenorms_of_singular
    (hs : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
      (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
        ∀ p : EllipticPoint hG θ, ¬ Nonempty (RegularModel θ p.val) → ∃ q, D.SpecialPrenorm p.val q) :
    EllipticPrenorms.{u} := by
  intro F _ _ G hG θ L D hθ hreg p
  by_cases h : Nonempty (RegularModel θ p.val)
  · obtain ⟨q, hq, -⟩ := (regularPrenorm hG θ L D p.val h).1
    exact ⟨q, hq⟩
  exact hs hG D hθ hreg p h

end PairExpansion

theorem pairExpansionDetection : PairExpansionDetectionStatement.{u} := by
  intro hx hm hi he hp
  have hd : PairExpansion.OmittedBlocksVanish.{u} ↔ PairExpansion.EllipticPrenorms.{u} :=
    ⟨PairExpansion.ellipticPrenorms_of_vanishing hx hm hi he hp,
     PairExpansion.vanishing_of_ellipticPrenorms⟩
  refine ⟨hd, ?_⟩
  intro ha hv hc hfin
  have hb : RationalBlocksStatement.{u} :=
    rationalBlocks_of_summability (rationalSummability_of_expansion hx)
  have hs : PrestabilizationStatement.{u} := prestabilization_of_poisson hm hi ellipticClasses hb he hp
  exact (pairExpansionCriterion ha hv hc hs hfin).trans hd

end Langlands.Stabilization.TwistedElliptic
