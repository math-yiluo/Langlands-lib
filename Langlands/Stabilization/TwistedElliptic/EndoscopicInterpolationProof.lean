import Langlands.Stabilization.TwistedElliptic.EndoscopicInterpolation
import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbitalReductionProof
import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryDetectionProof
import Langlands.Automorphic.GroupSchemeFiniteLevelSlices

/-! # Interpolation by localized tests in the central form -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Langlands.Automorphic.GroupSchemeFunctions

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {p : A.M.FPoints D}

namespace EllipticEndoscopy

/-- It suffices to check the test condition in one chart. -/
theorem testFunction_of_chart (y : A.APoints D) (g : A.FunctionSpace D)
    (hg : IsTest A.M.reductive (g ∘ A.chart D y)) : A.TestFunction D g := by
  let := A.M.reductive.isAffineHom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  obtain ⟨d, hd⟩ := A.M.reductive.exists_smoothOfRelativeDimension
  intro z
  obtain ⟨a, rfl⟩ := (A.chart_bijective D y).surjective z
  have h := AdelicGroupPoints.isAdelicTestFunction_comp_mul_mul hd
    (h := g ∘ A.chart D y) hg 1 a
  simpa only [IsTest, Function.comp_def, chart_mul, one_mul] using h

/-- Transfer a test in the group coordinates to the central form. -/
theorem exists_test_pull (p : A.M.FPoints D) (f : Test A.M.group)
    (hf : IsTest A.M.reductive f) :
    ∃ g : A.FunctionSpace D, A.TestFunction D g ∧ A.pull D p g = f := by
  let e := Equiv.ofBijective _ (A.chart_bijective D (A.diagonalPoint D p))
  let g : A.FunctionSpace D := f ∘ e.symm
  have h : A.pull D p g = f := by
    ext x
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  refine ⟨g, testFunction_of_chart (A.diagonalPoint D p) g ?_, h⟩
  change IsTest A.M.reductive (A.pull D p g)
  rwa [h]

theorem TestFunction.const_mul {g : A.FunctionSpace D} (hg : A.TestFunction D g) (b : ℂ) :
    A.TestFunction D (fun y => b * g y) := by
  let := A.M.reductive.isAffineHom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  intro y
  obtain ⟨⟨hc, hs, L', ho, hL⟩, hk, R, hr, hR⟩ := hg y
  refine ⟨⟨continuous_const.mul hc, fun z => (InfinitePlotSmoothFunctions F A.M.group).smul_mem b
    (hs z), L', ho, fun l hl x => congrArg (b * ·) (hL l hl x)⟩,
    HasCompactSupport.mul_left (f := fun _ => b) hk, R, hr, fun l hl x =>
      congrArg (b * ·) (hR l hl x)⟩

namespace OrbitalData

variable (m : A.OrbitalData D p)

theorem orbital_const_mul (b : ℂ) (g : A.FunctionSpace D) :
    m.orbital (fun y => b * g y) = b * m.orbital g := by
  let := m.dx.topology
  let := borel (Kappa.Space m.unitPoint)
  unfold orbital Kappa.orbital
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with c
  exact mul_left_comm _ _ _

/-- Choose a test near the rational endpoint and rescale its nonzero integral. -/
theorem prescribe (b : ℂ) (U : Set (AdelicGroupPoints F A.M.group)) (hU : U ∈ 𝓝 1) :
    ∃ g : A.FunctionSpace D, A.TestFunction D g ∧ m.orbital g = b ∧
      Function.support g ⊆ A.chart D (A.diagonalPoint D p) '' U := by
  have hg := (kappaOrbital A.M.reductive m.origin.φ m.origin.elliptic.1 m.origin.regular
    m.unitPoint m.dx m.normalized).1
  obtain ⟨V, hv, a, ha⟩ := Kappa.sign_near m.unitPoint m.dx m.normalized hg
  have he : adelicPoint m.unitPoint.val = 1 := by simp [adelicPoint]
  rw [he] at hv
  obtain ⟨f, hf, hn, hp, hz⟩ := EllipticStabilization.test_near A.M.reductive 1
    (Filter.inter_mem hU hv)
  obtain ⟨g, ht, hgf⟩ := exists_test_pull (A := A) p f hf
  have hne : m.orbital g ≠ 0 := by
    rw [orbital, hgf]
    refine Kappa.trivial_orbital_ne m.unitPoint _ m.normalized hg m.R f hf hn
      (he.symm ▸ hp) a ?_
    exact fun c hc => ha c (show Kappa.endpoint m.unitPoint c ∈ U ∩ V from
      by_contra fun h => hc (hz _ h)).2
  refine ⟨_, ht.const_mul (b / m.orbital g), ?_, ?_⟩
  · rw [orbital_const_mul, div_mul_cancel₀ _ hne]
  intro y hy
  obtain ⟨x, rfl⟩ := (A.chart_bijective D (A.diagonalPoint D p)).surjective y
  refine ⟨x, ?_, rfl⟩
  by_contra hx
  apply hy
  change b / m.orbital g * A.pull D p g x = 0
  rw [hgf, hz x (fun h => hx h.1), mul_zero]

theorem orbital_zero_of_avoids {q : A.M.FPoints D} {U : Set (AdelicGroupPoints F A.M.group)}
    (h : m.Avoids q U) {g : A.FunctionSpace D}
    (hs : Function.support g ⊆ A.chart D (A.diagonalPoint D q) '' U) : m.orbital g = 0 := by
  have hz (c : Kappa.Space m.unitPoint) : A.pull D p g (Kappa.endpoint m.unitPoint c) = 0 :=
    by_contra fun he => h c (hs (show m.endpoint c ∈ Function.support g from he))
  simp only [orbital, Kappa.orbital, Kappa.integrand, hz, mul_zero, integral_zero]

theorem orbital_sum {I : Type u} [Fintype I] (g : I → A.FunctionSpace D)
    (hg : ∀ i, A.TestFunction D (g i)) :
    m.orbital (fun y => ∑ i, g i y) = ∑ i, m.orbital (g i) := by
  let := m.dx.topology
  let := borel (Kappa.Space m.unitPoint)
  have hi (i : I) : Integrable (Kappa.integrand m.unitPoint m.R 1 (A.pull D p (g i))) m.dx.measure :=
    (m.good kappaOrbital (hg i)).2.2
  unfold orbital Kappa.orbital
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with c
  simp only [Kappa.integrand, pull, Function.comp_apply, Finset.mul_sum]

end OrbitalData

end EllipticEndoscopy

theorem endoscopicInterpolation : EndoscopicInterpolationStatement.{u} := by
  intro F _ _ L G θ D A
  refine ⟨fun p m => m.prescribe, ?_⟩
  intro I _ p m b U hU
  choose g hg he hs using fun i => (m i).prescribe (b i) (U i) (hU i)
  refine ⟨fun y => ∑ i, g i y, ?_, ?_⟩
  · let := A.M.reductive.isAffineHom
    let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
    intro y
    exact AdelicGroupPoints.isAdelicTestFunction_finset_sum Finset.univ
      (fun i => g i ∘ A.chart D y) (fun i _ => hg i y)
  intro q r s hsame havoid
  rw [r.orbital_sum g hg, ← Finset.sum_subset (Finset.subset_univ s)
    (f := fun i => r.orbital (g i)) (fun i _ hi => r.orbital_zero_of_avoids (havoid i hi) (hs i))]
  exact Finset.sum_congr rfl fun i hi => (hsame i hi _ (hg i)).trans (he i)

end Langlands.Stabilization.TwistedElliptic
