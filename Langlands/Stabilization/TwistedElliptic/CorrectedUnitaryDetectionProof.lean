import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryDetection
import Langlands.Stabilization.TwistedElliptic.AdelicQuotientPoint
import Langlands.Stabilization.TwistedElliptic.KappaOrbitalProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionObstructionProof

/-! # Local detection of the signed coset integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u

namespace Kappa

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} (p : EllipticPoint hG θ)

/-- The identity section of the quotient gives the rational endpoint. -/
theorem exists_rational_endpoint (dx : Volume p) (hdx : IsCosetTamagawa dx) :
    ∃ c : Space p, endpoint p c = adelicPoint p.val := by
  obtain ⟨R, P, -⟩ := hdx
  obtain ⟨Y, q, hq⟩ := P.exists_presentation
  obtain ⟨c, hc⟩ := (P.restrict_presentation hq).exists_coset
    ((1 : adelicSpec F ⟶ G.X) ≫ P.j.hom.hom ≫ q)
  have he : c.HasEndpoint θ p.val (endpoint p c) :=
    Classical.epsilon_spec ((adelicCoset hG θ p.val p.property.1).1 c).exists
  have hm : (1 : adelicSpec F ⟶ G.X) ∈ c.sections _ (𝟙 _) :=
    (hc _ _ _).mpr (Category.id_comp _).symm
  refine ⟨c, ?_⟩
  simpa using he _ (𝟙 _) 1 hm

/-- Removing the closed image of the other signs gives one neighbourhood
that works regardless of the subsequent choice of measure or resolution. -/
theorem sign_near (dx : Volume p) (hdx : IsCosetTamagawa dx) (hg : Geometry p dx) :
    ∃ U ∈ 𝓝 (adelicPoint p.val), ∃ a : ℤˣ, ∀ c, endpoint p c ∈ U → sign p c = a := by
  let := dx.topology
  obtain ⟨b, hb⟩ := exists_rational_endpoint p dx hdx
  let S := {c | sign p c = sign p b}ᶜ
  have hs : IsClosed S := (hg.2.2.isOpen_fiber _).isClosed_compl
  refine ⟨(endpoint p '' S)ᶜ, (hg.1.isClosedMap S hs).isOpen_compl.mem_nhds ?_,
    sign p b, fun c hc => by_contra fun h => hc ⟨c, h, rfl⟩⟩
  rintro ⟨c, hc, he⟩
  exact hc (show sign p c = sign p b by rw [sign, sign, he, hb])

/-- For the trivial character the integrand is a constant unit times the
pullback of the test, provided the sign is constant over its support. -/
private theorem trivial_integrand (R : Resolution p) (f : Test G) (a : ℤˣ)
    (hs : ∀ c, f (endpoint p c) ≠ 0 → sign p c = a) (c : Space p) :
    integrand p R 1 f c = (a.val : ℂ) * f (endpoint p c) := by
  by_cases hc : f (endpoint p c) = 0
  · simp [integrand, hc]
  simp [integrand, weight, hs c hc, pairing, TorusResolution.evaluate]

/-- Full support at the identity coset detects a test with positive real
part at the rational point and nonnegative real part everywhere. -/
theorem trivial_orbital_ne (dx : Volume p) (hdx : IsCosetTamagawa dx)
    (hg : Geometry p dx) (R : Resolution p) (f : Test G) (hf : IsTest hG f)
    (hn : ∀ x, 0 ≤ (f x).re) (hp : 0 < (f (adelicPoint p.val)).re)
    (a : ℤˣ) (hs : ∀ c, f (endpoint p c) ≠ 0 → sign p c = a) :
    orbital p R dx 1 f ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_rational_endpoint p dx hdx
  have hreg : dx.Regular := by
    obtain ⟨S, P, hm⟩ := hdx
    exact (P.regular_invariant_of_measures P.isClosed_stab hm).1
  let := dx.topology
  let := borel (Space p)
  let : BorelSpace (Space p) := ⟨rfl⟩
  have : T2Space (Space p) := hreg.1
  have : IsFiniteMeasureOnCompacts dx.measure := hreg.2.2.2.2.1
  have : dx.measure.IsOpenPosMeasure := hreg.2.2.2.2.2
  obtain ⟨hc, hk⟩ := comp_of_isProperMap hg.1 (show Continuous f from hf.1.1) hf.2.1
  have hi : Integrable (f ∘ endpoint p) dx.measure := hc.integrable_of_hasCompactSupport hk
  have hpos : 0 < (∫ c, f (endpoint p c) ∂dx.measure).re := by
    have hre : (∫ c, (f (endpoint p c)).re ∂dx.measure) =
        (∫ c, f (endpoint p c) ∂dx.measure).re := integral_re hi
    rw [← hre]
    exact integral_pos_of_integrable_nonneg_nonzero
      (f := fun c => (f (endpoint p c)).re) (x := b) (Complex.continuous_re.comp hc)
      hi.re (fun c => hn _) (by simpa only [hb] using hp.ne')
  have he : orbital p R dx 1 f = (a.val : ℂ) * ∫ c, f (endpoint p c) ∂dx.measure := by
    unfold orbital
    simp_rw [trivial_integrand p R f a hs]
    exact integral_const_mul _ _
  rw [he]
  refine mul_ne_zero (by exact_mod_cast a.ne_zero) fun hz => hpos.ne' ?_
  rw [hz, Complex.zero_re]

/-- A trivial fixed split centre scales the integral by its total mass. -/
theorem fixedAverage_orbital [Subsingleton (positiveTwistedCentre θ)]
    (dx : Volume p) (R : Resolution p) (κ : R.K) (f : Test G)
    (dz : Measure (positiveTwistedCentre θ)) :
    orbital p R dx κ (fixedAverage dz f) = dz.real Set.univ • orbital p R dx κ f := by
  let := dx.topology
  let := borel (Space p)
  have hav (y : AdelicGroupPoints F G) : fixedAverage dz f y = dz.real Set.univ • f y := by
    have hz (z : positiveTwistedCentre θ) : z.val * y = y := by
      rw [Subsingleton.elim z 1, Subgroup.coe_one, one_mul]
    simp only [fixedAverage, hz, integral_const]
  unfold orbital
  rw [← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun c => by simp only [integrand, hav, mul_smul_comm]

end Kappa

open Corrected.Unitary

theorem correctedUnitaryDetection : CorrectedUnitaryDetectionStatement := by
  intro C
  have hex := StableMeasures.exists_of_transport C.hG C.θ
  refine ⟨hex, ?_⟩
  intro V hV
  obtain ⟨N₀⟩ := hex
  let p := one C
  have he : adelicPoint p.val = 1 := by simp [p, one, adelicPoint]
  have hg (N : StableMeasures C.hG C.θ) : Kappa.Geometry p (N.dx p) :=
    (kappaOrbital C.hG C.θ C.ss C.regular p (N.dx p) (N.normalized p)).1
  obtain ⟨W, hw, a, ha⟩ := Kappa.sign_near p (N₀.dx p) (N₀.normalized p) (hg N₀)
  rw [he] at hw
  obtain ⟨t⟩ := trial_exists C
  obtain ⟨U, hu, ho, hu1⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hV hw) (t.isOpen.mem_nhds t.contains))
  obtain ⟨f, hf, hn, hp, hz⟩ := EllipticStabilization.test_near C.hG 1 (ho.mem_nhds hu1)
  let s : Trial C := ⟨t.M, t.Γ, t.gamma, t.mem, U, ho, hu1,
    t.isolated.mono_left (fun _ h => (hu h).2), f, hf, hn, hp, hz⟩
  refine ⟨s, fun _ h => (hu h).1.1, s.detected, ?_⟩
  intro N R
  have hraw : Kappa.orbital p R (N.dx p) 1 f ≠ 0 := by
    refine Kappa.trivial_orbital_ne p _ (N.normalized p) (hg N) R f hf hn (he.symm ▸ hp) a ?_
    exact fun c hc => ha c (hu (by_contra fun h => hc (hz _ h))).1.2
  have := C.centre
  have : s.M.dz.IsHaarMeasure := s.M.split.1
  refine ⟨hraw, ?_⟩
  rw [Kappa.fixedAverage_orbital]
  exact smul_ne_zero measureReal_univ_pos.ne' hraw

end Langlands.Stabilization.TwistedElliptic
