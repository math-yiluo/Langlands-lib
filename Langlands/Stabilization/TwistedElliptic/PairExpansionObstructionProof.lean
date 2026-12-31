import Langlands.Stabilization.TwistedElliptic.PairExpansionObstruction
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryGeometricProof
import Langlands.Stabilization.TwistedElliptic.SpecialIsolation
import Langlands.Stabilization.TwistedElliptic.EllipticTraceDetection
import Langlands.Stabilization.TwistedElliptic.RationalExpansionProof
import Langlands.Stabilization.TwistedElliptic.SpecialFiniteness
import Langlands.Stabilization.TwistedElliptic.SpecialPairsProof
import Langlands.Stabilization.TwistedElliptic.AdelicTransportExistsProof
import Langlands.Stabilization.TwistedElliptic.AdelicTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicCosetAssembly
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof
import Langlands.Stabilization.TwistedElliptic.TorusResolutionProof
import Langlands.Stabilization.TwistedElliptic.OrbitCountabilityProof
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts

/-! # Failure of the elliptic pair identity by adelic isolation -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

/-- Stable measures exist by choosing a single resolution and a single
connected enlargement at each elliptic point. -/
theorem StableMeasures.exists_of_transport (hG : IsConnectedReductive G) (θ : G ≅ G) :
    Nonempty (StableMeasures hG θ) := by
  have hex (p : EllipticPoint hG θ) : ∃ dx : Kappa.Volume p, IsCosetTamagawa dx := by
    obtain ⟨⟨R, -⟩, -⟩ := torusResolution hG θ p.val p.property.1
    obtain ⟨⟨P⟩, hcomp⟩ := (adelicCoset hG θ p.val p.property.1).2 R
    obtain ⟨da, hda, -⟩ := (connectedTamagawa P.connected).2.2.2
    have ha : da.IsHaarMeasure := by
      obtain ⟨-, t, ht, -⟩ := hda
      exact ht.1
    obtain ⟨m, hm⟩ := adelicTransportExists R P da ha
    have ht : P.IsTransport m := (P.isTransport_iff m).2 ⟨da, hda, hm⟩
    obtain ⟨dh, hdh, -⟩ := (connectedTamagawa P.reductive).2.2.2
    obtain ⟨S, hS, hcov⟩ := orbitCountability hG θ p.val p.property.1 R P
    have hcover : ∀ c, ∃ x ∈ S, ∃ g : AdelicGroupPoints F P.H,
        P.Presents c (x.val * extend P.H g) := by
      obtain ⟨e, he⟩ := hcomp P
      intro c
      obtain ⟨x, hx, g, hd⟩ := hcov (e c)
      exact ⟨x, hx, g, (he c _).1 hd⟩
    obtain ⟨dx, hdx⟩ := P.exists_measures (hcomp P) ⟨S, hS, hcover⟩ P.isClosed_stab hdh ht
    exact ⟨dx, R, P, hdx⟩
  choose dx hd using hex
  exact ⟨⟨fun p => (hd p).choose, dx, hd⟩⟩

namespace PairExpansion

/-- A test vanishing on all central translates of locally linked endpoints
annihilates the individual terms for every averaging measure. -/
theorem term_eq_zero_of_vanish {f : Test G}
    (hv : ∀ (X : SpecialData D) (a : X.P.Space D) (z : positiveTwistedCentre θ),
      f (z.val * X.P.endpoint D a) = 0) (dz : Measure (positiveTwistedCentre θ))
    (A : AdmissiblePair D) : A.term (fixedAverage dz f) = 0 := by
  have ho : A.orbital (fixedAverage dz f) = 0 := by
    apply Enlargement.Volume.orbital_eq_zero
    intro a
    unfold fixedAverage
    simp only [hv A.base a, integral_zero]
  rw [AdmissiblePair.term, ho, zero_div]

open EllipticStabilization in
/-- Detect a geometric obstruction in the trace without using a comparison
between different representatives of any special pair. -/
theorem trace_pos_terms_zero (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (hell : IsElliptic hG θ 1) (hr : SplitRegular θ) [Subsingleton (positiveTwistedCentre θ)]
    (hno : ¬ D.GeometricallySpecial 1) :
    ∃ (M : EllipticMeasures hG θ) (Γ : Set (EllipticPoint hG θ)) (f : Test G),
      IsGamma hG θ Γ ∧ IsTest hG f ∧ 0 < (M.ellipticTrace Γ 1 f).re ∧
      ∀ (dz : Measure (positiveTwistedCentre θ)) (A : AdmissiblePair D),
        A.term (fixedAverage dz f) = 0 := by
  obtain ⟨U, hU, hu⟩ := SpecialSupport.isolation_one hG D hell.1 hno
  let p : EllipticPoint hG θ := ⟨1, hell⟩
  obtain ⟨Γ, hΓ, hp⟩ := gamma_mem p
  have he : adelicPoint p.val = 1 := by simp [p, adelicPoint]
  obtain ⟨f, hf, hn, hpos, hfU⟩ := test_near hG (adelicPoint p.val) (U := U) (he.symm ▸ hU)
  obtain ⟨⟨M⟩, -, hex⟩ := rationalExpansion hG θ hell.1 hr
  have hs := (hex M Γ hΓ 1 f (fun _ _ => rfl) hf).2.2.1
  refine ⟨M, Γ, f, hΓ, hf, trace_pos hell.1 hr M hf hn hs ⟨p, hp⟩ hpos,
    term_eq_zero_of_vanish ?_⟩
  intro X a z
  apply hfU
  intro hm
  have hd := (specialSpaceStatement hG D X.P X.special).1
  exact hu X.P (X.P.endpoint D a) (by simpa [Subsingleton.elim z 1] using hm)
    ((X.P.locallyEverywhere_iff D hd X.special _).mpr ⟨a, rfl⟩)

end PairExpansion

/-- An actual positive rational trace and a summable series with every term zero. -/
theorem pairExpansionObstruction : PairExpansionObstructionStatement := by
  obtain ⟨G, hG, θ, L, D, _, _, hθ, hr, hell, hz, hno, -⟩ := pairExpansionUnitaryGeometric
  have hng : ¬ D.GeometricallySpecial 1 := fun ⟨x, hx⟩ => hno _ hx x rfl
  obtain ⟨M, Γ, f, hΓ, hf, ht, hv⟩ := PairExpansion.trace_pos_terms_zero hG D hell hr hng
  obtain ⟨N⟩ := StableMeasures.exists_of_transport hG θ
  have hw : TrivialOnRational (1 : Character G) := fun _ _ => rfl
  obtain ⟨P, hP⟩ := PairExpansion.exists_system hG specialPairs D 1
  have gap (S : Set (AdmissiblePair D)) :
      (Summable fun A : S => A.val.term (fixedAverage M.dz f)) ∧
      ∀ N : StableMeasures hG θ, M.ellipticTrace Γ 1 f ≠
        (M.twistedTau N : ℂ) * ∑' A : S, A.val.term (fixedAverage M.dz f) := by
    have hzero : (fun A : S => A.val.term (fixedAverage M.dz f)) = 0 :=
      funext fun A => hv M.dz A.val
    rw [hzero]
    refine ⟨summable_zero, fun N he => ?_⟩
    change M.ellipticTrace Γ 1 f = (M.twistedTau N : ℂ) * ∑' _ : S, (0 : ℂ) at he
    rw [tsum_zero, mul_zero] at he
    rw [he, Complex.zero_re] at ht
    exact lt_irrefl _ ht
  refine ⟨⟨G, hG, θ, L, D, M, Γ, f, hθ, hr, hell, hΓ, hw, hf, ⟨N⟩, ⟨P, hP⟩,
    ht, hv, fun S _ => gap S⟩, ?_⟩
  intro H
  exact (gap P).2 N (((H hG D hθ hr 1 hw).2 M N Γ P hΓ hP f hf).2)

/-- The pair expansion in universe zero fails. -/
theorem not_pairExpansionStatement : ¬ PairExpansionStatement.{0} := pairExpansionObstruction.2

end Langlands.Stabilization.TwistedElliptic
