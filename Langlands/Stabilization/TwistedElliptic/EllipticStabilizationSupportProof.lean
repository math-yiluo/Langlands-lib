import Langlands.Stabilization.TwistedElliptic.EllipticStabilizationSupport
import Langlands.Stabilization.TwistedElliptic.EllipticTraceDetection
import Langlands.Stabilization.TwistedElliptic.SpecialRational

/-! # Support forced by the zero endoscopic family -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Global Centralizer OrbitalAverage

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace EllipticStabilization

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {ha : EndoscopicAutomorphismStatement.{u}} {A : EllipticEndoscopy L}

private theorem zero_test (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L) :
    A.TestFunction D 0 := by
  let := A.M.reductive.isAffineHom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  intro y
  exact AdelicGroupPoints.isAdelicTestFunction_zero

private theorem zero_orbital {p : A.M.FPoints D} (r : A.OrbitalData D p) :
    r.orbital 0 = 0 := by
  simp [EllipticEndoscopy.OrbitalData.orbital, Kappa.orbital, Kappa.integrand,
    EllipticEndoscopy.pull]

private theorem zero_stable (m : A.Measures D ha) : m.ST 0 = 0 := by
  have e : A.average D m.dz 0 = 0 := by
    funext y
    simp [EllipticEndoscopy.average]
  simp [EllipticEndoscopy.Measures.ST, EllipticEndoscopy.Measures.term,
    EllipticEndoscopy.Measures.value, e, zero_orbital]

/-- A test vanishing at all the translated special endpoints matches the zero
function on every endoscopic central form. -/
theorem matches_zero (m : A.Measures D ha) {f : Test G}
    (hv : ∀ (X : SpecialData D) (a : X.P.Space D) (z : positiveTwistedCentre θ),
      f (z.val * X.P.endpoint D a) = 0) : MatchesTranslates m f 0 := by
  intro z U p _ r
  change r.orbital 0 = _
  rw [zero_orbital]
  have he : U.pair.base.P.integrand D U.pair.character (OrbitalAverage.translate z f) = 0 := by
    funext a
    simp only [Enlargement.integrand, OrbitalAverage.translate, hv U.pair.base a z,
      mul_zero, Pi.zero_apply]
  simp [AdmissiblePair.orbital, Enlargement.Volume.orbital, he]

/-- The zero matching family forces the rational trace to vanish, while the
rational summability clause still applies to the same test. -/
theorem trace_vanish (H : EllipticStabilizationStatement.{u}) (D : TwistedInnerForm θ L)
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ) {Γ : Set (EllipticPoint hG θ)}
    (hΓ : IsGamma hG θ Γ) {f : Test G} (hf : IsTest hG f)
    (hv : ∀ (X : SpecialData D) (a : X.P.Space D) (z : positiveTwistedCentre θ),
      f (z.val * X.P.endpoint D a) = 0) :
    ∃ M : EllipticMeasures hG θ, (Summable fun p : Γ => M.term 1 f p.val) ∧
      M.ellipticTrace Γ 1 f = 0 := by
  obtain ⟨ha, h⟩ := H
  obtain ⟨⟨M⟩, ⟨N⟩, -, ⟨Q, hQ⟩, h⟩ := h hG D hθ hr 1 (fun _ _ => rfl)
  obtain ⟨⟨m⟩, hm⟩ := h Q hQ
  obtain ⟨-, hs, he⟩ := (hm M N m Γ hΓ).2 f (fun _ => 0) hf
    (fun B => zero_test B.val D) (fun B => matches_zero (m B) hv)
  refine ⟨M, hs, he.2.2.trans ?_⟩
  simp [zero_stable]

end EllipticStabilization

open EllipticStabilization

/-- A necessary condition for the simultaneous transfer identity. -/
theorem ellipticStabilizationSupport : EllipticStabilizationSupportStatement.{u} := by
  intro H F _ _ G hG θ L D hθ hr p U hU
  obtain ⟨Γ, hΓ, hp⟩ := gamma_mem p
  obtain ⟨f, hf, hn, hpos, hfU⟩ := test_near hG _ hU
  by_contra h
  have hv (X : SpecialData D) (a : X.P.Space D) (z : positiveTwistedCentre θ) :
      f (z.val * X.P.endpoint D a) = 0 := by
    apply hfU
    intro he
    have hd := (specialSpaceStatement hG D X.P X.special).1
    exact h ⟨X.point, X.model, X.R, X.P, X.P.endpoint D a, z, he,
      (X.P.locallyEverywhere_iff D hd X.special _).mpr ⟨a, rfl⟩⟩
  obtain ⟨M, hs, he⟩ := trace_vanish H D hθ hr hΓ hf hv
  have ht := trace_pos hθ hr M hf hn hs ⟨p, hp⟩ hpos
  rw [he, Complex.zero_re] at ht
  exact lt_irrefl _ ht

/-- For a trivial fixed positive centre, the elliptic identity itself is
approximated by adelic points with a special prenorm locally everywhere. -/
theorem ellipticStabilizationSupport_one (H : EllipticStabilizationStatement.{u})
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (he : IsElliptic hG θ 1) (hr : SplitRegular θ)
    [Subsingleton (positiveTwistedCentre θ)] (U : Set (AdelicGroupPoints F G)) (hU : U ∈ 𝓝 1) :
    ∃ (q : Geom L.group) (M : StableModel L q) (R : TorusResolution M.i)
      (P : Enlargement M R) (δ : AdelicGroupPoints F G), δ ∈ U ∧ P.LocallyEverywhere D δ := by
  have e : adelicPoint (1 : rationalPoints G) = 1 := by simp [adelicPoint]
  obtain ⟨q, M, R, P, δ, z, hz, hd⟩ := ellipticStabilizationSupport H hG D he.1 hr
    ⟨1, he⟩ U (by simpa only [e] using hU)
  exact ⟨q, M, R, P, δ, by simpa [Subsingleton.elim z 1] using hz, hd⟩

end Langlands.Stabilization.TwistedElliptic
