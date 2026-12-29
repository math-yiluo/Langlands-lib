import Langlands.Stabilization.TwistedElliptic.RationalExpansionInputs
import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometryProof
import Langlands.Stabilization.TwistedElliptic.KappaOrbitalReductionProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Global.AdelicGroupPolish

/-! # Elliptic orbital convergence from properness on the stable quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

/-- The displacement of the endpoint from the base point is in the moving image. -/
private theorem endpoint_log_sub (θ : G ≅ G) (p : rationalPoints G) (x : AdelicGroupPoints F G) :
    characterLog F G (adelicEndpoint θ p x) - characterLog F G (adelicPoint p) =
      splitDifference θ (characterLog F G x) := by
  have hi : characterLog F G x⁻¹ = -characterLog F G x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← characterLog_mul, inv_mul_cancel, characterLog_one]
  rw [adelicEndpoint, characterLog_mul, characterLog_mul, hi, characterLog_map,
    splitDifference, LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- The character takes the same value on any representative of the left coset. -/
private theorem character_out (p : EllipticPoint hG θ) (ω : Character G)
    (hω : TrivialOnStable ω p) (x : AdelicGroupPoints F G) :
    ω (toOrbit (stableι hG θ p.val) x).out = ω x := by
  let i := stableι hG θ p.val
  have hx : x * (toOrbit i x).out⁻¹ ∈ adelicImage i :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out x)
  have ht := hω _ hx
  rw [map_mul, map_inv, mul_inv_eq_one] at ht
  exact ht.symm

set_option maxHeartbeats 800000 in
/-- Descent and properness of the endpoint suffice for both integrability assertions. -/
theorem orbitalConvergence_of_proper
    (h : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : EllipticPoint hG θ),
      IsProperMap (fun q : RationalOrbit p => adelicEndpoint θ p.val q.out) ∧
        ∀ x, adelicEndpoint θ p.val (toOrbit (stableι hG θ p.val) x).out = adelicEndpoint θ p.val x) :
    OrbitalConvergenceStatement.{u} := by
  intro F _ _ G hG θ _ hr M ω f _ hf
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hfc : Continuous f := hf.1.1
  have hfs : HasCompactSupport f := hf.2.1
  have : M.dz.IsHaarMeasure := M.split.1
  constructor
  · intro y
    have hy : IsClosedEmbedding (fun z : positiveTwistedCentre θ => z.val * y) :=
      (Homeomorph.mulRight y).isClosedEmbedding.comp
        (closed_twistedCentre splitCentreStatement hG θ).isClosedEmbedding_subtypeVal
    obtain ⟨hc, hs⟩ := Kappa.comp_of_isProperMap hy.isProperMap hfc hfs
    exact hc.integrable_of_hasCompactSupport hs
  intro p
  obtain ⟨hp, he⟩ := h hG θ p
  let i := stableι hG θ p.val
  let : MeasurableSpace (RationalOrbit p) := borel _
  have : BorelSpace (RationalOrbit p) := ⟨rfl⟩
  refine fun hω => ⟨?_, ?_⟩
  · intro x
    rw [orbitIntegrand, character_out p ω hω x, he x]
  have : IsClosedImmersion i.hom.hom.left := (stableCentralizer hG θ p.val).1
  have : IsAffine (stable hG θ p.val).X.left := isAffine_of_isAffineHom i.hom.hom.left
  let : TopologicalSpace (AdelicGroupPoints F (stable hG θ p.val)) :=
    AdelicGroupPoints.topologicalSpace F _
  have hc := (AdelicGroupPoints.isClosedEmbedding_map F (stable hG θ p.val) G i).isClosed_range
  have : T2Space (RationalOrbit p) := leftQuotient_t2Space (adelicImage i) hc
  have : SecondCountableTopology (RationalOrbit p) :=
    (leftQuotient_isOpenQuotientMap (adelicImage i)).secondCountableTopology
  obtain ⟨_, _, _, hq⟩ := M.quotient p
  have := hq.regular
  have hw : Continuous (fun q : RationalOrbit p => ω q.out) := by
    have hπ : IsQuotientMap (toOrbit i) := isQuotientMap_quotient_mk'
    apply hπ.continuous_iff.mpr
    rw [show (fun q : RationalOrbit p => ω q.out) ∘ toOrbit i = ω from
      funext (character_out p ω hω)]
    exact ω.continuous
  let e := fun q : RationalOrbit p => adelicEndpoint θ p.val q.out
  have hΦ := Kappa.proper_centre_mul hG hr (e := e) hp (characterLog F G (adelicPoint p.val))
    (fun q => ⟨characterLog F G q.out, endpoint_log_sub θ p.val q.out⟩)
  obtain ⟨hc, hs⟩ := Kappa.fixedAverage_comp (e := e) hΦ M.dz hfc hfs
  exact ((continuous_subtype_val.comp hw).mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left hs)

end Langlands.Stabilization.TwistedElliptic
