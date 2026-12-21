import Langlands.Stabilization.TwistedElliptic.QuasiTamagawa
import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.Stabilization.TwistedElliptic.EllipticClasses
import Langlands.Global.AdelicLocalFinitenessStatement

/-! # The elliptic trace by the rational expansion of Labesse V.1.2 -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

abbrev Test (G : GroupScheme (Spec (CommRingCat.of F))) := AdelicGroupPoints F G → ℂ

abbrev Character (G : GroupScheme (Spec (CommRingCat.of F))) :=
  AdelicGroupPoints F G →ₜ* Circle

def TrivialOnRational (ω : Character G) : Prop :=
  ∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, ω g = 1

/-- Smooth compact support in the chart `g ↦ g δ₀`. -/
def IsTest (hG : IsConnectedReductive G) (f : Test G) : Prop :=
  letI := hG.isAffineHom
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  AdelicGroupPoints.IsAdelicTestFunction F G f

/-- Right twisted conjugation in the adelic chart. -/
def adelicEndpoint (θ : G ≅ G) (p : rationalPoints G) (x : AdelicGroupPoints F G) :
    AdelicGroupPoints F G :=
  x⁻¹ * adelicPoint p * AdelicGroupPoints.map F G G θ.hom x

/-- The `f⁰` of V.1, averaged only along the fixed split centre. -/
def fixedAverage {θ : G ≅ G} (dz : Measure (positiveTwistedCentre θ)) (f : Test G) :
    Test G := fun y => ∫ z, f (z.val * y) ∂dz

variable (hG : IsConnectedReductive G) (θ : G ≅ G)

/-- The measures for V.1.2 with their normalization conditions. -/
structure EllipticMeasures where
  dg : AdelicMeasure G
  dz : Measure (positiveTwistedCentre θ)
  di : ∀ p : EllipticPoint hG θ, AdelicMeasure (stable hG θ p.val)
  dq : ∀ p : EllipticPoint hG θ, OrbitMeasure (stableι hG θ p.val)
  ambient : IsConnectedTamagawa dg
  split : IsTwistedHaar hG θ dz
  centralizer : ∀ p : EllipticPoint hG θ, ∃ t, HasTamagawa (stable hG θ p.val) (di p) t
  quotient : ∀ p : EllipticPoint hG θ, letI := hG.isAffineHom
    IsOrbitMeasure (stableι hG θ p.val) (di p) dg (dq p)

variable {hG θ}

abbrev RationalOrbit (p : EllipticPoint hG θ) := Orbit (stableι hG θ p.val)

def TrivialOnStable (ω : Character G) (p : EllipticPoint hG θ) : Prop :=
  ∀ x ∈ adelicImage (stableι hG θ p.val), ω x = 1

def orbitIntegrand (p : EllipticPoint hG θ) (ω : Character G) (f : Test G) :
    RationalOrbit p → ℂ := fun q =>
  (ω q.out : ℂ) * f (adelicEndpoint θ p.val q.out)

namespace EllipticMeasures

variable (M : EllipticMeasures hG θ)

/-- The number computed from the actual covolume. -/
def tau (p : EllipticPoint hG θ) : ℝ := (M.centralizer p).choose

theorem tau_eq (p : EllipticPoint hG θ) {t : ℝ} (ht : IsCovolume (M.di p) t) :
    M.tau p = t :=
  (M.centralizer p).choose_spec.2.unique ht

open Classical in
/-- Ordinary twisted orbital integral with Labesse's vanishing convention. -/
def orbital (p : EllipticPoint hG θ) (ω : Character G) (f : Test G) : ℂ :=
  letI : MeasurableSpace (RationalOrbit p) := borel _
  if TrivialOnStable ω p then ∫ q, orbitIntegrand p ω f q ∂M.dq p else 0

theorem orbital_zero (p : EllipticPoint hG θ) (ω : Character G) (f : Test G)
    (h : ¬ TrivialOnStable ω p) : M.orbital p ω f = 0 := by
  simp [orbital, h]

/-- Descent of the integrand and absolute convergence in the contributing case. -/
def OrbitalConverges (p : EllipticPoint hG θ) (ω : Character G) (f : Test G) : Prop :=
  letI : MeasurableSpace (RationalOrbit p) := borel _
  TrivialOnStable ω p →
    (∀ x, orbitIntegrand p ω f (toOrbit (stableι hG θ p.val) x) =
      (ω x : ℂ) * f (adelicEndpoint θ p.val x)) ∧
    Integrable (orbitIntegrand p ω f) (M.dq p)

def term (ω : Character G) (f : Test G) (p : EllipticPoint hG θ) : ℂ :=
  (M.tau p : ℂ) / (iota hG θ p.val : ℂ) * M.orbital p ω (fixedAverage M.dz f)

/-- Rational expansion of the elliptic trace, Proposition V.1.2. -/
def ellipticTrace (Γ : Set (EllipticPoint hG θ)) (ω : Character G) (f : Test G) : ℂ :=
  (jacobian θ : ℂ) * ∑' p : Γ, M.term ω f p.val

end EllipticMeasures

/-- Well-definedness of the elliptic expansion with the normalization `c(I,L) = 1`. -/
def RationalExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    Nonempty (EllipticMeasures hG θ) ∧ (∃ Γ, IsGamma hG θ Γ) ∧
    ∀ (M : EllipticMeasures hG θ) (Γ : Set (EllipticPoint hG θ)), IsGamma hG θ Γ →
    ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
      (∀ y : AdelicGroupPoints F G,
        Integrable (fun z : positiveTwistedCentre θ => f (z.val * y)) M.dz) ∧
      (∀ p, M.OrbitalConverges p ω (fixedAverage M.dz f)) ∧
      Summable (fun p : Γ => M.term ω f p.val) ∧
      ∀ (N : EllipticMeasures hG θ) (Δ : Set (EllipticPoint hG θ)), IsGamma hG θ Δ →
        M.ellipticTrace Γ ω f = N.ellipticTrace Δ ω f

end Langlands.Stabilization.TwistedElliptic
