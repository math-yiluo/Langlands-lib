import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasure
import Langlands.Stabilization.TwistedElliptic.OrbitalSign
import Langlands.Stabilization.TwistedElliptic.RationalExpansion

/-! # The κ-orbital integrals of the first stabilization -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

namespace Kappa

variable (p : EllipticPoint hG θ)

abbrev Space := AdelicCoset (stableι hG θ p.val)
abbrev Resolution := TorusResolution (stableι hG θ p.val)
abbrev Volume := CosetMeasure (stableι hG θ p.val)

/-- The twisted conjugate at a coset. -/
def endpoint (c : Space p) : AdelicGroupPoints F G :=
  Classical.epsilon (c.HasEndpoint θ p.val)

theorem endpoint_eq (c : Space p) (h : ∃! δ, c.HasEndpoint θ p.val δ)
    {δ : AdelicGroupPoints F G} (hδ : c.HasEndpoint θ p.val δ) :
    endpoint p c = δ :=
  h.unique (Classical.epsilon_spec h.exists) hδ

def sign (c : Space p) : ℤˣ := OrbitalSign.value θ (endpoint p c)

variable (R : Resolution p)

def ab (c : Space p) : R.AdelicH0 := Classical.epsilon (R.HasAb c)

theorem ab_eq (h : R.Abelianization) {c : Space p} {z : R.AdelicH0}
    (hz : R.HasAb c z) : ab p R c = z :=
  (h.2.1 c).unique (Classical.epsilon_spec (h.2.1 c).exists) hz

/-- The character evaluated on the abelianized adelic coset. -/
def pairing (κ : R.K) (c : Space p) : Circle := R.evaluate κ (ab p R c)

theorem pairing_translate (h : R.Abelianization) (κ : R.K) (ω : Character G)
    (hw : R.Matches κ ω) {c c' : Space p} {g : AdelicGroupPoints F G}
    (hc : c.IsTranslate g c') :
    pairing p R κ c' = pairing p R κ c * ω g := by
  obtain ⟨a, ha⟩ := h.2.2.1
  have hg := (ha g (a g)).mpr rfl
  have hz : R.HasAb c (ab p R c) := Classical.epsilon_spec (h.2.1 c).exists
  unfold pairing
  rw [ab_eq p R h (h.2.2.2.2 c c' g _ _ hc hz hg), ← hw g (a g) hg]
  unfold TorusResolution.evaluate
  rw [map_mul, map_mul]
  rfl

/-- The product of the local signs and the endoscopic character. -/
def weight (κ : R.K) (c : Space p) : ℂ :=
  ((sign p c).val : ℂ) * (pairing p R κ c : ℂ)

theorem norm_weight (κ : R.K) (c : Space p) : ‖weight p R κ c‖ = 1 := by
  unfold weight
  rcases Int.units_eq_one_or (sign p c) with h | h <;> simp [h]

def integrand (κ : R.K) (f : Test G) (c : Space p) : ℂ :=
  weight p R κ c * f (endpoint p c)

theorem norm_integrand (κ : R.K) (f : Test G) (c : Space p) :
    ‖integrand p R κ f c‖ = ‖f (endpoint p c)‖ := by
  rw [integrand, norm_mul, norm_weight, one_mul]

variable (dx : Volume p)

/-- First integral in Labesse (2004), V.2, p. 524. -/
def orbital (κ : R.K) (f : Test G) : ℂ :=
  letI := dx.topology
  letI := borel (Space p)
  ∫ c, integrand p R κ f c ∂dx.measure

def Good (κ : R.K) (f : Test G) : Prop :=
  letI := dx.topology
  letI := borel (Space p)
  Continuous (integrand p R κ f) ∧ HasCompactSupport (integrand p R κ f) ∧
    Integrable (integrand p R κ f) dx.measure

/-- Properness also after adjoining the fixed split centre, needed for `f⁰`. -/
def Geometry (dx : Volume p) : Prop :=
  letI := dx.topology
  IsProperMap (endpoint p) ∧
    IsProperMap (fun t : positiveTwistedCentre θ × Space p => t.1.val * endpoint p t.2) ∧
    IsLocallyConstant (sign p)

/-- Once support has been controlled on the coset space, the weight
preserves continuity and compact support and gives absolute integrability. -/
theorem good_of_pullback (κ : R.K) (f : Test G) (h : dx.Regular) (hg : Geometry p dx) :
    letI := dx.topology
    Continuous (pairing p R κ) → Continuous (f ∘ endpoint p) →
    HasCompactSupport (f ∘ endpoint p) → Good p R dx κ f := by
  let := dx.topology
  let := borel (Space p)
  let : BorelSpace (Space p) := ⟨rfl⟩
  have : T2Space (Space p) := h.1
  have : IsFiniteMeasureOnCompacts dx.measure := h.2.2.2.2.1
  intro hk hf hs
  have hw : Continuous (weight p R κ) :=
    (hg.2.2.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul (continuous_subtype_val.comp hk)
  have hc : Continuous (integrand p R κ f) := hw.mul hf
  have ht : HasCompactSupport (integrand p R κ f) :=
    HasCompactSupport.mul_left (f := weight p R κ) hs
  exact ⟨hc, ht, hc.integrable_of_hasCompactSupport ht⟩

end Kappa

open Kappa

/-- Geometry and convergence for the two tests used in V.2. -/
def KappaOrbitalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (dx : Volume p), IsCosetTamagawa dx →
      Geometry p dx ∧
      ∀ (R : Resolution p) (κ : R.K),
        (letI := dx.topology
         Continuous (pairing p R κ)) ∧
        ∀ (f : Test G), IsTest hG f → Good p R dx κ f ∧
          ∀ dz : Measure (positiveTwistedCentre θ), IsTwistedHaar hG θ dz →
            Good p R dx κ (fixedAverage dz f)

end Langlands.Stabilization.TwistedElliptic
