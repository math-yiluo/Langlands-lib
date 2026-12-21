import Langlands.Stabilization.TwistedElliptic.KappaOrbital

/-! # Poisson summation in a single elliptic stable class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

namespace Kappa

variable (p : EllipticPoint hG θ) (R : Resolution p)

/-- Global endoscopic characters with specified bracket on the actual adelic group. -/
abbrev Matching (ω : Character G) := {κ : R.K // R.Matches κ ω}

/-- Detect trivial restriction on ambient abelianized cohomology by testing
on the actual adelic points. -/
def Detects : Prop := ∀ κ : R.K, R.Matches κ 1 → κ ∈ R.K₁

variable {ω : Character G}

theorem twist_matches {κ : R.K} (hk : R.Matches κ ω) (χ : R.K₁) :
    R.Matches (κ * χ.val) ω := by
  intro g z hz
  change R.bracket κ z * χ.val (R.ambientToClasses z) = ω g
  rw [χ.property z, mul_one, hk g z hz]

theorem div_matches {κ ψ : R.K} (hk : R.Matches κ ω) (hl : R.Matches ψ ω) :
    R.Matches (ψ / κ) 1 := by
  intro g z hz
  change R.bracket ψ z / R.bracket κ z = 1
  rw [hl g z hz, hk g z hz, div_self']

/-- A base point identifies the entire fibre with the annihilator. -/
def matchEquiv (hd : Detects p R) (κ : Matching p R ω) :
    R.K₁ ≃ Matching p R ω where
  toFun χ := ⟨κ.val * χ.val, twist_matches p R κ.property χ⟩
  invFun ψ := ⟨ψ.val / κ.val, hd _ (div_matches p R κ.property ψ.property)⟩
  left_inv χ := by
    apply Subtype.ext
    change κ.val * χ.val / κ.val = χ.val
    rw [mul_comm, mul_div_cancel_right]
  right_inv ψ := by
    apply Subtype.ext
    change κ.val * (ψ.val / κ.val) = ψ.val
    rw [mul_comm, div_mul_cancel]

variable (dx : Volume p) (M : EllipticMeasures hG θ)

/-- The sum over the fibre, with the fixed-centre average. -/
def fourierTerm (ω : Character G) (f : Test G) (κ : Matching p R ω) : ℂ :=
  orbital p R dx κ.val (fixedAverage M.dz f)

def fourierSum (ω : Character G) (f : Test G) : ℂ :=
  ∑' κ : Matching p R ω, fourierTerm p R dx M ω f κ

theorem fourierSum_eq (hd : Detects p R) (κ : Matching p R ω) (f : Test G) :
    fourierSum p R dx M ω f =
      ∑' χ : R.K₁, orbital p R dx (κ.val * χ.val) (fixedAverage M.dz f) :=
  ((matchEquiv p R hd κ).tsum_eq (fourierTerm p R dx M ω f)).symm

/-- Keep the rational sign until the use of reciprocity in V.2.1. -/
def signedTerm (ω : Character G) (f : Test G) (q : EllipticPoint hG θ) : ℂ :=
  (M.tau q : ℂ) * ((OrbitalSign.value θ (adelicPoint q.val)).val : ℂ) *
    M.orbital q ω (fixedAverage M.dz f)

theorem signedTerm_eq (ω : Character G) (f : Test G) (q : EllipticPoint hG θ)
    (hu : ∃! e, OrbitalSign.HasSign θ (adelicPoint q.val) e)
    (h1 : OrbitalSign.HasSign θ (adelicPoint q.val) 1) :
    signedTerm M ω f q = (M.tau q : ℂ) * M.orbital q ω (fixedAverage M.dz f) := by
  simp [signedTerm, OrbitalSign.value_eq θ _ hu h1]

end Kappa

open Kappa

/-- Labesse (2001), Theorem 3.9, in the form applied in Labesse (2004), V.2,
including the vanishing assertion when there is no matching character. -/
def OrbitalPoissonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (R : Resolution p),
      Detects p R ∧
      ∀ (dx : Volume p), IsCosetTamagawa dx →
      ∀ (M : EllipticMeasures hG θ) (t : ℝ), IsCovolume M.dg t →
      ∀ (r : RationalKernel hG θ p.val → EllipticPoint hG θ),
      (∀ k, Represents hG θ p.val k (r k).val) →
      ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
        Summable (fourierTerm p R dx M ω f) ∧
        HasSum (fun k => signedTerm M ω f (r k))
          ((t : ℂ) / R.d * fourierSum p R dx M ω f)

end Langlands.Stabilization.TwistedElliptic
