import Langlands.Stabilization.TwistedElliptic.KappaOrbital

/-! # The parts of the κ-orbital geometry and their reduction

`KappaOrbitalStatement` asks for three geometric facts about the endpoint map on
an adelic coset space (`Kappa.Geometry`), the continuity of the endoscopic
pairing, and convergence (`Kappa.Good`) for a test function `f` and for its
average `fixedAverage dz f` over the fixed split centre. This file states the
three geometric facts and the continuity of the pairing separately, each under
exactly the hypotheses of `KappaOrbitalStatement`, and states the reduction:
together with `HomogeneousMeasureStatement` they imply `KappaOrbitalStatement`.
The file states these propositions and proves none of them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- The endpoint map `c ↦ endpoint p c` from the adelic coset space to `G(𝔸)`
is proper for the computed topology: the first component of `Kappa.Geometry`. -/
def KappaEndpointProperStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (dx : Kappa.Volume p), IsCosetTamagawa dx →
      letI := dx.topology
      IsProperMap (Kappa.endpoint p)

/-- The map `(z, c) ↦ z * endpoint p c` from the product of the positive
θ-fixed split centre with the adelic coset space to `G(𝔸)` is proper: the
second component of `Kappa.Geometry`. -/
def KappaCentreProperStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (dx : Kappa.Volume p), IsCosetTamagawa dx →
      letI := dx.topology
      IsProperMap (fun t : positiveTwistedCentre θ × Kappa.Space p => t.1.val * Kappa.endpoint p t.2)

/-- The product of local signs at the endpoint is locally constant on the
adelic coset space: the third component of `Kappa.Geometry`. -/
def KappaSignStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (dx : Kappa.Volume p), IsCosetTamagawa dx →
      letI := dx.topology
      IsLocallyConstant (Kappa.sign p)

/-- For every torus resolution and every endoscopic character `κ`, the pairing
of `κ` with the abelianized adelic coset is continuous on the adelic coset
space. -/
def KappaPairingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (dx : Kappa.Volume p), IsCosetTamagawa dx →
      ∀ (R : Kappa.Resolution p) (κ : R.K),
        letI := dx.topology
        Continuous (Kappa.pairing p R κ)

/-- The regularity of the computed coset measures, the three geometric
components of `Kappa.Geometry` and the continuity of the pairing imply
`KappaOrbitalStatement`; what remains is convergence of the κ-orbital integrals
of a test function and of its average over the fixed split centre. -/
def KappaOrbitalReductionStatement : Prop :=
  HomogeneousMeasureStatement.{u} → KappaEndpointProperStatement.{u} →
    KappaCentreProperStatement.{u} → KappaSignStatement.{u} → KappaPairingStatement.{u} →
    KappaOrbitalStatement.{u}

end Langlands.Stabilization.TwistedElliptic
