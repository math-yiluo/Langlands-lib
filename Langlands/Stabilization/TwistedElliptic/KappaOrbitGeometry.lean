import Langlands.Stabilization.TwistedElliptic.KappaOrbitalParts

/-! # Geometry on the connected enlargement and the positive centre

The orbit conditions concern arbitrary rational quasi-semisimple points.
The reduction specializes them to the elliptic locus and includes the
properness assertion with the extra positive central coordinate.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- Properness of the descended endpoint for a quasi-semisimple point. -/
def AdelicEndpointProperStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (dx : CosetMeasure (stableι hG θ p)), IsCosetTamagawa dx →
    ∀ (e : AdelicCoset (stableι hG θ p) → AdelicGroupPoints F G),
      (∀ c, AdelicCoset.HasEndpoint c θ p (e c)) →
        letI := dx.topology
        IsProperMap e

/-- Constancy of the sign for endpoints presented on one orbit of the
connected enlargement. -/
def AdelicOrbitSignStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R), P.Comparison →
    ∀ (x : P.Rep) (g g' : AdelicGroupPoints F P.H)
      (c c' : AdelicCoset (stableι hG θ p)) (δ δ' : AdelicGroupPoints F G),
      P.Presents c (x.val * extend P.H g) → P.Presents c' (x.val * extend P.H g') →
      c.HasEndpoint θ p δ → c'.HasEndpoint θ p δ' →
      OrbitalSign.value θ δ = OrbitalSign.value θ δ'

/-- Continuity of character evaluation after pulling abelianization back
to the adelic points of the connected enlargement. -/
def AdelicOrbitPairingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)), R.Abelianization →
    ∀ (P : AdelicPair R), P.Comparison →
    ∀ (x : P.Rep) (κ : R.K) (b : AdelicGroupPoints F P.H → R.AdelicH0),
      (∀ g, ∃ c, P.Presents c (x.val * extend P.H g) ∧ R.HasAb c (b g)) →
      Continuous (fun g => R.evaluate κ (b g))

/-- Recover all four geometric conditions for the rational κ-orbital
integral, including joint properness after adjoining the fixed centre. -/
def KappaOrbitGeometryReductionStatement : Prop :=
  AdelicCosetStatement.{u} → AdelicAbelianizationStatement.{u} → HomogeneousMeasureStatement.{u} →
    AdelicEndpointProperStatement.{u} → AdelicOrbitSignStatement.{u} →
    AdelicOrbitPairingStatement.{u} →
    KappaEndpointProperStatement.{u} ∧ KappaCentreProperStatement.{u} ∧
      KappaSignStatement.{u} ∧ KappaPairingStatement.{u}

end Langlands.Stabilization.TwistedElliptic
