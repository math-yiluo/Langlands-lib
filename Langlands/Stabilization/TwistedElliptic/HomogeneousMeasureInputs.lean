import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasure
import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa

/-! # Inputs for the Tamagawa measure on the adelic homogeneous space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- In every connected enlargement, countably many orbits of the enlarged adelic group
exhaust the Galois-fixed geometric cosets. -/
def OrbitCountabilityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R),
      ∃ S : Set P.Rep, S.Countable ∧
        ∀ d : P.Fixed, ∃ x ∈ S, ∃ g : AdelicGroupPoints F P.H,
          d.val = Quotient.mk _ (x.val * extend P.H g)

/-- A topology and measure computed in one resolution and connected enlargement are
computed in every other one. -/
def EnlargementIndependenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R)
      (R' : TorusResolution (stableι hG θ p)) (P' : AdelicPair R')
      (dx : CosetMeasure (stableι hG θ p)), P.Measures dx → P'.Measures dx

/-- The resolution, the comparison of adelic cosets, the transported stabilizer measures,
the connected Tamagawa measures, countability of the orbits and independence of the
enlargement give the Tamagawa measure on the adelic homogeneous space. -/
def HomogeneousMeasureReductionStatement : Prop :=
  TorusResolutionStatement.{u} → AdelicCosetStatement.{u} → AdelicTransportStatement.{u} →
    ConnectedTamagawaStatement.{u} → OrbitCountabilityStatement.{u} →
    EnlargementIndependenceStatement.{u} → HomogeneousMeasureStatement.{u}

end Langlands.Stabilization.TwistedElliptic
