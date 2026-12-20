import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinning

/-! # Inner forms of twisted spaces in rational charts

Labesse III.2. The group isomorphism over the algebraic closure and the
image of the chart origin determine the twisted-space isomorphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy

universe u

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The group after base change to the algebraic closure. -/
abbrev overClosure (G : GroupScheme (Spec (CommRingCat.of F))) :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).obj G

/-- The identification between the two descriptions of geometric points. -/
def geomEquiv (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints (overClosure G) ≃* Geom G :=
  GaloisPointComparison.baseChangeCoeffEquiv F (AlgebraicClosure F) G

/-- A geometric group-scheme isomorphism in coefficient coordinates. -/
def geomIso (e : overClosure G ≅ overClosure H) : Geom G ≃* Geom H :=
  (geomEquiv G).symm.trans ((rationalPoints.mapEquiv e).trans (geomEquiv H))

/-- Extension of the twisting automorphism to the geometric points. -/
def geomAut (θ : G ≅ G) : Geom G ≃* Geom G :=
  geomIso ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)

/-- The geometric twisted chart, with both group actions. -/
def geomChart (θ : G ≅ G) : TwistedSpace (Geom G) (Geom G) :=
  TwistedSpace.ofAut (geomAut θ)

/-- A geometric point of the scheme centre. -/
def IsCentralPoint (z : Geom G) : Prop :=
  z ∈ (center G).carrier ((algSpec (CommRingCat.of F)).obj
    (Opposite.op (CommAlgCat.of F (AlgebraicClosure F))))

/-- Inhomogeneous coboundary of a group-valued 1-cochain. -/
def defect (a : Gal F → Geom G) (σ τ : Gal F) : Geom G :=
  a σ * (σ • a τ) * (a (σ * τ))⁻¹

/-- A quasi-split twisted space, with the automorphism preserving an
`F`-splitting as a pinned automorphism over the algebraic closure. -/
structure QuasiSplitChart (F : Type u) [Field F] where
  group : GroupScheme (Spec (CommRingCat.of F))
  quasiSplit : IsQuasiSplit group
  twist : group ≅ group
  preservesSplitting :
    letI := quasiSplit.isConnectedReductive.isAffineHom
    ∃ d : GaloisCompatiblePinningData F (AlgebraicClosure F) group,
      ∃ e : d.pinning.Iso d.pinning,
        e.groupIso = (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso twist

/-- The isomorphism of twisted spaces in coordinates, given the group
isomorphism and the image of the rational origin. -/
def chartMap (e : overClosure G ≅ overClosure H) (r : Geom H) (p : Geom G) : Geom H :=
  geomIso e p * r

/-- Labesse III.2, with `groupIso` directed from the given group to the
quasi-split one. `u` need only be a cochain, with central defect. -/
structure TwistedInnerForm (θ : G ≅ G) (L : QuasiSplitChart F) where
  groupIso : overClosure G ≅ overClosure L.group
  origin : Geom L.group
  compatible :
    let b := GroupScheme.baseChange (toAlgebraicClosure F)
    b.mapIso θ ≪≫ groupIso =
      groupIso ≪≫ b.mapIso L.twist ≪≫ (overClosure L.group).innerIso
        ((geomEquiv L.group).symm origin)
  u : Gal F → Geom L.group
  z : Gal F → Geom L.group
  u_cont : IsLocallyConstant u
  z_cont : IsLocallyConstant z
  z_central : ∀ σ, IsCentralPoint (z σ)
  defect_central : ∀ σ τ, IsCentralPoint (defect u σ τ)
  defect_eq : ∀ σ τ, defect z σ τ = defect u σ τ * (geomAut L.twist (defect u σ τ))⁻¹
  group_descent : ∀ (σ : Gal F) (g : Geom G),
    geomIso groupIso (σ • g) = u σ * (σ • geomIso groupIso g) * (u σ)⁻¹
  space_descent : ∀ (σ : Gal F) (p : Geom G),
    chartMap groupIso origin (σ • p) =
      (z σ)⁻¹ * (geomChart L.twist).conj (u σ)⁻¹ (σ • chartMap groupIso origin p)

namespace TwistedInnerForm

variable {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)

/-- The geometric isomorphism `φ` of twisted spaces on points. -/
def phi (p : Geom G) : Geom L.group := chartMap D.groupIso D.origin p

/-- The coordinate of `x φ(δ) x⁻¹`. -/
def translate (x : Geom L.group) (p : Geom G) : Geom L.group :=
  (geomChart L.twist).conj x⁻¹ (D.phi p)

/-- The cochain `x u_σ σ(x)⁻¹` of III.2.2. -/
def translatedCochain (x : Geom L.group) (σ : Gal F) : Geom L.group :=
  x * D.u σ * (σ • x)⁻¹

/-- The descent condition for the coordinate of an `L`-pair. -/
def Descent (q : Geom L.group) (a : Gal F → Geom L.group) : Prop :=
  ∀ σ : Gal F, σ • q = D.z σ * (geomChart L.twist).conj (a σ) q

end TwistedInnerForm

/-- Existence of the quasi-split twisted inner form (III.2.1) and
the rationality criterion (III.2.2). -/
def TwistedInnerFormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ θ : G ≅ G,
      (∃ L : QuasiSplitChart F, Nonempty (TwistedInnerForm θ L)) ∧
      ∀ (L : QuasiSplitChart F) (D : TwistedInnerForm θ L),
        Function.Bijective D.phi ∧
        (∀ g p, D.phi ((geomChart θ).left g p) =
          (geomChart L.twist).left (geomIso D.groupIso g) (D.phi p)) ∧
        (∀ p g, D.phi ((geomChart θ).right p g) =
          (geomChart L.twist).right (D.phi p) (geomIso D.groupIso g)) ∧
        ∀ (p : Geom G) (x : Geom L.group),
          (∃ r : rationalPoints G, geometricPoint r = p) ↔
            D.Descent (D.translate x p) (D.translatedCochain x)

end Langlands.Stabilization.TwistedElliptic
