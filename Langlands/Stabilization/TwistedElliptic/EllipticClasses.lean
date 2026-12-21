import Langlands.Stabilization.TwistedElliptic.StableIndex
import Langlands.Stabilization.TwistedElliptic.EllipticIndex

/-! # Rational elliptic classes inside a stable class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer

universe u

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (θ : G ≅ G)

/-- Rational points of the elliptic locus in the chart at a rational origin. -/
abbrev EllipticPoint := {p : rationalPoints G // IsElliptic hG θ p}

/-- A set of representatives of elliptic rational conjugacy classes, `Γᵉ`. -/
def IsGamma (Γ : Set (EllipticPoint hG θ)) : Prop :=
  ∀ p : EllipticPoint hG θ, ∃! q : Γ, (rationalTwist θ).IsConjugate ⊤ p.val q.val.val

/-- A set of representatives of elliptic stable conjugacy classes, `Σᵉ`. -/
def IsSigma (S : Set (EllipticPoint hG θ)) : Prop :=
  ∀ p : EllipticPoint hG θ, ∃! q : S, StablyConjugate hG θ p.val q.val.val

/-- `D(I_p,G;F)`, the kernel of the map to ambient nonabelian cohomology. -/
abbrev RationalKernel (p : rationalPoints G) := GaloisH1.Kernel (stableι hG θ p)

/-- The class of `x σ(x)⁻¹` viewed in the stable centralizer. -/
def HasInvariant (p : rationalPoints G) (x : Geom G) (k : RationalKernel hG θ p) : Prop :=
  ∃ z : GaloisZ1 (stable hG θ p), k.val = Quotient.mk _ z ∧
    ∀ σ : Gal F, GaloisH1.onPoints (stableι hG θ p) (z.val.val σ) =
      TwistedConjugacy.boundary (Gal F) x σ

/-- The endpoint may be taken to be the specified rational representative itself. -/
def Represents (p : rationalPoints G) (k : RationalKernel hG θ p) (q : rationalPoints G) : Prop :=
  ∃ x : Geom G, endpoint θ p x = geometricPoint q ∧ HasInvariant hG θ p x k

/-- The index set of the first regrouped expansion on p. 525. -/
abbrev GroupedClasses (S : Set (EllipticPoint hG θ)) :=
  Σ p : S, RationalKernel hG θ p.val.val

/-- The rational class map, specified on the entire cohomology kernel. -/
def IsClassMap {S Γ : Set (EllipticPoint hG θ)} (r : GroupedClasses hG θ S → Γ) : Prop :=
  ∀ z q, r z = q ↔ Represents hG θ z.1.val.val z.2 q.val.val

/-- The multiplicity `j(q)` in the passage from rational to stable classes in V.2.1. -/
def EllipticClassesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    (∀ p q : rationalPoints G, IsElliptic hG θ p → StablyConjugate hG θ p q →
      IsElliptic hG θ q) ∧
    (∃ Γ, IsGamma hG θ Γ) ∧ (∃ S, IsSigma hG θ S) ∧
    ∀ Γ S : Set (EllipticPoint hG θ), IsGamma hG θ Γ → IsSigma hG θ S →
      ∃ r : GroupedClasses hG θ S → Γ, IsClassMap hG θ r ∧
        ∀ q : Γ, Nonempty ({z // r z = q} ≃ IndexKernel hG θ q.val.val)

end Langlands.Stabilization.TwistedElliptic
