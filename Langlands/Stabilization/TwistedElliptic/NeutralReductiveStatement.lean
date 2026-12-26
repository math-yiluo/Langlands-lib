import Langlands.Stabilization.TwistedElliptic.OrbitalSign

/-! # Statement: the neutral twisted centralizer of a quasi-semisimple point is reductive -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- **Steinberg's theorem on fixed points of quasi-semisimple automorphisms** (Kottwitz–Shelstad,
*Foundations of twisted endoscopy* (1999), Theorem 1.1.A(1), printed p. 13, attributed there to
Steinberg, *Endomorphisms of linear algebraic groups* (1968), §§8–9). Let `K` be a field of
characteristic zero, `H` a connected reductive group over `K`, `a` an automorphism of `H` and
`y ∈ H(K)` such that the automorphism `Int(y) ∘ a` preserves a Borel pair after extension to an
algebraic closure. Then the identity component of the fixed-point group of `Int(y) ∘ a` is
connected reductive. -/
def NeutralReductiveStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {H : GroupScheme (Spec (CommRingCat.of K))}
    (hH : IsConnectedReductive H) (a : H ≅ H) (y : rationalPoints H),
    IsQuasiSemisimple a y → IsConnectedReductive (OrbitalSign.neutral a y hH)

end Langlands.Stabilization.TwistedElliptic
