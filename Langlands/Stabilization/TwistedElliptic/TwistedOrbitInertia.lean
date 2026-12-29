import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.GroupScheme.Lie.AffineCoordinates
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme
universe u

def TwistedOrbitInertiaStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F) (q : Geom L.group),
    Nonempty (L.PreservedPair q) →
    letI := L.quasiSplit.isConnectedReductive.isAffineHom
    ∃ (D : Set (AlgebraicClosure F)) (W : Set (Gal F)) (S : Set (Lie.coordinateAlgebra L.group)),
      D.Finite ∧ W ∈ 𝓝 1 ∧ S.Finite ∧
      ∀ σ ∈ W, ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra F E]
        (e : AlgebraicClosure F →ₐ[F] E) (τ : E ≃ₐ[F] E) (V : ValuationSubring E),
        (∀ k, τ (e k) = e (σ k)) →
        (∀ x : V, ∃ y : V, (y : E) = τ x - x ∧ y ∈ IsLocalRing.maximalIdeal V) →
        (∀ k ∈ D, e k ∈ V) → ∀ g : Lie.AffinePoints L.group E,
        let a := Lie.affineMap L.group e q
        let p := g⁻¹ * a * (g ≫ L.twist.hom.hom.hom)
        let c := g * (Lie.affineMap L.group τ.toAlgHom g)⁻¹
        (∀ s ∈ S, Lie.pointCoordinates L.group p s ∈ V) →
        c⁻¹ * a * (c ≫ L.twist.hom.hom.hom) = a →
        ∀ (y r : Geom L.group), (geomChart L.twist).conj y q = r →
          ∀ M : StableModel L r, let Y := Lie.affineMap L.group e y
          Y⁻¹ * c * Y ∈ (M.I.affinePointsTarget M.i (CommAlgCat.of F E)).range

end Langlands.Stabilization.TwistedElliptic
