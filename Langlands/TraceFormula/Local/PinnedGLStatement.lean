import Langlands.TraceFormula.Local.PinnedGL

/-! # The pinned twist of `GL₂` over a nonarchimedean local field

A nontrivial example of the twisted equisingular weighted orbital integral: the pinned
outer automorphism of `GL₂(F)`, its twisted conjugation and twisted centralizer at the
origin, and the density of `equisingularJ` at the origin. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.TraceFormula.Local.PinnedGL

attribute [local instance] locallyOfFiniteType isAffine

universe u v w

/-- The pinned twist of `GL₂(F)` over a nonarchimedean local field `F` and its twisted
centralizer at the origin.

1. On rational points the twist is `g ↦ J ᵗg⁻¹ J⁻¹`.
2. It preserves the standard pinning: upper triangular matrices, diagonal matrices, and
   each unipotent `[[1, b], [0, 1]]`.
3. Twisted conjugation of the origin is `x⁻¹ θ(x) = det(x)⁻¹ · 1`, so the twisted class of
   the origin consists of central points.
4. The twisted centralizer of the origin is the symplectic group of `J`,
   `{x | x J ᵗx = J}`, which is `SL₂(F)`.
5. For parabolic height data whose chart sends the origin to `1`, every model of the full
   twisted centralizer of the origin, every equisingularity witness, every Haar measure on
   the height space and every character `ω` trivial on the neutral centralizer, the
   density of `equisingularJ` at the coset of `x` is `ω(x) f(det(x)⁻¹ · 1) v(x)`. -/
def PinnedGLStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
  (∀ x : rationalPoints (group F),
    points F (rationalPoints.map (twist F).hom x) =
      J F * GeneralLinear.matrixContragredient (Fin 2) F (points F x) * (J F)⁻¹) ∧
  (∀ x : rationalPoints (group F), ((points F x : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) →
    (points F (rationalPoints.map (twist F).hom x) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) ∧
  (∀ x : rationalPoints (group F), ((points F x : Matrix (Fin 2) (Fin 2) F) 0 1 = 0) →
    ((points F x : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) →
    (points F (rationalPoints.map (twist F).hom x) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧
    (points F (rationalPoints.map (twist F).hom x) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) ∧
  (∀ b : F, rationalPoints.map (twist F).hom ((points F).symm (upper F b)) =
    (points F).symm (upper F b)) ∧
  (∀ x : rationalPoints (group F),
    (rationalTwist (twist F)).conj x 1 =
      centralPoint F (Matrix.GeneralLinearGroup.det (points F x))⁻¹) ∧
  (∀ x : rationalPoints (group F), x ∈ (rationalTwist (twist F)).centralizer 1 ↔
    (points F x : Matrix (Fin 2) (Fin 2) F) * (J F : Matrix (Fin 2) (Fin 2) F) *
      (points F x : Matrix (Fin 2) (Fin 2) F).transpose = (J F : Matrix (Fin 2) (Fin 2) F)) ∧
  (∀ x : rationalPoints (group F), x ∈ (rationalTwist (twist F)).centralizer 1 ↔
    (points F x : Matrix (Fin 2) (Fin 2) F).det = 1) ∧
  ∀ {I : Type v} [Finite I] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (D : ParabolicHeights (twist F) (twist F) I V), D.point 1 = 1 →
    ∀ (C : PointCentralizer (twist F) (D.point 1)) (hs : D.EquisingularAt C)
      (dV : Measure V) [dV.IsAddHaarMeasure]
      (ω : rationalPoints (group F) →* ℂˣ), neutralPoints C.i ≤ ω.ker →
      ∀ (f : rationalPoints (group F) → ℂ) (x : rationalPoints (group F)),
        D.centralizerDensity dV C hs ω f (Quotient.mk _ x) =
          (ω x : ℂ) * f (centralPoint F (Matrix.GeneralLinearGroup.det (points F x))⁻¹) *
            (D.centralizerWeight dV C hs (Quotient.mk _ x) : ℂ)

end Langlands.TraceFormula.Local.PinnedGL
