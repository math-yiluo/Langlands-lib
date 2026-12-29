import Langlands.Stabilization.TwistedElliptic.TraceDensityRegular
import Langlands.Stabilization.TwistedElliptic.AdelicTransport
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-! # Matrix charts from regular parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup
  chartLieKernelCommGroup chartLieKernelModule kernelAddCommMonoid

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {n d : ℕ}

private def tautological (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    Lie.AffinePoints G (AffineCoordinateRing F G.X) :=
  (affineSchemePointEquiv F G.X (AffineCoordinateRing F G.X)).symm
    (AlgPoint.ofAlgHom (AlgHom.id F _))

/-- The coefficient functions in the coordinate algebra with the same
evaluation convention as `RegularParameters.strict`. -/
def entry (ρ : MatrixRepresentation G (Fin n)) (i j : Fin n) : AffineCoordinateRing F G.X :=
  (ρ.affineMatrix (CommAlgCat.of F (AffineCoordinateRing F G.X)) (tautological G)).val i j

theorem evaluation_entry (ρ : MatrixRepresentation G (Fin n)) {A : Type u} [CommRing A] [Algebra F A]
    (x : Lie.AffinePoints G A) (i j : Fin n) :
    G.affinePointEvaluation (CommAlgCat.of F A) x (entry ρ i j) =
      (ρ.affineMatrix (CommAlgCat.of F A) x).val i j := by
  let u := (affineSchemePointEquiv F G.X A x).toAlgHom
  have hu : Lie.affineMap G u (tautological G) = x := by
    apply G.affinePointEvaluation_injective (CommAlgCat.of F A)
    funext a
    change G.affinePointEvaluation (CommAlgCat.of F A) (Lie.affineMap G u (tautological G)) a =
      G.affinePointEvaluation _ x a
    rw [affinePointEvaluation_affineMap]
    have he : G.affinePointEvaluation (CommAlgCat.of F (AffineCoordinateRing F G.X))
        (tautological G) a = a := by
      rw [← G.affineSchemePointEquiv_evaluation]
      unfold tautological
      erw [Equiv.apply_symm_apply]
      rfl
    rw [he]
    exact G.affineSchemePointEquiv_evaluation _ x a
  have h := ρ.affineMatrix_naturality (CommAlgCat.ofHom u) (tautological G)
  change ρ.affineMatrix _ (Lie.affineMap G u (tautological G)) = _ at h
  rw [hu] at h
  rw [h, ← G.affineSchemePointEquiv_evaluation]
  rfl

namespace RegularParameters

variable [IsAffineHom G.X.hom] {K : Type u} [NontriviallyNormedField K] [Algebra F K]
  (c : RegularParameters G K d) (ρ : MatrixRepresentation G (Fin n))

theorem strict_matrix (i j : Fin n) :
    ∃ L : (Fin d → K) →L[K] K,
      HasStrictFDerivAt (fun v => (ρ.affineMatrix (CommAlgCat.of F K) (c.param v)).val i j) L 0 ∧
      ∀ v, L v = ρ.kernelDifferential K (c.tangent v) i j := by
  obtain ⟨L, hL, hd⟩ := c.strict (entry ρ i j)
  refine ⟨L, ?_, fun v => ?_⟩
  · have he : familyValue G c.param (entry ρ i j) =
        fun v => (ρ.affineMatrix (CommAlgCat.of F K) (c.param v)).val i j :=
      funext fun v => evaluation_entry ρ (c.param v) i j
    rw [← he]
    exact hL
  · rw [hd, evaluation_entry]
    rfl

variable {B : Type v} [Group B] [TopologicalSpace B] {S : Subgroup B}
  (e : Lie.AffinePoints G K ≃ₜ* S) (M : B → Matrix (Fin n) (Fin n) K)
  (he : ∀ x, M (e x).val = (ρ.affineMatrix (CommAlgCat.of F K) x).val)

/-- Transport regular parameters through an identification with the
subgroup on which the matrix map is evaluated. -/
def chartOf (he : ∀ x, M (e x).val = (ρ.affineMatrix (CommAlgCat.of F K) x).val) :
    Chart S M d where
  param v := e (c.param v)
  origin := by rw [c.origin, map_one]
  radius := c.radius
  positive := c.positive
  chart := e.toHomeomorph.isOpenEmbedding.comp c.chart
  deriv i j := (c.strict_matrix ρ i j).choose
  strict i j := by
    simp_rw [he]
    exact (c.strict_matrix ρ i j).choose_spec.1

theorem chartOf_tangent (i : Fin d) :
    (c.chartOf ρ e M he).tangent i = ρ.kernelDifferential K (c.tangent (Pi.single i 1)) := by
  ext a b
  exact (c.strict_matrix ρ a b).choose_spec.2 _

end RegularParameters

end Langlands.Stabilization.TwistedElliptic.TraceDensity
