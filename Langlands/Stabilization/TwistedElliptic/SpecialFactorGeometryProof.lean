import Langlands.Stabilization.TwistedElliptic.AlignedCommutatorsProof
import Langlands.Stabilization.TwistedElliptic.EnlargedCorrectionProof
import Langlands.Stabilization.TwistedElliptic.SpecialProductActions
import Langlands.Stabilization.TwistedElliptic.SpecialTorusDiscrepancy

/-! # Geometric comparison of special factorizations -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution GaloisH1 SpecialComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem specialFactorGeometry : SpecialFactorGeometryStatement.{u} := by
  intro F _ _ G _ θ L D X Y y hy
  rw [alignment_eq L y]
  intro A B φ hφ hX hY a b hab
  obtain ⟨U⟩ := geometric_maps hy A
  let J := U.tests L.quasiSplit.isConnectedReductive
  let f := onPoints Y.model.i A.k * y⁻¹
  have ht (u : Geom X.R.T.toGrp) : f * onPoints X.R.t u * f⁻¹ =
      onPoints Y.R.t (geomIso A.t u) := by
    rw [A.ambient, ← congrFun (alignment_eq L y) (onPoints X.R.t u)]
    unfold f
    group
  have hs (g : WidePoints X.R.CI) : J.covers.stable g ∈ (diagonal Y.R.CI).range ↔
      g ∈ (diagonal X.R.CI).range := wide_diagonal_iff U.covers.stable g
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  obtain ⟨C, z, hz, O, ⟨V⟩⟩ := exists_translation hab hy hX hY hx J rfl
  refine ⟨x, z * Y.P.constantPoint f, hx, hz, C, V.product, J.covers, V.k, V.p,
    V.specialProduct rfl hφ hs (wide_diagonal_iff U.covers.ambient), ?_⟩
  exact alignedCommutators enlargedCorrection A B φ hφ X.P.toAdelicPair J.covers (MulAut.conj f) ht V.k
    (torus_discrepancy V rfl ht hs)

end Langlands.Stabilization.TwistedElliptic
