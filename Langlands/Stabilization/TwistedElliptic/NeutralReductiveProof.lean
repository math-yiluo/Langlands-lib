import Langlands.GroupScheme.FixedNeutralReductive
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison

/-! # Reductivity of the neutral twisted centralizer -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer OrbitalSign Endoscopy.SimultaneousTransfer

universe u

set_option maxHeartbeats 1200000 in
/-- For a quasi-semisimple point, descend reductivity of the identity component from
the fixed group of the automorphism preserving the geometric maximal torus. -/
theorem neutralReductive : NeutralReductiveStatement.{u} := by
  intro k _ _ H hH a y hy
  obtain ⟨B, T, b, t, hBT, _, ht⟩ := hy
  let f := toAlgebraicClosure k
  let bc := GroupScheme.baseChange f
  let C := full hH a y
  have hG := hH.baseChange_fieldPoint f
  have : IsAffineHom (bc.obj H).X.hom := hG.isAffineHom
  have : Smooth (bc.obj H).X.hom := hG.smooth
  have : IsAffineHom (bc.obj C.group).X.hom := IsClosedSubgroup.isAffineHom (C.closed.baseChange f)
  have : Smooth (bc.obj C.group).X.hom := by
    dsimp [bc, C]
    infer_instance
  have hfix := fixedNeutralReductive hG t hBT.2.1 (bc.mapIso (adjointAt a y)) ht (bc.map C.hom)
    (full_represents_baseChange hH a y (AlgebraicClosure k))
  apply IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure k)
  exact IsConnectedReductive.of_iso (IdentityComponent.baseChangeIso C.group
    (algebraMap k (AlgebraicClosure k))) hfix

end Langlands.Stabilization.TwistedElliptic
