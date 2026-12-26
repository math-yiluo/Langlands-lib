import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps
import Langlands.GroupScheme.RelativeCentralMultiplicativeTypeQuotient
import Langlands.GroupScheme.Torus.RelativeQuotient
import Langlands.GroupScheme.Torus.NormalSubgroupMaximalProof
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeReductive

/-! # Quotients of tori by closed subgroups over a field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The fppf quotient of a torus over a field by a closed subgroup exists and is
a torus. -/
theorem torusClosedQuotient : TorusClosedQuotientStatement.{u} := by
  intro k _ T hT N hN
  obtain ⟨C, j, hj, hjc⟩ := hN
  have hC : RelativeMultiplicativeType.IsMultiplicativeType C :=
    NormalSubgroupMaximalTorus.isRelativeMultiplicativeType_of_isClosedSubgroup hT j hjc
  have hTrel : RelativeTorus.IsTorus T.toGrp := hT.isRelativeTorus
  have hcentral : IsCentral j := by
    intro U x V a y
    change _ * _ = _ * _
    exact mul_comm _ _
  obtain ⟨Q, q, hQ, hq⟩ := relativeCentralMultiplicativeTypeQuotient
    (Spec (CommRingCat.of k)) T.toGrp hTrel.smooth hTrel.isAffineHom
    (fun s => (hTrel.isReductive.geometricFiber s).connectedSpace) C j hjc hcentral hC
  have : IsAffineHom Q.X.hom := hQ
  have : Flat q.hom.hom.left := hq.1
  have : Surjective q.hom.hom.left := hq.2.1
  have : LocallyOfFinitePresentation q.hom.hom.left := hq.2.2.1
  have hV : IsTorus Q := hT.of_fppfHom q
  refine ⟨commGroupSchemeTargetOfFppfHom q, q, hV, ?_⟩
  rw [← hj.2]
  exact hq

end Langlands.Stabilization.TwistedElliptic
