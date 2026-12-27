import Langlands.Stabilization.TwistedElliptic.TransporterInputs
import Langlands.Stabilization.TwistedElliptic.CriterionStableLift
import Langlands.Endoscopy.Rigid.DerivedCentreStructure

/-! # Point calculations for the two simply connected covers -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

/-- The inverse image of the enlarged maximal torus on the stable
cover consists of points of the stable covering torus. -/
theorem enlargementStablePreimage : EnlargementStablePreimageStatement.{u} := by
  intro F _ _ L q M R P g hg
  obtain ⟨t, ht⟩ := hg
  change t ≫ P.t.hom.hom = g ≫ P.stableCover.hom.hom at ht
  have ht' : t ∈ ((SubgroupFunctor.range P.i).comap P.t).carrier _ := by
    change t ≫ P.t.hom.hom ∈ (SubgroupFunctor.range P.i).carrier _
    rw [ht]
    exact P.stableCover_mem g
  rw [← P.intersection] at ht'
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp ht'
  apply P.mem_torus_of_stable_lift (s := s)
  rw [Enlargement.stableTorus, Grp.comp_hom_hom, ← Category.assoc, ht, mul_inv_cancel]
  exact Subgroup.one_mem _

/-- Over the algebraic closure, the derived cover and the centre
generate the quasi-split group. -/
theorem geometricCoverFactorization : GeometricCoverFactorizationStatement.{u} := by
  intro F _ _ L q M R g
  obtain ⟨z, e, hz, he⟩ := L.quasiSplit.isConnectedReductive.exists_central_mul_derived
    R.coverG.isDerivedSubgroup (AlgebraicClosure F) g
  have hπ := R.coverG.isSimplyConnectedCover.isCentralIsogeny
  have := hπ.isFinite
  have := hπ.surjective
  obtain ⟨u, rfl⟩ := affinePointsTarget_surjective_of_isAlgClosed (AlgebraicClosure F) R.πG e
  refine ⟨u, z, hz, ?_⟩
  rw [he, (commute_of_mem_center hz _).eq]
  exact congrArg (· * z) (Category.assoc u R.πG.hom.hom R.dG.hom.hom)

end Langlands.Stabilization.TwistedElliptic
