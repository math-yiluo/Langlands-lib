import Langlands.Stabilization.TwistedElliptic.FixedWeyl
import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleReduction
import Langlands.Stabilization.TwistedElliptic.DerivedCoverMaximalTorusComapProof
import Langlands.Stabilization.TwistedElliptic.TorusTransferRegular
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Lifting representatives on a quasi-split subgroup to the derived cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
/-- A central factor in the fixed subgroup can be absorbed in the ambient torus. -/
theorem weylLiftOfFixed : WeylLiftOfFixedStatement.{u} := by
  intro h F _ _ L S hS
  obtain ⟨H, j, hH, -, hj, T, t, ht, htj, hw⟩ := h S hS
  obtain ⟨D, C, d, π, hp⟩ := simplyConnectedDerivedCoverExistence F H hH.isConnectedReductive
  have hsc := hp.isSimplyConnectedCover.isSimplyConnected
  have hπ := hp.isSimplyConnectedCover.isCentralIsogeny
  have hqs := centralIsogenyQuasiSplitLift F C D π hπ
    hsc.isSemisimple.isConnectedReductive (TorusTransfer.isQuasiSplit_derived hH hp.isDerivedSubgroup)
  obtain ⟨U, i, hi, hpre⟩ := derivedCoverMaximalTorusComap F H D C d π hp T t ht
  let p := (π ≫ d) ≫ j
  refine ⟨C, onPoints p, hsc, hqs, onPoints_smul p, ?_, U, i, hi, ?_, ?_⟩
  · intro g
    rw [InnerFormTransport.geomAut_apply]
    change onPoints L.twist.hom (onPoints p g) = _
    rw [← StableIndexCount.onPoints_comp, show p ≫ L.twist.hom = p by
      unfold p
      rw [Category.assoc, hj]]
  · intro g
    rw [show onPoints p g = _ from StableIndexCount.onPoints_comp (π ≫ d) j g, htj]
    change onPoints (π ≫ d) g ∈ (SubgroupFunctor.range t).carrier _ ↔
      g ∈ (SubgroupFunctor.range i).carrier _
    rw [hpre]
    rfl
  · intro r hr
    obtain ⟨y, hy⟩ := hw r hr
    obtain ⟨z, e, hz, he⟩ := hH.isConnectedReductive.exists_central_mul_derived
      hp.isDerivedSubgroup (AlgebraicClosure F) y
    have := hπ.isFinite
    have := hπ.surjective
    obtain ⟨v, rfl⟩ := affinePointsTarget_surjective_of_isAlgClosed (AlgebraicClosure F) π e
    have hle : center H ≤ SubgroupFunctor.range t := by
      rw [← maximalTorusCentralizer F H hH.isConnectedReductive T t ht]
      intro U g hg V a b
      exact hg V a (b ≫ t.hom.hom)
    obtain ⟨b, hb⟩ := (htj z).mpr (show z ∈ (SubgroupFunctor.range t).carrier _ from hle _ hz)
    change y = z * onPoints d (onPoints π v) at he
    refine ⟨v, ?_⟩
    have hh := hy.incl_mul b⁻¹
    rw [map_inv, hb, he, map_mul, inv_mul_cancel_left,
      ← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp] at hh
    exact hh

end Langlands.Stabilization.TwistedElliptic
