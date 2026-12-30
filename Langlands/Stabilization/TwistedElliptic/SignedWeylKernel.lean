import Langlands.Stabilization.TwistedElliptic.CentralWeylReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylInclusion
import Langlands.Stabilization.TwistedElliptic.StableCorootTorus
import Langlands.GroupScheme.Derived.CenterReduction
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange

/-! # Detecting the ambient action on the fixed cover torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace EndoscopicTorus

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- The fixed torus upstairs mapped into the geometric ambient torus. -/
abbrev fixedMap : GeometricRoot.geometric T.Usc ⟶ GeometricRoot.geometric T.R.T :=
  geomTorusMap T.j ≫ geomTorusMap T.R.r

/-- The composite of the fixed cover torus with the map to the ambient group. -/
abbrev fixedInclusion : (GeometricRoot.geometric T.Usc).toGrp ⟶ overClosure L.group :=
  CommGroupScheme.groupHom T.fixedMap ≫ T.geomT

variable [NumberField F]

/-- The fixed cover torus has centralizer exactly the chosen ambient torus.
The double centralizer of the cover torus contains the fixed centre and the
cover torus, so it contains the full fixed group by generation. -/
theorem fixed_cover_centralizer :
    (SubgroupFunctor.range (T.j ≫ T.R.r ≫ T.R.t)).centralizer =
      SubgroupFunctor.range T.R.t := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  let f := T.j ≫ T.R.r ≫ T.R.t
  obtain ⟨C, c, hc, hcc⟩ := fieldCentralizerRepresentability F T.Usc L.group
    T.torusUsc.isConnectedReductive_of_fieldSplitting.isAffineHom f
  have hC : SubgroupFunctor.range c = (SubgroupFunctor.range f).centralizer :=
    hc.2.trans (torusCentralizer_eq_centralizer_range f)
  obtain ⟨D, d, hd, hr⟩ := (hasClosedRepresentative_normalizer_centralizer_range c hcc).2
  have hD : SubgroupFunctor.range d = (SubgroupFunctor.range f).centralizer.centralizer := by
    rw [hr.2, hC]
  have ht : SubgroupFunctor.range T.R.t = (SubgroupFunctor.range T.i).centralizer := by
    rw [← T.toral]
    exact T.R.centralizes
  rw [ht]
  refine le_antisymm (SubgroupFunctor.le_centralizer_iff.mpr ?_) ?_
  · rw [← hD]
    apply T.fixed_le_of_generation fixedTorusGeneration d hd
    · rw [hD, twistedCenter]
      exact le_trans (fun _ _ hx => hx.1) (SubgroupFunctor.center_le_centralizer _)
    · rw [hD]
      exact SubgroupFunctor.le_doubleCentralizer _
  · intro U x hx V a y hy
    exact hx V a y (T.fixedCover_le V hy)

/-- Two geometric points conjugating the cover torus in the same way differ
by a point of the ambient torus. -/
theorem quotient_mem_torus {n m : rationalPoints (overClosure L.group)}
    (h : T.fixedInclusion ≫ ((overClosure L.group).innerIso n).hom =
      T.fixedInclusion ≫ ((overClosure L.group).innerIso m).hom) :
    geomEquiv L.group (m⁻¹ * n) ∈ T.incl.range := by
  have he := congrArg (fun A : SubgroupFunctor L.group => A.baseChange (toAlgebraicClosure F))
    T.fixed_cover_centralizer
  rw [SubgroupFunctor.centralizer_baseChange, SubgroupFunctor.range_baseChange,
    SubgroupFunctor.range_baseChange, Functor.map_comp, Functor.map_comp,
    ← Category.assoc] at he
  change (SubgroupFunctor.range T.fixedInclusion).centralizer =
    SubgroupFunctor.range T.geomT at he
  apply (WeylPoints.mem_range_carrier_iff T.R.t _).mp
  rw [← he, ← torusCentralizer_eq_centralizer_range]
  apply centralizerPoints_le_torusCentralizer
  apply isNormalizingPoint_refl_iff.mpr
  rw [innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc, h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem carries_of_agreement {n m : rationalPoints (overClosure L.group)}
    {w : MulAut T.Target} (hm : T.Carries T (geomEquiv L.group m) w)
    (h : T.fixedInclusion ≫ ((overClosure L.group).innerIso n).hom =
      T.fixedInclusion ≫ ((overClosure L.group).innerIso m).hom) :
    T.Carries T (geomEquiv L.group n) w := by
  have ht := carries_refl_of_mem_range (T.quotient_mem_torus h)
  simpa only [map_mul, map_inv, mul_inv_cancel_left, show (MulEquiv.refl T.Target).trans w = w by ext; rfl] using ht.trans hm

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
