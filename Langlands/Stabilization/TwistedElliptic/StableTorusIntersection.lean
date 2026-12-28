import Langlands.Stabilization.TwistedElliptic.StableTorusCommutation
import Langlands.Stabilization.TwistedElliptic.StableModelResolution
import Langlands.Stabilization.TwistedElliptic.EndoscopicPair
import Langlands.GroupScheme.FiniteOrderFixedComponentReduction

/-! # The stable centralizer inside an admissible torus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- The fixed group is the intersection of the torus and the ambient fixed group. -/
theorem fixed_range : SubgroupFunctor.range T.i =
    SubgroupFunctor.range T.R.t ⊓ endomorphismFixedSubgroup L.twist.hom := by
  apply SubgroupFunctor.ext
  intro U
  exact Subgroup.ext (T.fixed U)

/-- Over the algebraic closure the inner part of the twist at `q` disappears on
fixed points inside the torus containing `q`. -/
theorem mem_fixed_iff_of_torus {q : Geom L.group} (hq : q ∈ T.incl.range)
    {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))} {x : U ⟶ (overClosure L.group).X}
    (hx : x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map
      T.R.t)).carrier U) :
    x ∈ (endomorphismFixedSubgroup L.twistClosure.hom).carrier U ↔
    x ∈ (endomorphismFixedSubgroup (L.actionAt q).hom).carrier U := by
  obtain ⟨y, rfl⟩ := hq
  obtain ⟨z, rfl⟩ := (geomEquiv T.R.T.toGrp).surjective y
  let t := (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t
  have he : (geomEquiv L.group).symm (T.incl (geomEquiv T.R.T.toGrp z)) =
      rationalPoints.map t z := by
    apply (geomEquiv L.group).symm_apply_eq.mpr
    exact (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) T.R.t z).symm
  have hc : Commute x ((overClosure L.group).constantPoint (rationalPoints.map t z) U) := by
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact (Commute.all w ((overClosure T.R.T.toGrp).constantPoint z U)).map
      (IsMonHom.monoidHom t.hom.hom U)
  rw [mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup, QuasiSplitChart.actionAt,
    he, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  constructor
  · intro h
    rw [h, ← hc.eq, mul_inv_cancel_right]
  · intro h
    rw [mul_inv_eq_iff_eq_mul, hc.eq] at h
    exact mul_left_cancel h

variable [NumberField F] {q : Geom L.group} (M : StableModel L q)

/-- A stable point lying on the ambient torus is fixed by the original twist. -/
theorem stable_inter_le (hq : q ∈ T.incl.range) :
    SubgroupFunctor.range M.i ⊓ SubgroupFunctor.range T.R.t ≤ SubgroupFunctor.range T.i := by
  have : Mono T.i.hom.hom := T.R.closed.mono_overHom
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc (k := F) (K := AlgebraicClosure F)
  apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) T.i
  rw [T.fixed_range, SubgroupFunctor.inf_baseChange, SubgroupFunctor.inf_baseChange,
    SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, M.geometric,
    FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange]
  intro U x hx
  refine ⟨hx.2, (T.mem_fixed_iff_of_torus hq hx.2).mpr ?_⟩
  exact stable_le_full _ _ _ U hx.1

/-- A maximal torus upstairs mapping into the prescribed torus has precisely
the prescribed toral centralizer, provided that the fixed subgroup is stable. -/
theorem toralCentralizer_eq {R : TorusResolution M.i} (P : Enlargement M R)
    (hq : q ∈ T.incl.range) (hi : SubgroupFunctor.range T.i ≤ SubgroupFunctor.range M.i)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ R.CI} (hs : IsMaximalTorus s)
    (ht : SubgroupFunctor.range ((s ≫ R.πI ≫ R.dI ≫ identityComponentι M.I) ≫ M.i) ≤
      SubgroupFunctor.range T.R.t) :
    toralCentralizer M.i (s ≫ R.πI ≫ R.dI ≫ identityComponentι M.I) =
      SubgroupFunctor.range T.i := by
  have hc : (SubgroupFunctor.range T.i).centralizer = SubgroupFunctor.range T.R.t := by
    rw [← T.toral]; exact T.R.centralizes.symm
  have hfixed : SubgroupFunctor.range T.i ≤ SubgroupFunctor.range T.R.t :=
    T.toral.ge.trans T.R.contains
  have hle : SubgroupFunctor.range T.i ≤
      toralCentralizer M.i (s ≫ R.πI ≫ R.dI ≫ identityComponentι M.I) := by
    intro U x hx
    refine ⟨hi U hx, ?_⟩
    intro V p z hz
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
      ((SubgroupFunctor.range T.R.t).comp_mem p (hfixed U hx))
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp (ht V hz)
    rw [← hy]
    exact (Commute.all y w).map (IsMonHom.monoidHom T.R.t.hom.hom V)
  apply le_antisymm _ hle
  intro U x hx
  refine T.stable_inter_le M hq U ⟨hx.1, ?_⟩
  rw [← hc]
  intro V p z hz
  exact P.toralCentralizer_commutes hs U hx V p z (hle V hz)

end EndoscopicTorus
end Langlands.Stabilization.TwistedElliptic
