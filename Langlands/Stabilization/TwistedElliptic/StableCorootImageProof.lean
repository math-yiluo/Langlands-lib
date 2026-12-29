import Langlands.Stabilization.TwistedElliptic.StableCorootImage
import Langlands.Stabilization.TwistedElliptic.StableCorootTorus
import Langlands.Stabilization.TwistedElliptic.StableCorootCover
import Langlands.Stabilization.TwistedElliptic.StableCorootRestriction
import Langlands.Stabilization.TwistedElliptic.StableCorootConjugacy
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport

/-! # Coroot images for an aligned stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
  {T : EndoscopicTorus L}

/-- Use the subgroup reflection on a lift of a single norm coroot.
The two torus squares identify the image of the reflecting coroot in
both characterizations of the ambient cocharacter. -/
theorem StableCoroot.image
    {H C D : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ H} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π)
    {A S : CommGroupScheme (Spec (CommRingCat.of F))}
    {s : A.toGrp ⟶ C} (hs : IsMaximalTorus s)
    {i : S.toGrp ⟶ H} (hi : IsMaximalTorus i)
    {j : H ⟶ L.group} (hj : IsClosedSubgroup j)
    (e : S.toGrp ⟶ T.R.T.toGrp) (he : i ≫ j = e ≫ T.R.t)
    (w : T.Usc.toGrp ⟶ S.toGrp) (hw : w ≫ e = T.j ≫ T.R.r)
    (g : A.toGrp ⟶ T.Usc.toGrp) (hg : s ≫ π ≫ d = (g ≫ w) ≫ i)
    (p : Ch A × Adelic.X A)
    (hp : p ∈ pairs h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive s) :
    ∃ b : T.OrbitRoot, p.2 ≫ geomTorusMap g = b.normCoroot ∨
      (b.toRoot.Short ∧ p.2 ≫ geomTorusMap g = b.normCoroot + b.normCoroot) := by
  let B := GroupScheme.baseChange (toAlgebraicClosure F)
  have hH := h.isConnectedReductive
  have hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hH.smooth
  have := hH.isAffineHom
  have := hC.smooth
  have := hC.isAffineHom
  have hb : IsSimplyConnectedDerivedCover (B.map d) (B.map π) :=
    h.fieldBaseChange (AlgebraicClosure F)
  have := hb.isConnectedReductive.isAffineHom
  have := hb.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have := L.reductiveClosure.isAffineHom
  have := L.reductiveClosure.smooth
  have : Mono (B.map j).hom.hom := (hj.baseChange (toAlgebraicClosure F)).mono_overHom
  have hi' : IsMaximalTorus (T := geometric S) (B.map i) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) H S i hi.1 hi.2.1).mp hi
  have hs' : IsMaximalTorus (T := geometric A) (B.map s) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) C A s hs.1 hs.2.1).mp hs
  have hS := Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure S hi.1
  have he' : B.map i ≫ B.map j = CommGroupScheme.groupHom (geomTorusMap e) ≫ B.map T.R.t := by
    change B.map i ≫ B.map j = B.map e ≫ B.map T.R.t
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  have hg' : B.map s ≫ B.map π ≫ B.map d =
      CommGroupScheme.groupHom (geomTorusMap (g ≫ w)) ≫ B.map i := by
    change B.map s ≫ B.map π ≫ B.map d = B.map (g ≫ w) ≫ B.map i
    rw [← B.map_comp π, ← Functor.map_comp, ← Functor.map_comp, hg]
  obtain ⟨J, _, Q, hQ, c, rfl⟩ := hp
  have hr := cover_reflection hb hs' hQ hi' hS (geomTorusMap (g ≫ w)) hg' c
  obtain ⟨r⟩ := T.nonempty_geom
  obtain ⟨a, ha, hc⟩ := ambient_reflection (B.map j) (geomTorusMap e) he' hS T.geom_split
    r.isRootDatum _ hr
  have hu (x : Adelic.X T.Usc) : (x ≫ geomTorusMap w) ≫ geomTorusMap e = toTorusX x := by
    rw [Category.assoc, ← geomTorusMap_comp, hw, geomTorusMap_comp]
    rfl
  have hy : (Q.coroot c ≫ geomTorusMap (g ≫ w)) ≫ geomTorusMap e =
      toTorusX (Q.coroot c ≫ geomTorusMap g) := by
    rw [geomTorusMap_comp, ← Category.assoc, hu]
  rw [hy] at ha
  apply r.coroot_of_conjugate _ a ha
  have hz : ((r.orbitOf a).normCoroot ≫ geomTorusMap w) ≫ geomTorusMap e = r.twist.Nc a :=
    (hu _).trans (r.toTorusX_normsOf a)
  have hconj := hc ((r.orbitOf a).normCoroot ≫ geomTorusMap w)
  rw [hz, hy] at hconj
  exact hconj

/-- The stable coroot comparison used for the pre-endoscopic factorization. -/
theorem stableCorootImage : StableCorootImageStatement.{u} := by
  intro F _ _ L G hG θ D X hX T hT a g hg p hp
  obtain ⟨S, i, e, w, hi, he, hw, hsq⟩ := a.exists_stable_torus g hg
  exact StableCoroot.image X.R.coverI X.R.maxSsc hi
    ((IdentityComponent.isClosedSubgroup_identityComponentι X.model.I).comp X.model.closed)
    e he w hw g hsq p hp

end Langlands.Stabilization.TwistedElliptic
