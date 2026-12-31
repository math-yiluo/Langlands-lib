import Langlands.Stabilization.TwistedElliptic.MarkedDescent
import Langlands.Stabilization.TwistedElliptic.MarkingData

/-! # Construction of the elliptic index from a geometric marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus
open FixedTate (at_comp at_base)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace MarkedIndex

variable {I J : PreIndex L} {w : I.TorusMap J} (b : I.Lift J w)

abbrev fullMap : geometric I.T.R.T ⟶ geometric J.T.R.T := Additive.ofMul b.t.hom

abbrev coverMap : geometric I.T.R.Tsc ⟶ geometric J.T.R.Tsc := Additive.ofMul b.b.hom

theorem fullMap_twist (hJ : J.T.Geometric) :
    fullMap b ≫ geomTorusMap J.T.twistT.hom = geomTorusMap I.T.twistT.hom ≫ fullMap b := by
  apply WeylPoints.hom_ext_atGeom I.T.geom_split J.T.geom_split
  intro a
  obtain ⟨z,hz,hz',_⟩ := b.carries.1 a
  have he := hJ.1 ((b.ambient a).trans hz)
  have he' := hJ.1 ((b.ambient (I.T.twist a)).trans hz')
  rw [at_comp, at_comp]
  change J.T.twist (geomIso b.t a) = geomIso b.t (I.T.twist a)
  rw [he,he']

theorem coverMap_full : coverMap b ≫ geomTorusMap J.T.R.r = geomTorusMap I.T.R.r ≫ fullMap b := by
  apply WeylPoints.hom_ext_atGeom (Elliptic.DualRealization.isSplitTorus_algebraicClosure
     I.T.R.Tsc I.T.R.maxTsc.1) J.T.geom_split
  intro a
  rw [at_comp, at_comp, at_base, at_base]
  exact b.cover a

theorem lift_fixed (hJ : J.T.Geometric) (ν : X I.T.Usc) :
    ∃ z : X J.T.Usc, z ≫ geomTorusMap J.T.j = (ν ≫ geomTorusMap I.T.j) ≫ coverMap b := by
  apply J.T.exists_j_factor
  apply J.T.r_injective
  change (_ ≫ geomTorusMap J.T.twistSc.hom) ≫ geomTorusMap J.T.R.r =
    ((_ ≫ _) ≫ coverMap b) ≫ geomTorusMap J.T.R.r
  rw [Category.assoc, r_twist_geom, ← Category.assoc, Category.assoc _ (coverMap b),
    coverMap_full, Category.assoc, Category.assoc, Category.assoc (geomTorusMap I.T.R.r),
    fullMap_twist b hJ]
  have hx := Frame.fixed ν
  change (ν ≫ geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r) ≫ geomTorusMap I.T.twistT.hom =
    ν ≫ geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r at hx
  simp only [Category.assoc] at hx ⊢
  simpa only [Category.assoc] using congrArg (fun a => a ≫ fullMap b) hx

theorem lift_norm (B : Frame I.T J.T) (hw : ∀ x, atGeom (CommGroupScheme.groupHom B.e.hom) x = w x) :
    fullMap b ≫ geomTorusMap J.T.norm = geomTorusMap I.T.norm ≫ B.e.hom := by
  apply WeylPoints.hom_ext_atGeom I.T.geom_split J.T.isSplitTorus_coinv
  intro a
  rw [at_comp, at_comp, at_base, at_base, hw]
  exact b.target a

variable [NumberField F]

theorem matches_fixed (hJ : J.T.Geometric) (B : Frame I.T J.T)
    (hw : ∀ x, atGeom (CommGroupScheme.groupHom B.e.hom) x = w x) (ν : X I.T.Usc) :
    b.MatchesFixed ν (B.move ν) := by
  obtain ⟨z,hz⟩ := lift_fixed b hJ ν
  have he : z = B.move ν := by
    apply push_injective J.T
    rw [B.move_push, push_apply, push_apply, ← Category.assoc z, hz]
    rw [Category.assoc _ (coverMap b), ← Category.assoc (coverMap b), coverMap_full,
      Category.assoc (geomTorusMap I.T.R.r), lift_norm b B hw]
    simp only [Category.assoc]
  rw [← he]
  exact congrArg CommGroupScheme.groupHom hz.symm

end MarkedIndex

open MarkedIndex

theorem markedIndexOfFrame [NumberField F] (hgT : ∀ T : EndoscopicTorus L, T.Geometric)
    (he : EndoscopicTransportStatement.{u}) (A : EllipticEndoscopy L)
    {U : CommGroupScheme (Spec (CommRingCat.of F))} (i : U.toGrp ⟶ A.M.group)
    (hi : A.EllipticTorus i) (hm : A.HasMarkedFrame i) : A.HasMarkedIndex i := by
  obtain ⟨T,B,w,f,hw,hx,hp,y,hy⟩ := hm
  have hd : ∀ σ, delta T A.I.T w σ ∈ A.I.Weyl := delta_weyl (i := i) (f := f) hy
  have ha : T.Elliptic := elliptic B hw hi hy
  obtain ⟨κ,hκ⟩ := dual B w hw A.system.1 hd
  obtain ⟨P⟩ := (T.preTorus_properties κ endoscopicRoots preTorus ha).1
  let I : PreIndex L := ⟨T,κ,P⟩
  have hg : I.Good := ⟨ha,hgT T,(endoscopicRoots T).1,(endoscopicRoots T).2 κ⟩
  have hr : I.Related A.I w := ⟨hx,⟨B.e, hw, B.endoPairs κ A.I.κ hκ⟩,hd⟩
  obtain ⟨C,hC⟩ := ((he I hg).2 A.I A.good).1 w hr
  obtain ⟨b⟩ := hC.1
  refine ⟨I,w,hg,hr,⟨b,fun ν => ⟨B.move ν,MarkedIndex.matches_fixed b A.geometric B hw ν,hκ ν⟩⟩,
    f,?_,y,hy⟩
  apply Set.ext
  intro p
  rw [hp, A.H.roots]
  exact (B.endoPairs κ A.I.κ hκ p).symm

theorem markedFrameReduction : MarkedFrameReductionStatement.{u} := by
  intro hm ht he F _ _ L A U i hi
  exact markedIndexOfFrame (ht L).2.1 he A i hi (hm ht A U i hi)

end Langlands.Stabilization.TwistedElliptic
