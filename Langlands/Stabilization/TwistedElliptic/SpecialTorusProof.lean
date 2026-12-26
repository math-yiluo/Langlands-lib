import Langlands.Stabilization.TwistedElliptic.AlignedResolution
import Langlands.GroupScheme.CentralIsogeny.Uniqueness
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.CocharacterAnisotropy
import Langlands.GroupScheme.Rational.AnisotropicSplitTorusHom
import Langlands.GroupScheme.Rational.SplitSemidirectSeries

/-! # The torus of the simply connected cover at an elliptic special point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]

private theorem mono_of_underlying {H G : GroupScheme (Spec (CommRingCat.of F))}
    {i : H ⟶ G} (hi : Mono i.hom.hom) : Mono i where
  right_cancellation a b h := by
    apply Grp.hom_ext
    apply (cancel_mono i.hom.hom).mp
    exact congrArg (fun f => f.hom.hom) h

private theorem cancel_cover {C H D G : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : H ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (hC : IsTorus C) {a b : C ⟶ H} (h : a ≫ π ≫ d = b ≫ π ≫ d) : a = b := by
  let : Smooth C.X.hom := hC.smooth
  let : IsAffineHom C.X.hom := hC.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : ConnectedSpace C.X.left := hC.connectedSpace
  let : IsFinite π.hom.hom.left := hc.isSimplyConnectedCover.isCentralIsogeny.isFinite
  let : Mono d := mono_of_underlying hc.isDerivedSubgroup.isRepresentedBy.1
  apply finiteHom_cancel π
  apply (cancel_mono d).mp
  simpa only [Category.assoc] using h

namespace TorusResolution

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom]
  [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- Maps out of a torus agree if their projections to the ambient torus agree. -/
theorem cancel_r_of_torus {C : GroupScheme (Spec (CommRingCat.of F))}
    (hC : IsTorus C) {a b : C ⟶ R.Tsc.toGrp} (h : a ≫ R.r = b ≫ R.r) : a = b := by
  let : Mono R.tsc := mono_of_underlying R.maxTsc.2.1.mono_overHom
  apply (cancel_mono R.tsc).mp
  apply cancel_cover R.coverG hC
  rw [Category.assoc, Category.assoc, ← R.r_spec, ← Category.assoc, h, Category.assoc]

/-- The square of derived covers makes `f` injective on maps out of a torus. -/
theorem cancel_f_of_torus {C : GroupScheme (Spec (CommRingCat.of F))}
    (hC : IsTorus C) {a b : C ⟶ R.Ssc.toGrp} (h : a ≫ R.f = b ≫ R.f) : a = b := by
  let : Mono R.s := mono_of_underlying R.maxSsc.2.1.mono_overHom
  let : Mono i := mono_of_underlying R.closed.mono_overHom
  apply (cancel_mono R.s).mp
  apply cancel_cover R.coverI hC
  apply (cancel_mono (identityComponentι I ≫ i)).mp
  simp only [Category.assoc, ← R.square]
  rw [← Category.assoc R.s, ← R.f_spec]
  simpa only [Category.assoc] using
    congrArg (fun x => x ≫ R.tsc ≫ R.πG ≫ R.dG) h

end TorusResolution

variable {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- Vanishing in `V` makes the projection twist invariant, hence also its lift to `Tsc`. -/
theorem factor_fixed_of_quotient_zero {C : GroupScheme (Spec (CommRingCat.of F))}
    (hC : IsTorus C) (u : C ⟶ T.R.Tsc.toGrp) (h : u ≫ T.R.r ≫ T.R.v = 0) :
    ∃ g : C ⟶ T.Usc.toGrp, g ≫ T.j = u := by
  have ht : (u ≫ T.R.r) ≫ T.twistT.hom = u ≫ T.R.r := by
    apply Grp.hom_ext
    have hd := T.difference C.X (u ≫ T.R.r).hom.hom
    rw [← Category.assoc] at hd
    have hz : (u ≫ T.R.r).hom.hom ≫ T.R.v.hom.hom = 1 := by
      rw [← Category.assoc] at h
      exact congrArg (fun f => f.hom.hom) h
    rw [hz, MonObj.one_comp] at hd
    exact (mul_inv_eq_one.mp hd.symm).symm
  have hs : u ≫ T.twistSc.hom = u := by
    apply T.R.cancel_r_of_torus hC
    let : Mono T.R.t := mono_of_underlying T.R.maxT.2.1.mono_overHom
    apply (cancel_mono T.R.t).mp
    calc
      _ = (u ≫ T.R.r) ≫ T.twistT.hom ≫ T.R.t := by
        rw [Category.assoc, Category.assoc, T.R.r_spec, ← Category.assoc T.twistSc.hom,
          T.restrictsSc, Category.assoc T.R.tsc, T.lifts, T.restricts,
          Category.assoc u T.R.r, ← Category.assoc T.R.r, T.R.r_spec]
        simp only [Category.assoc]
      _ = _ := by rw [← Category.assoc, ht]
  have hs' : u.hom.hom ≫ T.twistSc.hom.hom.hom = u.hom.hom :=
    congrArg (fun f => f.hom.hom) hs
  obtain ⟨g, hg⟩ := (T.fixedSc C.X u.hom.hom).mpr hs'
  let : Mono T.j.hom.hom := T.closed.mono_overHom
  have : IsMonHom g :=
    RelativeRoot.SplitSemidirect.isMonHom_of_comp_eq T.j g u.hom.hom hg
  exact ⟨Grp.homMk g, Grp.hom_ext _ _ hg⟩

variable [NumberField F] {T} {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {D : TwistedInnerForm θ L} {X : SpecialData D}

/-- The aligned complex gives a factorization through the fixed torus. -/
theorem Alignment.exists_fixed_map (a : T.Alignment X) :
    ∃ g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp, g ≫ T.j = X.R.f ≫ a.sc.inv := by
  apply T.factor_fixed_of_quotient_zero X.R.maxSsc.1
  apply (cancel_mono a.quotient.hom).mp
  have hz : X.R.f ≫ X.R.r ≫ X.R.v = 0 := by
    apply Grp.hom_ext
    have hc := X.R.complex _ (𝟙 X.R.Ssc.toGrp.X)
    rw [Category.id_comp] at hc
    exact hc
  rw [Limits.zero_comp, Category.assoc, Category.assoc, Category.assoc, a.overQuotient,
    ← Category.assoc T.R.r, a.square, Category.assoc,
    Iso.inv_hom_id_assoc, hz]

/-- Every rational cocharacter vanishes after mapping to the anisotropic fixed torus. -/
theorem Alignment.anisotropic_of_fixed_map (a : T.Alignment X) (hT : T.Elliptic)
    (g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp) (hg : g ≫ T.j = X.R.f ≫ a.sc.inv) :
    IsAnisotropic X.R.Ssc.toGrp := by
  let : IsAffineHom T.Usc.toGrp.X.hom :=
    T.torusUsc.isConnectedReductive_of_fieldSplitting.isAffineHom
  apply isAnisotropic_of_cocharacter_eq_zero X.R.Ssc
  intro ν
  have hgm := isSplitTorus_gm (S := Spec (CommRingCat.of F))
  have h0 := IsAnisotropic.hom_eq_zero_of_isSplitTorus hT hgm
    (CommGroupScheme.groupHom ν ≫ g)
  change CommGroupScheme.groupHom ν = 0
  apply X.R.cancel_f_of_torus hgm.isTorus
  apply (cancel_mono a.sc.inv).mp
  rw [Category.assoc, ← hg, ← Category.assoc, h0, Limits.zero_comp,
    Limits.zero_comp, Limits.zero_comp]

end EndoscopicTorus

theorem specialTorus : SpecialTorusStatement.{u} := by
  intro F _ _ L G _ θ D X _ T hT a
  obtain ⟨g, hg⟩ := a.exists_fixed_map
  exact ⟨a.anisotropic_of_fixed_map hT g hg, g, hg⟩

end Langlands.Stabilization.TwistedElliptic
