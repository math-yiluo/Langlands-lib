import Langlands.Stabilization.TwistedElliptic.AlignmentReduction
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit

/-! # Compatible maximal tori for the stable coroot comparison -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- If the image of a maximal torus of a reductive subgroup lies in the
ambient torus, any map into both groups factors through that maximal torus. -/
theorem lift_torus_intersection {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (j : H ⟶ G) (hj : IsClosedSubgroup j)
    {U S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ H) (hi : IsMaximalTorus i) (t : T.toGrp ⟶ G) (ht : IsClosedSubgroup t)
    (e : S.toGrp ⟶ T.toGrp) (he : i ≫ j = e ≫ t) (u : U.toGrp ⟶ T.toGrp)
    (hu : SubgroupFunctor.range (u ≫ t) ≤ SubgroupFunctor.range j) :
    ∃ w : U.toGrp ⟶ S.toGrp, w ≫ e = u := by
  let v := hj.isRepresentedBy_range.liftOfLE _ hu
  have hv : v ≫ j = u ≫ t := hj.isRepresentedBy_range.liftOfLE_comp _ hu
  have : Mono j.hom.hom := hj.mono_overHom
  have hle : SubgroupFunctor.range v ≤ SubgroupFunctor.range i := by
    rw [← maximalTorusCentralizer F H hH S i hi, ← torusCentralizer_comp_comap_of_mono i j, he]
    intro B x hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [SubgroupFunctor.mem_comap, Category.assoc, ← Grp.comp_hom_hom, hv]
    intro V p b
    simp only [Grp.comp_hom_hom, ← Category.assoc]
    exact (Commute.all ((p ≫ a) ≫ u.hom.hom) (b ≫ e.hom.hom)).map
      (IsMonHom.monoidHom t.hom.hom V)
  let w := hi.2.1.isRepresentedBy_range.liftOfLE v hle
  have hw : w ≫ i = v := hi.2.1.isRepresentedBy_range.liftOfLE_comp _ hle
  have : Mono t.hom.hom := ht.mono_overHom
  refine ⟨w, grp_cancel_mono t _ _ ?_⟩
  rw [Category.assoc, ← he, ← Category.assoc, hw, hv]

variable [NumberField F] {L : QuasiSplitChart F} {θ : G ≅ G}
  {D : TwistedInnerForm θ L} {X : SpecialData D} {T : EndoscopicTorus L}
  (a : T.Alignment X)

include a

/-- The alignment identifies the composite from the stable derived cover
into the group with the map through the fixed cover torus. -/
theorem Alignment.stable_square (g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp)
    (hg : g ≫ T.j = X.R.f ≫ a.sc.inv) :
    X.R.s ≫ X.R.πI ≫ X.R.dI ≫ identityComponentι X.model.I ≫ X.model.i =
      g ≫ T.j ≫ T.R.r ≫ T.R.t := by
  rw [← X.R.square, ← Category.assoc X.R.s, ← X.R.f_spec, Category.assoc, ← X.R.r_spec,
    ← Category.assoc g, hg, Category.assoc, ← a.overTorus, ← Category.assoc T.R.r,
    a.square, Category.assoc, Iso.inv_hom_id_assoc]

/-- Compatible maximal torus of the connected stable centralizer, together
with the map into it from the fixed cover torus and both commuting squares. -/
theorem Alignment.exists_stable_torus (g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp)
    (hg : g ≫ T.j = X.R.f ≫ a.sc.inv) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F)))
      (i : S.toGrp ⟶ identityComponent X.model.I) (e : S.toGrp ⟶ T.R.T.toGrp)
      (w : T.Usc.toGrp ⟶ S.toGrp), IsMaximalTorus i ∧
      i ≫ identityComponentι X.model.I ≫ X.model.i = e ≫ T.R.t ∧
      w ≫ e = T.j ≫ T.R.r ∧ X.R.s ≫ X.R.πI ≫ X.R.dI = (g ≫ w) ≫ i := by
  obtain ⟨S, i, hi, hle⟩ := T.exists_maximal_of_generation X.model fixedTorusGeneration a.contains
  let j := identityComponentι X.model.I ≫ X.model.i
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι X.model.I).comp X.model.closed
  let e := T.R.maxT.2.1.isRepresentedBy_range.liftOfLE _ hle
  have he : i ≫ j = e ≫ T.R.t := (T.R.maxT.2.1.isRepresentedBy_range.liftOfLE_comp _ hle).symm
  obtain ⟨w, hw⟩ := lift_torus_intersection X.R.coverI.isConnectedReductive j hj i hi
    T.R.t T.R.maxT.2.1 e he (T.j ≫ T.R.r) (by
      rw [Category.assoc]
      exact T.connected_le_neutral X.model a.contains _ T.torusUsc T.fixedCover_le)
  have : Mono j.hom.hom := hj.mono_overHom
  refine ⟨S, i, e, w, hi, he, hw, grp_cancel_mono j _ _ ?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, he, Category.assoc,
    ← Category.assoc w, hw, Category.assoc]
  exact a.stable_square g hg

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
