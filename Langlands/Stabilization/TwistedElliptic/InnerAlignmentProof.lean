import Langlands.Stabilization.TwistedElliptic.AmbientCoverAlignment

/-! # Alignment of torus resolutions under an inner comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusResolution GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem cancel_closed {S : Scheme.{u}} {X Y Z : GroupScheme S}
    {j : Y ⟶ Z} (hj : IsClosedSubgroup j) {a b : X ⟶ Y} (h : a ≫ j = b ≫ j) : a = b := by
  have : Mono j.hom.hom := hj.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono j.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

/-- A geometric isomorphism of pairs induces an alignment of any two
resolutions, by conjugation from the target stable cover. -/
theorem TorusResolution.alignment_of_square {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} (T : TorusResolution i) (R : TorusResolution j)
    {e : overClosure G ≅ overClosure H} {d : overClosure I ≅ overClosure J}
    (h : d.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map j =
      (GroupScheme.baseChange (toAlgebraicClosure F)).map i ≫ e.hom) :
    Nonempty (T.Alignment R (geomIso e)) := by
  obtain ⟨E⟩ := GeometricCovers.exists_of_square T R h
  obtain ⟨k, d, g, C, a, hg, ha, hd⟩ := E.align_stable h
  obtain ⟨t, b, c, ht, hb, hc⟩ := C.align_ambient hg a ha
  let B := GroupScheme.baseChange (toAlgebraicClosure F)
  have hr : b.hom ≫ B.map R.r = B.map T.r ≫ t.hom := by
    apply cancel_closed (R.maxT.2.1.baseChange (toAlgebraicClosure F))
    rw [Category.assoc, ← Functor.map_comp, R.r_spec, Functor.map_comp B R.tsc,
      ← Category.assoc, hb, Category.assoc, C.squareG, Category.assoc (B.map T.r), ht,
      ← Category.assoc (B.map T.r), ← Functor.map_comp, T.r_spec, Functor.map_comp B T.tsc,
      Category.assoc]
  have hf : a.hom ≫ B.map R.f = B.map T.f ≫ b.hom := by
    apply cancel_closed (R.maxTsc.2.1.baseChange (toAlgebraicClosure F))
    rw [Category.assoc, ← Functor.map_comp, R.f_spec, Functor.map_comp B R.s,
      ← Category.assoc, ha, Category.assoc, C.square, Category.assoc (B.map T.f), hb,
      ← Category.assoc (B.map T.f), ← Functor.map_comp, T.f_spec, Functor.map_comp B T.s,
      Category.assoc]
  exact ⟨⟨k, t, a, b, c, fun x => (InnerComparison.square ht x).trans (hd _),
    InnerComparison.square hr, InnerComparison.square hf, InnerComparison.square hc⟩⟩

/-- Lift the inner comparison to both covers and align all the tori by
conjugation from the stable cover. -/
theorem innerAlignment : InnerAlignmentStatement.{u} := by
  intro F _ _ G I _ _ _ i L q M e he T R
  obtain ⟨f, h, _⟩ := he.subgroupIso T.closed M
  exact T.alignment_of_square R h

end Langlands.Stabilization.TwistedElliptic
