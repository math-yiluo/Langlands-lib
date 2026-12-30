import Langlands.Stabilization.TwistedElliptic.GeometricCoverSquare
import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # Adjusting the comparison of covers along the stable torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.GeometricCovers

open GroupScheme GaloisH1 InnerFormTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {T : TorusResolution i} {R : TorusResolution j}
  {e : overClosure G ≅ overClosure H} {f : overClosure I ≅ overClosure J}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem move (E : GeometricCovers T R e f) :
    SubgroupConjugate ((B).map T.s ≫ E.stable.hom) ((B).map R.s) := by
  have hT := T.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have hR := R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hT.smooth
  have := hR.smooth
  have := hT.isAffineHom
  have := hR.isAffineHom
  have hR' := hR.baseChange_toAlgebraicClosure
  have := hR'.smooth
  have := hR'.isAffineHom
  have := hR'.connectedSpace
  have ht := (maximalTorusBaseChange F (AlgebraicClosure F) T.CI T.Ssc T.s
    T.maxSsc.1 T.maxSsc.2.1).mp T.maxSsc
  have hr := (maximalTorusBaseChange F (AlgebraicClosure F) R.CI R.Ssc R.s
    R.maxSsc.1 R.maxSsc.2.1).mp R.maxSsc
  exact maximalTorusConjugacy.maximalToriAreConjugate (AlgebraicClosure F)
    (overClosure R.CI) _ _ _ _ (ht.comp_iso E.stable) hr

private theorem conjugate_square {S : Scheme.{u}} {X Y X' Y' : GroupScheme S}
    {a : X ≅ X'} {b : Y ≅ Y'} {v : X ⟶ Y} {v' : X' ⟶ Y'}
    (h : a.hom ≫ v' = v ≫ b.hom) (g : Over.mk (𝟙 S) ⟶ X'.X) :
    (a ≪≫ X'.innerIso g).hom ≫ v' = v ≫ (b ≪≫ Y'.innerIso (g ≫ v'.hom.hom)).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, innerIso_hom_comp, ← Category.assoc, h,
    Category.assoc]

omit [Smooth J.X.hom] [IsAffineHom J.X.hom] in
private theorem geom_inner (j : J ⟶ H) (p : rationalPoints (overClosure J)) (g : Geom H) :
    geomIso ((overClosure H).innerIso (p ≫ ((B).map j).hom.hom)) g =
      onPoints j (geomEquiv J p) * g * (onPoints j (geomEquiv J p))⁻¹ := by
  have hp : geomEquiv H (p ≫ ((B).map j).hom.hom) = onPoints j (geomEquiv J p) :=
    GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) j p
  rw [← hp, ← geomIso_innerIso, MulEquiv.symm_apply_apply]

/-- One conjugating point on the target stable cover makes the comparison
respect both the stable covering tori and the full comparison diagram. -/
theorem align_stable (E : GeometricCovers T R e f)
    (h : f.hom ≫ (B).map j = (B).map i ≫ e.hom) :
    ∃ (k : Geom J) (d : overClosure G ≅ overClosure H) (c : overClosure I ≅ overClosure J)
      (C : GeometricCovers T R d c) (a : overClosure T.Ssc.toGrp ≅ overClosure R.Ssc.toGrp),
      c.hom ≫ (B).map j = (B).map i ≫ d.hom ∧
      a.hom ≫ (B).map R.s = (B).map T.s ≫ C.stable.hom ∧
      ∀ g, geomIso d g = onPoints j k * geomIso e g * (onPoints j k)⁻¹ := by
  obtain ⟨p, a, ha⟩ := E.move
  let l := p ≫ ((B).map R.lift).hom.hom
  let m := p ≫ ((B).map (R.πI ≫ R.dI ≫ identityComponentι J)).hom.hom
  have hm : l ≫ ((B).map (R.πG ≫ R.dG)).hom.hom = m ≫ ((B).map j).hom.hom := by
    have he : R.lift ≫ R.πG ≫ R.dG = (R.πI ≫ R.dI ≫ identityComponentι J) ≫ j := by
      rw [R.square]; simp only [Category.assoc]
    unfold l m
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      ← Functor.map_comp, ← Functor.map_comp, he]
  have hG := conjugate_square E.squareG l
  rw [hm] at hG
  refine ⟨geomEquiv J m, e ≪≫ (overClosure H).innerIso (m ≫ ((B).map j).hom.hom),
    f ≪≫ (overClosure J).innerIso m, ⟨E.ambient ≪≫ (overClosure R.CG).innerIso l,
      E.stable ≪≫ (overClosure R.CI).innerIso p, hG, conjugate_square E.squareI p,
      conjugate_square E.square p⟩, a, conjugate_square h m, ?_, ?_⟩
  · rw [← ha, Category.assoc]
    rfl
  · intro g
    rw [geomIso_trans, geom_inner]

end Langlands.Stabilization.TwistedElliptic.TorusResolution.GeometricCovers
