import Langlands.Stabilization.TwistedElliptic.MWLifting
import Langlands.Stabilization.TwistedElliptic.MWAssociationProof
import Langlands.Stabilization.TwistedElliptic.MWParametersProof
import Langlands.Stabilization.TwistedElliptic.PrenormProof
import Langlands.Stabilization.TwistedElliptic.MWFixedCosets
import Langlands.Stabilization.TwistedElliptic.MWInnerPinning
import Langlands.Stabilization.TwistedElliptic.RationalQuasiSemisimple
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormCounterexampleProof

/-! # Rational lifting in the quasi-split inner case -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.TwistedElliptic.MW

open GroupScheme Endoscopy.SimultaneousTransfer

universe u

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

omit [NumberField F] in
private theorem twist_inner (D : TwistedInnerForm θ L) (hi : InnerTwist θ) :
    ∃ n : rationalPoints (overClosure L.group), L.twistClosure.hom =
      ((overClosure L.group).innerIso n).hom := by
  obtain ⟨g, hg⟩ := hi
  have h := congrArg Iso.hom D.compatible
  rw [hg, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    RationalQuasiSemisimple.innerIso_hom_comp D.groupIso.hom, cancel_epi] at h
  let r := (geomEquiv L.group).symm D.origin
  refine ⟨r⁻¹ * (g ≫ D.groupIso.hom.hom.hom), ?_⟩
  rw [innerIso_mul_hom, h, innerIso_inv_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [NumberField F] in
/-- The automorphism in a pinned chart is trivial for a geometrically inner twist. -/
theorem twist_eq_id (D : TwistedInnerForm θ L) (hi : InnerTwist θ) :
    L.twistClosure.hom = 𝟙 _ := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨d, e, he⟩ := L.preservesSplitting
  obtain ⟨n, hn⟩ := twist_inner D hi
  have h : e.groupIso.hom = ((overClosure L.group).innerIso n).hom := by
    rw [he]
    exact hn
  rw [hn]
  apply PinnedTwist.inner_trivial d.pinning n e.torusIso
  · rw [IsNormalizingPoint, ← h]
    exact e.square
  · intro a
    rw [← h]
    exact ⟨_, e.rootVector_eq a⟩

omit [NumberField F] in
/-- Pull a preserved Borel and torus back through the translated chart. -/
private theorem semisimple_of_mem (A : Frame L) (D : TwistedInnerForm θ L)
    (p : rationalPoints G) (w : Geom L.group)
    (hq : D.translate w (geometricPoint p) ∈ A.T.incl.range) : IsQuasiSemisimple θ p := by
  let q := D.translate w (geometricPoint p)
  obtain ⟨P, _⟩ := A.T.exists_preserved_pair hq
  let χ := D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)
  have hχ : χ.symm.hom ≫
      (GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt θ p).hom =
      (L.actionAt q).hom ≫ χ.symm.hom := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact RationalQuasiSemisimple.intertwine D p w q rfl
  obtain ⟨hb, ht, f, hf⟩ := P.pair
  unfold IsQuasiSemisimple
  dsimp only
  refine ⟨P.borel, P.torus, P.b ≫ χ.symm.hom, P.t ≫ χ.symm.hom,
    ⟨hb.comp_iso χ.symm, ht.comp_iso χ.symm, f, by rw [← Category.assoc, hf]⟩, ?_, ?_⟩
  · rw [Category.assoc, hχ, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ P.preservesBorel
  · rw [Category.assoc, hχ, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ P.preservesTorus

/-- The geometric and Weyl lifting conditions hold in every frame of a
quasi-split group with geometrically inner twist. -/
theorem lifting (A : Frame L) (D : TwistedInnerForm θ L) (hq : IsQuasiSplit G)
    (hi : InnerTwist θ) : Lifting A D := by
  obtain ⟨y, _, hy, _⟩ := exists_rational_translation D hq
  refine ⟨?_, A.torus_le_borel, semisimple_of_mem A D,
    lift_of_fixedCosets (fixedCosets A) ⟨y, hy⟩⟩
  intro t
  change geomIso L.twistClosure (A.T.incl t) = _
  have he : L.twistClosure = Iso.refl _ := Iso.ext (twist_eq_id D hi)
  rw [he]
  simp only [geomIso, MulEquiv.trans_apply, rationalPoints.mapEquiv_apply,
    rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id,
    MulEquiv.apply_symm_apply]

end Langlands.Stabilization.TwistedElliptic.MW

namespace Langlands.Stabilization.TwistedElliptic

universe u

theorem mwLifting : MWLiftingStatement.{u} := MW.lifting

/-- Each positive representative has a rational realization with its specified
transporter conditions. -/
theorem mwRationalRealization {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    (A : MW.Frame L) (D : TwistedInnerForm θ L) (hq : GroupScheme.IsQuasiSplit G)
    (hi : MW.InnerTwist θ) (p : MW.Parameter A D) :
    ∃ r : MW.Semisimple θ, MW.Realizes p r :=
  (mwLifting A D hq hi).realizes hq.isConnectedReductive p

/-- The existential input in `MWRealizationStatement` requires precisely the
additional universal special prenorm assertion once lifting has been proved. -/
theorem mwRealization_iff_specialPrenorm :
    MWRealizationStatement.{u} ↔ SpecialPrenormStatement.{u} := by
  constructor
  · rintro ⟨H, _⟩
    exact H.special
  · intro hs
    exact MW.of_lifting ⟨mwAssociation, prenorm, hs⟩ mwParameters mwLifting

/-- In universe zero the universal special prenorm assertion in `MW.Inputs`
fails, even though rational realization holds for every positive representative
in the quasi-split inner case. -/
theorem not_mwRealization : ¬ MWRealizationStatement.{0} :=
  fun h => specialPrenormCounterexample.2.1 (mwRealization_iff_specialPrenorm.mp h)

end Langlands.Stabilization.TwistedElliptic
