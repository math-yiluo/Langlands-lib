import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps
import Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransferProof
import Langlands.Stabilization.TwistedElliptic.RationalQuasiSemisimple
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.CriterionRational
import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorelExistenceProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.QuasiSplitAdaptedSplitTorus
import Langlands.GroupScheme.Torus.EtaleLocalMaximalConjugacyProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof

/-! # Existence of prenorms of rational quasi-semisimple points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace PrenormExistence

section Geometric

variable {k : Type u} [Field k] [IsAlgClosed k] {G H : GroupScheme (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)

omit [IsAlgClosed k] in
private theorem preserves_iso (a : G ≅ G) {j : H ⟶ G} (hj : IsClosedSubgroup j)
    (he : SubgroupFunctor.range (j ≫ a.hom) = SubgroupFunctor.range j) :
    ∃ e : H ≅ H, j ≫ a.hom = e.hom ≫ j := by
  have h : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have h' : (SubgroupFunctor.range j).IsRepresentedBy (j ≫ a.hom) :=
    ⟨(hj.comp_iso a).mono_overHom, he⟩
  exact ⟨_, (h'.isoOfIsRepresentedBy_hom_comp h).symm⟩

/-- Over the algebraic closure, any cocharacter can be conjugated into a
specified maximal torus, even when the group is disconnected. -/
private theorem conjugate_cochar [IsAffineHom H.X.hom] [Smooth H.X.hom]
    {T : CommGroupScheme S} {j : T.toGrp ⟶ H} (hj : IsMaximalTorus j)
    (χ : (Gm S).toGrp ⟶ H) :
    ∃ (g : rationalPoints H) (ν : (Gm S).toGrp ⟶ T.toGrp),
      χ ≫ (H.innerIso g).hom = ν ≫ j := by
  obtain ⟨A, i, hi, v, hv, -⟩ := exists_maximalSplitTorus_through_cocharacter χ
  have hsplit : ToriAreSplit k := fun _ h =>
    h.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨g, e, he, -⟩ := maximalTorusConjugacy_in_identity H i j
    (hi.isMaximalTorus hsplit) hj
  refine ⟨g, v ≫ e.hom, ?_⟩
  rw [← hv, Category.assoc, he, Category.assoc]

/-- Conjugate a regular fixed cocharacter into a prescribed ambient maximal
torus containing a maximal torus of the fixed group. The conjugated Borel
pair is preserved and has this ambient torus as its torus. -/
private theorem adapt_pair (hG : IsConnectedReductive G)
    [IsAffineHom H.X.hom] [Smooth H.X.hom] (a : G ≅ G)
    {i : H ⟶ G} (hi : (endomorphismFixedSubgroup a.hom).IsRepresentedBy i)
    {R T : CommGroupScheme S} {j : R.toGrp ⟶ H} (hj : IsMaximalTorus j)
    {t : T.toGrp ⟶ G} (ht : IsMaximalTorus t) (f : R.toGrp ⟶ T.toGrp)
    (hf : f ≫ t = j ≫ i)
    {B : GroupScheme S} {U : CommGroupScheme S} {b : B ⟶ G} {u : U.toGrp ⟶ G}
    (hp : IsBorelPair b u) (hb : SubgroupFunctor.range (b ≫ a.hom) = SubgroupFunctor.range b)
    (hu : SubgroupFunctor.range (u ≫ a.hom) = SubgroupFunctor.range u)
    (D : InvariantBorelDirection a b u) :
    ∃ b' : B ⟶ G, IsBorelPair b' t ∧
      SubgroupFunctor.range (b' ≫ a.hom) = SubgroupFunctor.range b' ∧
      SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t := by
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr D.fixed
  let χ := hi.liftOfLE D.cochar hle
  have hχ : χ ≫ i = D.cochar := hi.liftOfLE_comp _ hle
  obtain ⟨g, ν, hg⟩ := conjugate_cochar hj χ
  let x : rationalPoints G := g ≫ i.hom.hom
  let e := G.innerIso x
  have hxe : D.cochar ≫ e.hom = (ν ≫ f) ≫ t := by
    rw [← hχ, Category.assoc, ← RationalQuasiSemisimple.innerIso_hom_comp i g,
      ← Category.assoc, hg, Category.assoc, Category.assoc, hf]
  have he : e.hom ≫ a.hom = a.hom ≫ e.hom := by
    have hx : x ≫ a.hom.hom.hom = x := by
      have hmem : x ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 S)) :=
        SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
      rw [hi.2] at hmem
      exact hmem
    exact (RationalQuasiSemisimple.innerIso_hom_comp a.hom x).trans (by rw [hx])
  have hrep : (Dynamic.centralizer (D.cochar ≫ e.hom)).IsRepresentedBy (u ≫ e.hom) := by
    have h := D.torus.comp_iso e
    rw [Dynamic.centralizer_eq_comap_of_iso _ e.symm, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact h
  have hsub : SubgroupFunctor.range t ≤ Dynamic.centralizer (D.cochar ≫ e.hom) := by
    rw [← maximalTorusCentralizer k G hG T t ht, hxe]
    exact torusCentralizer_le_dynamicCentralizer t (ν ≫ f)
  let r := hrep.liftOfLE t hsub
  have hr : r ≫ (u ≫ e.hom) = t := hrep.liftOfLE_comp _ hsub
  have : IsIso r := ht.2.2 U _ r hp.2.1.1 (hp.2.1.2.1.comp_iso e) hr
  have hrt : SubgroupFunctor.range t = SubgroupFunctor.range (u ≫ e.hom) := by
    rw [← hr]
    exact SubgroupFunctor.range_iso_comp (asIso r) _
  obtain ⟨m, hm⟩ := hp.2.2
  refine ⟨b ≫ e.hom, ⟨hp.1.comp_iso e, ht, r ≫ m, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc m, hm, hr]
  · rw [Category.assoc, he, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ hb
  · rw [RationalQuasiSemisimple.range_comp_congr a.hom hrt, hrt,
      Category.assoc, he, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ hu

end Geometric

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}
local notation "K" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A maximal torus over the ground field occurring geometrically in a
preserved Borel pair, without a regularity assumption on the point. -/
theorem exists_preserved_torus (hdir : InvariantBorelExistenceStatement.{u})
    (hG : IsConnectedReductive G) (p : rationalPoints G) (hp : IsQuasiSemisimple θ p) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ ∃ (B : GroupScheme (Spec (CommRingCat.of K))) (b : B ⟶ (bc).obj G),
        IsBorelPair (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T) b
          ((bc).map t) ∧
        SubgroupFunctor.range (b ≫ (bc).map (adjointAt θ p).hom) = SubgroupFunctor.range b ∧
        SubgroupFunctor.range ((bc).map t ≫ (bc).map (adjointAt θ p).hom) =
          SubgroupFunctor.range ((bc).map t) := by
  have := hG.isAffineHom
  have := hG.smooth
  let C := full hG θ p
  obtain ⟨R, j, hj⟩ := maximalTorusExistence F C.group
  obtain ⟨T, t, ht, f, hf⟩ := exists_maximalTorus_extension_of_finiteType G (T := R)
    (j ≫ C.hom) hj.1 (hj.2.1.comp C.closed)
  obtain ⟨B, U, b, u, hpair, hb, hu⟩ := hp
  let a := (bc).mapIso (adjointAt θ p)
  obtain ⟨d, hd⟩ := preserves_iso a hpair.1.isClosedSubgroup hb
  obtain ⟨e, he⟩ := preserves_iso a hpair.2.1.2.1 hu
  have hGK := connectedReductiveFieldExtensionStatement F K G hG
  obtain ⟨D⟩ := hdir a d e hGK hpair hd he
  have hi : (endomorphismFixedSubgroup a.hom).IsRepresentedBy ((bc).map C.hom) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact C.represents.baseChange _
  refine ⟨T, t, ht, B, ?_⟩
  exact adapt_pair hGK a hi (maximalTorusBaseChangeForward F K C.group R j hj)
    (maximalTorusBaseChangeForward F K G T t ht) ((bc).map f)
    (by rw [← Functor.map_comp, hf, Functor.map_comp]) hpair hb hu D

open SpecialPrenormInner

omit [CharZero F] in
/-- On geometric points the transported torus is the image under `Int(x) ψ`
of the original maximal torus. -/
private theorem transported_point (D : TwistedInnerForm θ L) (x : Geom L.group)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G) (s : Geom T.toGrp) :
    geomEquiv L.group
      (rationalPoints.map ((bc).map t ≫ (transport D x).hom) ((geomEquiv T.toGrp).symm s)) =
        x * geomIso D.groupIso
          (GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F K) s) * x⁻¹ := by
  let w := (geomEquiv T.toGrp).symm s
  have h := GaloisPointComparison.baseChangeCoeffEquiv_map F K t w
  change geomEquiv G (rationalPoints.map ((bc).map t) w) =
    GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F K) (geomEquiv T.toGrp w) at h
  rw [show geomEquiv T.toGrp w = s from MulEquiv.apply_symm_apply _ _] at h
  rw [← geomIso_transport D x, ← h, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.trans_apply, rationalPoints.mapEquiv_apply, rationalPoints.map_apply,
    rationalPoints.map_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end PrenormExistence

open PrenormExistence SpecialPrenormInner in
/-- Transfer the torus supplied by `exists_preserved_torus` to the quasi-split
group. The cochain takes values in the transported torus, hence in `J`. -/
theorem prenormExistence : PrenormExistenceStatement.{u} := by
  intro F _ _ G hG θ L D p hp
  obtain ⟨T, t, ht, B, b, hpair, hb, htor⟩ :=
    exists_preserved_torus invariantBorelExistence hG p hp
  obtain ⟨x, hx⟩ := quasiSplitTorusTransfer hG L.quasiSplit D.groupIso D.u D.group_descent t ht
  let q := D.translate x (geometricPoint p)
  let e := transport D x
  let c := GroupScheme.baseChange (toAlgebraicClosure F)
  have he : c.map (adjointAt θ p).hom ≫ e.hom = e.hom ≫ (L.actionAt q).hom :=
    RationalQuasiSemisimple.intertwine D p x q rfl
  obtain ⟨hborel, hmax, f, hf⟩ := hpair
  let P : L.PreservedPair q := {
    borel := B
    torus := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T
    b := b ≫ e.hom
    t := c.map t ≫ e.hom
    pair := ⟨hborel.comp_iso e, hmax.comp_iso e, f, by rw [← Category.assoc, hf]⟩
    preservesBorel := by
      rw [Category.assoc, ← he, ← Category.assoc]
      exact RationalQuasiSemisimple.range_comp_congr _ hb
    preservesTorus := by
      rw [Category.assoc, ← he, ← Category.assoc]
      exact RationalQuasiSemisimple.range_comp_congr _ htor }
  have hmem : ∀ σ, D.translatedCochain x σ ∈ L.J q := by
    intro σ
    obtain ⟨s, hs⟩ := hx σ
    have hi : L.pairTorus q P ≤ L.J q :=
      le_trans (le_iSup (L.pairTorus q) P) le_sup_right
    apply hi
    refine ⟨_, ⟨(geomEquiv T.toGrp).symm s, rfl⟩, ?_⟩
    exact (transported_point D x t s).trans hs.symm
  refine ⟨⟨q, ⟨P⟩, D.translatedCochain x, D.translatedCochain_isLocallyConstant x,
    hmem, D.defect_translatedCochain x, ?_⟩, x, rfl, rfl⟩
  exact ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p) x).mp ⟨p, rfl⟩

end Langlands.Stabilization.TwistedElliptic
