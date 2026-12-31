import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.MarkedQuotientDescent
import Langlands.GroupScheme.Reductive.PinnedIsoAlignment
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Central Galois discrepancy between quasi-split groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.TwistedElliptic.MW

open GroupScheme GroupScheme.GaloisPointComparison

universe u

/-- An isomorphism between pinned groups over an algebraically closed field
can be made pinned by inner postcomposition. -/
private theorem pin_iso {K : Type u} [Field K] [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H) :
    ∃ (e : p.Iso q) (r : rationalPoints H), e.groupIso = E ≪≫ H.innerIso r := by
  obtain ⟨_, _, δ, _, _, hδ⟩ := p.exists_inner_comp_based q E
  obtain ⟨f, _, _⟩ := pinnedIsomorphism K G H p q δ hδ
  obtain ⟨g, r, hr⟩ := PinnedTwist.exists_pinned q (f.groupIso.symm ≪≫ E)
  have he : E = (f.trans g).groupIso ≪≫ H.innerIso r := by
    change E = f.groupIso ≪≫ g.groupIso ≪≫ H.innerIso r
    rw [← hr]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  refine ⟨f.trans g, r⁻¹, ?_⟩
  rw [he]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, innerIso_inv_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

section Transport

variable {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    {G H : GroupScheme B} {T U : CommGroupScheme B} {P Q : CommGroupScheme S}

private theorem groupHom_comp {X Y Z : CommGroupScheme S} (v : X ⟶ Y) (w : Y ⟶ Z) :
    CommGroupScheme.groupHom (v ≫ w) = CommGroupScheme.groupHom v ≫
      CommGroupScheme.groupHom w := rfl

/-- Galois conjugation preserves a square identifying two descended tori,
even if their chosen geometric coordinates are not defined over the base. -/
private theorem conjugate_square (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ H)
    (v : P.toGrp ⟶ (GroupScheme.baseChange b).obj G)
    (w : Q.toGrp ⟶ (GroupScheme.baseChange b).obj H)
    (c : P ≅ (CommGroupScheme.baseChange b).obj T) (d : Q ≅ (CommGroupScheme.baseChange b).obj U)
    (hv : v = CommGroupScheme.groupHom c.hom ≫ (GroupScheme.baseChange b).map i)
    (hw : w = CommGroupScheme.groupHom d.hom ≫ (GroupScheme.baseChange b).map j)
    (e : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H) (t : P ≅ Q)
    (he : v ≫ e = CommGroupScheme.groupHom t.hom ≫ w) :
    ∃ s : P ≅ Q, v ≫ descentConjugate b a ha e = CommGroupScheme.groupHom s.hom ≫ w := by
  let t' := c.symm ≪≫ t ≪≫ d
  have hi : (GroupScheme.baseChange b).map i = CommGroupScheme.groupHom c.inv ≫ v := by
    rw [hv, ← Category.assoc, ← groupHom_comp, c.inv_hom_id]
    exact (Category.id_comp _).symm
  have hj : (GroupScheme.baseChange b).map j = CommGroupScheme.groupHom d.inv ≫ w := by
    rw [hw, ← Category.assoc, ← groupHom_comp, d.inv_hom_id]
    exact (Category.id_comp _).symm
  have ht' : (GroupScheme.baseChange b).map i ≫ e =
      CommGroupScheme.groupHom t'.hom ≫ (GroupScheme.baseChange b).map j := by
    conv_lhs => rw [hi, Category.assoc, he, hw]
    simp only [t', Iso.trans_hom, Iso.symm_hom, groupHom_comp, Category.assoc]
  let s := (CommGroupScheme.descentBaseChangeIso b a ha T).symm ≪≫
    (CommGroupScheme.baseChange a).mapIso t' ≪≫ CommGroupScheme.descentBaseChangeIso b a ha U
  have hs : (GroupScheme.baseChange b).map i ≫ descentConjugate b a ha e =
      CommGroupScheme.groupHom s.hom ≫ (GroupScheme.baseChange b).map j := by
    have h := congrArg (descentConjugate b a ha) ht'
    rw [descentConjugate_comp, descentConjugate_comp, descentConjugate_baseChange,
      descentConjugate_baseChange] at h
    exact h
  refine ⟨c ≪≫ s ≪≫ d.symm, ?_⟩
  conv_lhs => rw [hv, Category.assoc, hs, hj]
  simp only [Iso.trans_hom, Iso.symm_hom, groupHom_comp, Category.assoc]

end Transport

section Descent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (c : GaloisCompatiblePinningData k K G) (d : GaloisCompatiblePinningData k K H)
  (e : c.pinning.Iso d.pinning)

local notation "H_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) H

/-- An inner discrepancy between a pinned isomorphism and its Galois conjugate
preserves the target pinning and is therefore trivial. -/
private theorem discrepancy_trivial (σ : K ≃ₐ[k] K) (n : rationalPoints H_K)
    (hn : descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) e.groupIso.hom = e.groupIso.hom ≫ ((H_K).innerIso n).hom) :
    ((H_K).innerIso n).hom = 𝟙 _ := by
  obtain ⟨s, hs⟩ := conjugate_square _ _ (galoisBaseMap_over k K σ) c.inclusion d.inclusion
    c.pinning.inclusion d.pinning.inclusion c.torusIso d.torusIso c.inclusion_eq d.inclusion_eq
    e.groupIso.hom e.torusIso e.square
  rw [hn, ← Category.assoc, e.square, Category.assoc] at hs
  have ht : IsNormalizingPoint d.pinning.inclusion n (e.torusIso.symm ≪≫ s) := by
    rw [IsNormalizingPoint, Iso.trans_hom, Iso.symm_hom, groupHom_comp,
      Category.assoc, ← hs, ← Category.assoc, ← groupHom_comp, e.torusIso.inv_hom_id]
    exact (Category.id_comp _).symm
  apply PinnedTwist.inner_trivial d.pinning n _ ht
  intro x
  obtain ⟨y, hy⟩ := e.indexEquiv.surjective x
  let y' : c.pinning.base.support := ⟨y, (e.simple_iff y).mpr (hy.symm ▸ x.property)⟩
  have hy' : Lie.targetMapLinear e.groupIso.hom (CommRingCat.of K)
      (c.pinning.pinning.rootVector y') = d.pinning.pinning.rootVector x := by
    rw [e.rootVector_eq, show (⟨e.indexEquiv y', (e.simple_iff y').mp y'.property⟩ :
      d.pinning.base.support) = x from Subtype.ext hy]
  obtain ⟨b, hb⟩ := (c.action σ).surjective y'
  have hl := targetMapLinear_descentConjugate_baseChangeGaloisEquiv k K σ e.groupIso.hom
    (c.pinning.pinning.rootVector b)
  rw [hn, c.rootVectors_compatible, hb, Lie.targetMapLinear_comp, LinearMap.comp_apply,
    hy', e.rootVector_eq, d.rootVectors_compatible] at hl
  exact ⟨_, hl⟩

end Descent

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- Recover the inner descent law on group schemes by evaluating on all
points over the algebraic closure. -/
private theorem descent_law (hG : IsConnectedReductive (overClosure G))
    (hH : IsConnectedReductive (overClosure H)) (e : overClosure G ≅ overClosure H)
    (u : Gal F → Geom H)
    (hu : ∀ (σ : Gal F) (g : Geom G), geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹)
    (σ : Gal F) :
    descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      e.hom = e.hom ≫ ((overClosure H).innerIso (((geomEquiv H).symm (u σ))⁻¹)).hom := by
  let := hG.smooth
  let := hG.isAffineHom
  let := hH.isAffineHom
  let : IsReduced (overClosure G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ (overClosure G).X.hom
  rw [← MarkedIndex.conjHom_eq σ e.hom]
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  obtain ⟨y, rfl⟩ := (rationalConjugate F K G σ).surjective x
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  refine (FixedTate.conjHom_rational σ e.hom y).trans ?_
  change _ = _ * rationalPoints.mapEquiv e (rationalConjugate F K G σ y) * _
  rw [PinnedTwist.group_descent_on_points e u hu σ y, inv_inv, ← mul_assoc,
    ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
  rfl

/-- If both groups are quasi-split, changing the inner chart by a single
geometric point makes every value of its descent cochain central. -/
theorem exists_central_translation [CharZero F] {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (hG : IsQuasiSplit G) :
    ∃ y, ∀ σ, IsCentralPoint (D.translatedCochain y σ) := by
  let := hG.isConnectedReductive.isAffineHom
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨c⟩ := quasiSplitClosurePinning F K G hG
  obtain ⟨d⟩ := quasiSplitClosurePinning F K L.group L.quasiSplit
  obtain ⟨e, r, hr⟩ := pin_iso c.pinning d.pinning D.groupIso
  let y := geomEquiv L.group r
  have he : e.groupIso = SpecialPrenormInner.transport D y := by
    rw [SpecialPrenormInner.transport, show (geomEquiv L.group).symm y = r from
      MulEquiv.symm_apply_apply _ _]
    exact hr
  have hu (σ : Gal F) (g : Geom G) : geomIso e.groupIso (σ • g) =
      D.translatedCochain y σ * (σ • geomIso e.groupIso g) * (D.translatedCochain y σ)⁻¹ := by
    rw [he, SpecialPrenormInner.geomIso_transport_smul]
  refine ⟨y, fun σ => ?_⟩
  have hn := discrepancy_trivial c d e σ _ (descent_law c.pinning.isConnectedReductive
    d.pinning.isConnectedReductive e.groupIso (D.translatedCochain y) hu σ)
  let z := D.translatedCochain y σ
  have hz : (overClosure L.group).innerIso ((geomEquiv L.group).symm z⁻¹) = Iso.refl _ := by
    apply Iso.ext
    rw [map_inv]
    exact hn
  apply InnerFormCochain.isCentralPoint_of_commute L.quasiSplit.isConnectedReductive
  intro a
  have ha := InnerFormTransport.geomIso_innerIso z⁻¹ a
  rw [hz, inv_inv] at ha
  have ha' : a = z⁻¹ * a * z := by
    simpa only [geomIso, MulEquiv.trans_apply, rationalPoints.mapEquiv_apply,
      rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id,
      MulEquiv.apply_symm_apply] using ha
  exact show z * a = a * z by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq] at ha'
    exact ha'

/-- Over a number field the translated chart with central cochain comes
from an isomorphism over the base field. -/
theorem exists_rational_translation [NumberField F] {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (hG : IsQuasiSplit G) :
    ∃ (y : Geom L.group) (f : G ≅ L.group),
      (∀ σ, IsCentralPoint (D.translatedCochain y σ)) ∧
      (GroupScheme.baseChange (toAlgebraicClosure F)).map f.hom =
        (SpecialPrenormInner.transport D y).hom := by
  let := hG.isConnectedReductive.isAffineHom
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨y, hy⟩ := exists_central_translation D hG
  let e := SpecialPrenormInner.transport D y
  have hu : ∀ (σ : Gal F) (g : Geom G), geomIso e (σ • g) =
      (1 : Geom L.group) * (σ • geomIso e g) * 1⁻¹ := by
    intro σ g
    rw [SpecialPrenormInner.geomIso_transport_smul,
      (InnerFormTransport.commute_of_isCentralPoint (hy σ) _).eq, mul_inv_cancel_right,
      one_mul, inv_one, mul_one]
  have hc (σ : Gal F) : FixedTate.conjHom σ e.hom = e.hom := by
    rw [MarkedIndex.conjHom_eq]
    have h := descent_law (connectedReductiveFieldExtensionStatement F K G
      hG.isConnectedReductive) (connectedReductiveFieldExtensionStatement F K L.group
        L.quasiSplit.isConnectedReductive) e (fun _ => 1) hu σ
    rw [map_one, inv_one, innerIso_one_hom, Category.comp_id] at h
    exact h
  obtain ⟨f, hf⟩ := MarkedIndex.invariant_iso e hc
  exact ⟨y, f, hy, hf⟩

end Langlands.Stabilization.TwistedElliptic.MW
