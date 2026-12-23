import Langlands.GroupScheme.Reductive.PinnedAutomorphismGroupProof
import Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionProof
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof

/-! # The pinned representative of a geometric automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.TwistedElliptic.PinnedTwist

open GroupScheme

universe u

section Split

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (p : SplitPinning H)

/-- Factor an automorphism over an algebraically closed field into a pinned one
followed by conjugation by a point of the group itself. -/
theorem exists_pinned [IsAlgClosed K] (f : H ≅ H) :
    ∃ (e : p.Iso p) (r : rationalPoints H), f = e.groupIso ≪≫ H.innerIso r := by
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence K H p.isConnectedReductive
  obtain ⟨x, δ, hd⟩ := PinnedAutomorphismGroup.exists_eq_innerHom_mul_lift hq p (Aut.of f)
  let := hq.locallyOfFinitePresentation
  let := hq.surjective
  obtain ⟨r, rfl⟩ := exists_rationalPointLift q x
  rw [PinnedAutomorphismGroup.innerHom_apply, SplitPinning.innerAction_basePointIso_lift hq]
    at hd
  exact ⟨p.isoOfBasedRootDatumAut δ, r, congrArg Aut.asIso hd⟩

/-- An inner automorphism preserving the pinned torus and carrying every
simple-root vector to a simple-root vector is trivial. -/
theorem inner_trivial (n : rationalPoints H) (t : p.torus ≅ p.torus)
    (ht : IsNormalizingPoint p.inclusion n t)
    (hv : ∀ a : p.base.support, ∃ b : p.base.support,
      Lie.targetMapLinear (H.innerIso n).hom (CommRingCat.of K) (p.pinning.rootVector a) =
        p.pinning.rootVector b) :
    (H.innerIso n).hom = 𝟙 H := by
  obtain ⟨w, hw, hχ⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint p ht
  have hs (a : p.rootIndex) (ha : a ∈ p.base.support) : w.indexEquiv a ∈ p.base.support := by
    obtain ⟨b, hb⟩ := hv ⟨a, ha⟩
    have hm := lieKernelHomLinear_mem_weightSpace_of_transport (i := p.inclusion)
      (j := p.inclusion) t (H.innerIso n).hom ht (p.rootDatum.root a)
      (p.pinning.rootVector_mem ⟨a, ha⟩)
    rw [characterLattice.congr_apply, ← hχ, w.root_weightMap_apply, hb] at hm
    have he : p.rootDatum.root (w.indexEquiv a) = p.rootDatum.root b := by
      by_contra hne
      let := p.isConnectedReductive.smooth
      exact p.pinning.rootVector_ne_zero b ((Submodule.disjoint_def.mp
        (weightSpace_disjoint p.isSplitTorus p.inclusion hne)) _ hm (p.pinning.rootVector_mem b))
    rw [p.rootDatum.root.injective he]
    exact b.property
  have he : w = 1 := by
    apply p.eq_one_of_weyl_of_based w hw
    let f : p.base.support → p.base.support := fun a => ⟨w.indexEquiv a, hs a a.property⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (w.indexEquiv.injective (congrArg Subtype.val h))
    intro a
    refine ⟨hs a, fun ha => ?_⟩
    obtain ⟨b, hb⟩ := Finite.surjective_of_injective hf ⟨w.indexEquiv a, ha⟩
    have hab : (b : p.rootIndex) = a := w.indexEquiv.injective (congrArg Subtype.val hb)
    exact hab ▸ b.property
  have ht' : t = Iso.refl p.torus := by
    apply (p.isSplitTorus.characterAut_eq_one_iff t).mp
    apply LinearEquiv.ext
    intro χ
    rw [characterAut_apply, ← hχ, he]
    rfl
  subst t
  apply hom_eq_of_torus_of_rootVector p (Iso.refl H) (H.innerIso n)
  · rw [Iso.refl_hom, Category.comp_id, show p.inclusion ≫ (H.innerIso n).hom =
        𝟙 p.torus.toGrp ≫ p.inclusion from ht, Category.id_comp]
  · intro a
    obtain ⟨b, hb⟩ := hv a
    exact ⟨b, hb.trans ((SplitPinning.Iso.refl p).rootVector_eq b).symm⟩

end Split

section Transport

variable {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    {H : GroupScheme B} {T : CommGroupScheme B} {P : CommGroupScheme S}

private theorem groupHom_comp {X Y Z : CommGroupScheme S} (v : X ⟶ Y) (w : Y ⟶ Z) :
    CommGroupScheme.groupHom (v ≫ w) = CommGroupScheme.groupHom v ≫
      CommGroupScheme.groupHom w := rfl

/-- Conjugating an automorphism which normalizes a descended torus again
normalizes that torus, in any fixed coordinates on its scalar extension. -/
theorem conjugate_normalizes (j : T.toGrp ⟶ H) (i : P.toGrp ⟶ (GroupScheme.baseChange b).obj H)
    (d : P ≅ (CommGroupScheme.baseChange b).obj T)
    (hd : i = CommGroupScheme.groupHom d.hom ≫ (GroupScheme.baseChange b).map j)
    (e : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H) (t : P ≅ P)
    (he : i ≫ e = CommGroupScheme.groupHom t.hom ≫ i) :
    ∃ s : P ≅ P, i ≫ descentConjugate b a ha e = CommGroupScheme.groupHom s.hom ≫ i := by
  let t' := d.symm ≪≫ t ≪≫ d
  have hi : (GroupScheme.baseChange b).map j = CommGroupScheme.groupHom d.inv ≫ i := by
    rw [hd, ← Category.assoc, ← groupHom_comp, d.inv_hom_id]
    exact (Category.id_comp _).symm
  have ht' : (GroupScheme.baseChange b).map j ≫ e =
      CommGroupScheme.groupHom t'.hom ≫ (GroupScheme.baseChange b).map j := by
    conv_lhs => rw [hi, Category.assoc, he, hd]
    simp only [t', Iso.trans_hom, Iso.symm_hom, groupHom_comp, Category.assoc]
  let c := CommGroupScheme.descentBaseChangeIso b a ha T
  let s := c.symm ≪≫ (CommGroupScheme.baseChange a).mapIso t' ≪≫ c
  have hs : (GroupScheme.baseChange b).map j ≫ descentConjugate b a ha e =
      CommGroupScheme.groupHom s.hom ≫ (GroupScheme.baseChange b).map j := by
    have h := congrArg (descentConjugate b a ha) ht'
    rw [descentConjugate_comp, descentConjugate_comp, descentConjugate_baseChange] at h
    exact h
  refine ⟨d ≪≫ s ≪≫ d.symm, ?_⟩
  conv_lhs => rw [hd, Category.assoc, hs, hi]
  simp only [Iso.trans_hom, Iso.symm_hom, groupHom_comp, Category.assoc]

end Transport

section Descent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  (d : GaloisCompatiblePinningData k K H) (e : d.pinning.Iso d.pinning)

local notation "H_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) H

/-- If the conjugate of a pinned automorphism differs from it by an inner
automorphism, then the two coincide. -/
theorem fixed_of_inner (σ : K ≃ₐ[k] K) (n : rationalPoints H_K)
    (hn : descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) e.groupIso.hom = e.groupIso.hom ≫ ((H_K).innerIso n).hom) :
    descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) e.groupIso.hom = e.groupIso.hom := by
  obtain ⟨s, hs⟩ := conjugate_normalizes _ _ (galoisBaseMap_over k K σ) d.inclusion
    d.pinning.inclusion d.torusIso d.inclusion_eq e.groupIso.hom e.torusIso e.square
  rw [hn, ← Category.assoc, e.square, Category.assoc] at hs
  have ht : IsNormalizingPoint d.pinning.inclusion n (e.torusIso.symm ≪≫ s) := by
    rw [IsNormalizingPoint, Iso.trans_hom, Iso.symm_hom, groupHom_comp,
      Category.assoc, ← hs, ← Category.assoc, ← groupHom_comp, e.torusIso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hv (a : d.pinning.base.support) : ∃ b : d.pinning.base.support,
      Lie.targetMapLinear ((H_K).innerIso n).hom (CommRingCat.of K)
        (d.pinning.pinning.rootVector a) = d.pinning.pinning.rootVector b := by
    obtain ⟨c, hc⟩ := e.indexEquiv.surjective a
    let c' : d.pinning.base.support := ⟨c, (e.simple_iff c).mpr (hc.symm ▸ a.property)⟩
    have hc' : Lie.targetMapLinear e.groupIso.hom (CommRingCat.of K)
        (d.pinning.pinning.rootVector c') = d.pinning.pinning.rootVector a := by
      rw [e.rootVector_eq, show (⟨e.indexEquiv c', (e.simple_iff c').mp c'.property⟩ :
        d.pinning.base.support) = a from Subtype.ext hc]
    obtain ⟨b, hb⟩ := (d.action σ).surjective c'
    have hl := targetMapLinear_descentConjugate_baseChangeGaloisEquiv k K σ e.groupIso.hom
      (d.pinning.pinning.rootVector b)
    rw [hn, d.rootVectors_compatible, hb, Lie.targetMapLinear_comp, LinearMap.comp_apply,
      hc', e.rootVector_eq, d.rootVectors_compatible] at hl
    exact ⟨_, hl⟩
  rw [hn, inner_trivial d.pinning n _ ht hv, Category.comp_id]

/-- An invariant outer class has a rational pinned representative. -/
theorem descends [IsGalois k K]
    (h : ∀ σ : K ≃ₐ[k] K, ∃ n : rationalPoints H_K,
      descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) e.groupIso.hom = e.groupIso.hom ≫ ((H_K).innerIso n).hom) :
    ∃ ψ : H ≅ H, e.groupIso = (GroupScheme.baseChange (algebraBaseMap k K)).mapIso ψ := by
  have hc (σ : K ≃ₐ[k] K) := (descentConjugate_eq_iff _ _ _ e.groupIso.hom).mp
    (fixed_of_inner d e σ (h σ).choose (h σ).choose_spec)
  exact ⟨Descent.GaloisHom.iso e.groupIso.hom hc,
    Iso.ext (Descent.GaloisHom.baseChange_iso_hom e.groupIso.hom hc).symm⟩

end Descent

end Langlands.Stabilization.TwistedElliptic.PinnedTwist
