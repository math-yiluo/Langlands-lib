import Langlands.Stabilization.TwistedElliptic.MarkedRange
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.GroupScheme.Descent.GaloisHom

/-! # Descent of characters along a twisted inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MarkedCharacters

open GroupScheme GroupScheme.GaloisPointComparison

universe u

set_option autoImplicit false
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

local notation "b" => (toAlgebraicClosure F)

/-- Conjugation of a morphism between geometric groups by a coefficient automorphism. -/
abbrev conjugate (σ : Gal F) (f : overClosure G ⟶ overClosure H) :=
  descentConjugate b (galoisBaseMap F (AlgebraicClosure F) σ)
    (galoisBaseMap_over F (AlgebraicClosure F) σ) f

section Points

variable {K : Type u} [Field K] {A B : GroupScheme (Spec (CommRingCat.of K))}

private theorem conjugate_on_points
    (P : GroupScheme (Spec (CommRingCat.of K)) ⥤ GroupScheme (Spec (CommRingCat.of K)))
    (i : P.obj A ≅ A) (j : P.obj B ≅ B) (s : MulAut (rationalPoints A))
    (t : MulAut (rationalPoints B)) (r : rationalPoints A → rationalPoints (P.obj A))
    (hs : ∀ x, s (rationalPoints.map (𝟙 A) x) = rationalPoints.map (P.map (𝟙 A) ≫ i.hom) (r x))
    (f : A ⟶ B)
    (ht : ∀ x, t (rationalPoints.map f x) = rationalPoints.map (P.map f ≫ j.hom) (r x))
    (x : rationalPoints A) :
    rationalPoints.map (i.inv ≫ P.map f ≫ j.hom) (s x) = t (rationalPoints.map f x) := by
  have h := hs x
  rw [P.map_id, Category.id_comp, rationalPoints.map_apply (𝟙 _), Grp.id_hom_hom,
    Category.comp_id] at h
  rw [ht, h, rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]

private theorem conjugate_ext [IsAlgClosed K] (hA : IsConnectedReductive A)
    (hB : IsConnectedReductive B) (e : A ≅ B) (s : MulAut (rationalPoints A))
    (t : MulAut (rationalPoints B)) (n : rationalPoints B)
    (h : ∀ x, rationalPoints.mapEquiv e (s x) = n * t (rationalPoints.mapEquiv e x) * n⁻¹)
    (g : A ⟶ B) (hg : ∀ x, rationalPoints.map g (s x) = t (rationalPoints.map e.hom x)) :
    g = e.hom ≫ (B.innerIso n⁻¹).hom := by
  let _ := hA.smooth
  let _ := hB.isAffineHom
  let _ : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ A.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  obtain ⟨x,rfl⟩ := s.surjective y
  rw [← rationalPoints.map_apply, hg, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self]
  change t (rationalPoints.mapEquiv e x) = n⁻¹ * rationalPoints.mapEquiv e (s x) * _
  rw [h]
  group

end Points

private theorem conjugate_section {K : Type u} [Field K] [IsAlgClosed K]
    (c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F))
    (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) (ha : a ≫ c = c)
    (s : MulAut (rationalPoints ((GroupScheme.baseChange c).obj G)))
    (t : MulAut (rationalPoints ((GroupScheme.baseChange c).obj H)))
    (hs : ∀ {J : GroupScheme (Spec (CommRingCat.of K))}
      (g : J ⟶ (GroupScheme.baseChange c).obj G) (x : rationalPoints J),
      s (rationalPoints.map g x) =
        rationalPoints.map ((GroupScheme.baseChange a).map g ≫ (descentBaseChangeIso c a ha G).hom)
          (baseChangeSectionHom a J x))
    (ht : ∀ {J : GroupScheme (Spec (CommRingCat.of K))}
      (g : J ⟶ (GroupScheme.baseChange c).obj H) (x : rationalPoints J),
      t (rationalPoints.map g x) =
        rationalPoints.map ((GroupScheme.baseChange a).map g ≫ (descentBaseChangeIso c a ha H).hom)
          (baseChangeSectionHom a J x))
    (hG : IsConnectedReductive ((GroupScheme.baseChange c).obj G))
    (hH : IsConnectedReductive ((GroupScheme.baseChange c).obj H))
    (e : (GroupScheme.baseChange c).obj G ≅ (GroupScheme.baseChange c).obj H)
    (n : rationalPoints ((GroupScheme.baseChange c).obj H))
    (h : ∀ x, rationalPoints.mapEquiv e (s x) = n * t (rationalPoints.mapEquiv e x) * n⁻¹) :
    descentConjugate c a ha e.hom =
      e.hom ≫ (((GroupScheme.baseChange c).obj H).innerIso n⁻¹).hom :=
  conjugate_ext hG hH e s t n h _ (conjugate_on_points (GroupScheme.baseChange a)
    (descentBaseChangeIso c a ha G) (descentBaseChangeIso c a ha H) s t
    (baseChangeSectionHom a ((GroupScheme.baseChange c).obj G)) (hs (𝟙 _)) e.hom (ht e.hom))

section ScalarExtension

variable {K : Type u} [Field K] [Algebra F K]

local notation "extF" => GroupScheme.baseChange (baseMap F K)

private theorem natural_section (σ : K ≃ₐ[F] K)
    {J : GroupScheme (Spec (CommRingCat.of K))}
    (g : J ⟶ (extF).obj H) (x : rationalPoints J) :
    rationalConjugate F K H σ (rationalPoints.map g x) =
      rationalPoints.map ((GroupScheme.baseChange (galoisBaseMap F K σ)).map g ≫
        (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H).hom)
        (baseChangeSectionHom (galoisBaseMap F K σ) J x) := by
  apply rationalConjugate_eq_of_fst F K H σ
  rw [rationalPoints.map_apply, rationalPoints.map_apply]
  exact baseChangeSectionHom_comp_descent_fst (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) H g x

private theorem inner_on_schemes [IsAlgClosed K] (σ : K ≃ₐ[F] K)
    (hG : IsConnectedReductive ((extF).obj G)) (hH : IsConnectedReductive ((extF).obj H))
    (e : (extF).obj G ≅ (extF).obj H) (n : rationalPoints ((extF).obj H))
    (h : ∀ x, rationalPoints.mapEquiv e (rationalConjugate F K G σ x) =
      n * rationalConjugate F K H σ (rationalPoints.mapEquiv e x) * n⁻¹) :
    descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) e.hom =
      e.hom ≫ (((extF).obj H).innerIso n⁻¹).hom :=
  conjugate_section (G := G) (H := H) (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) (rationalConjugate F K G σ) (rationalConjugate F K H σ)
    (natural_section (H := G) σ) (natural_section (H := H) σ) hG hH e n h

end ScalarExtension

variable (D : TwistedInnerForm θ L)

/-- The inner descent law, expressed by the canonical descent isomorphisms. -/
theorem conjugate_groupIso (hG : IsConnectedReductive G) (σ : Gal F) :
    conjugate σ D.groupIso.hom = D.groupIso.hom ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm (D.u σ))⁻¹).hom := by
  have hr : IsConnectedReductive (overClosure G) :=
    connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  exact inner_on_schemes (G := G) (H := L.group) σ hr L.reductiveClosure D.groupIso _
    (PinnedTwist.group_descent_on_points D.groupIso D.u D.group_descent σ)

local notation "M" => CommGroupScheme.toGrp (Gm (Spec (CommRingCat.of F)))

/-- The inner discrepancy disappears after postcomposing with a character. -/
theorem conjugate_character (hG : IsConnectedReductive G) (σ : Gal F)
    (f : overClosure L.group ⟶ overClosure M) :
    conjugate σ (D.groupIso.hom ≫ f) = D.groupIso.hom ≫ conjugate σ f := by
  rw [conjugate, descentConjugate_comp]
  rw [show descentConjugate _ _ _ D.groupIso.hom = _ from conjugate_groupIso D hG σ, Category.assoc]
  congr 1
  apply (cancel_mono (Gm.baseChangeIso b).hom).mp
  rw [Category.assoc]
  exact rationalCharacters.comp_innerIso_hom
    (Additive.ofMul (conjugate σ f ≫ (Gm.baseChangeIso b).hom)) _

section CharacteristicZero

variable [CharZero F]

/-- A character written with target the base change of the ground-field
multiplicative group descends precisely when all its conjugates agree. -/
theorem descends_iff (hG : IsConnectedReductive G) (f : overClosure G ⟶ overClosure M) :
    (∃ χ : rationalCharacters G, (GroupScheme.baseChange b).map χ.toMul = f) ↔
      ∀ σ : Gal F, conjugate σ f = f := by
  constructor
  · rintro ⟨χ,rfl⟩ σ
    exact descentConjugate_baseChange _ _ _ _
  intro h
  have : IsAffineHom (M).X.hom := isSplitTorus_gm.isAffineHom
  let _ := hG.isAffineHom
  obtain ⟨g,hg⟩ := Descent.GaloisHom.exists_hom (k := F) (L := AlgebraicClosure F)
    f (fun σ => (descentConjugate_eq_iff _ _ _ _).mp (h σ))
  exact ⟨Additive.ofMul g, hg⟩

theorem descent_iff (hG : IsConnectedReductive G) (f : overClosure L.group ⟶ overClosure M) :
    (∃ χ : rationalCharacters G, (GroupScheme.baseChange b).map χ.toMul = D.groupIso.hom ≫ f) ↔
      ∃ ψ : rationalCharacters L.group, (GroupScheme.baseChange b).map ψ.toMul = f := by
  rw [descends_iff hG, descends_iff L.quasiSplit.isConnectedReductive]
  exact forall_congr' fun σ => by rw [conjugate_character D hG, cancel_epi]

theorem innerDescent (hG : IsConnectedReductive G) : InnerDescent D := by
  apply AddSubgroup.ext
  intro ψ
  let f := ψ.toMul ≫ (Gm.baseChangeIso b).inv
  refine Iff.trans ?_ ((descent_iff D hG f).trans ?_)
  · apply exists_congr
    intro χ
    change transferred D χ = ψ ↔ _
    rw [← Additive.toMul.injective.eq_iff, transferred, AddMonoidHom.comp_apply,
      characterRestrict_apply, rationalCharacters.baseChange_toMul,
      Iso.inv_comp_eq, ← Iso.eq_comp_inv]
    simp only [f, Category.assoc]
  · apply exists_congr
    intro χ
    change _ ↔ rationalCharacters.baseChange b χ = ψ
    rw [← Additive.toMul.injective.eq_iff (a := rationalCharacters.baseChange b χ),
      rationalCharacters.baseChange_toMul, ← Iso.eq_comp_inv]

/-- The canonical integral character equivalence for the inner form, before
passing to invariants. -/
def innerEquiv (hG : IsConnectedReductive G) :
    rationalCharacters G ≃+ rationalCharacters L.group :=
  (AddMonoidHom.ofInjective (transferred_injective D)).trans
    ((AddEquiv.addSubgroupCongr (innerDescent D hG)).trans
      (AddMonoidHom.ofInjective
        (rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) L.group)).symm)

theorem innerEquiv_spec (hG : IsConnectedReductive G) (χ : rationalCharacters G) :
    rationalCharacters.baseChange b (innerEquiv D hG χ) = transferred D χ := by
  let e := AddMonoidHom.ofInjective
    (rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) L.group)
  exact congrArg Subtype.val (e.apply_symm_apply
    ((AddEquiv.addSubgroupCongr (innerDescent D hG))
      (AddMonoidHom.ofInjective (transferred_injective D) χ)))

theorem innerEquiv_twist (hG : IsConnectedReductive G) (χ : rationalCharacters G) :
    innerEquiv D hG (characterRestrict θ.hom χ) =
      characterRestrict L.twist.hom (innerEquiv D hG χ) := by
  apply rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) L.group
  rw [innerEquiv_spec, transferred_twist, rationalCharacters.baseChange_characterRestrict,
    innerEquiv_spec]

/-- Restriction to the twist-invariant integral lattices. -/
def fixedEquiv (hG : IsConnectedReductive G) : Fixed θ ≃+ Fixed L.twist where
  toFun χ := ⟨innerEquiv D hG χ,
    (transfer_fixed_iff D χ _ (innerEquiv_spec D hG χ).symm).mp χ.2⟩
  invFun ψ := ⟨(innerEquiv D hG).symm ψ,
    (transfer_fixed_iff D _ ψ (by rw [← innerEquiv_spec D hG, AddEquiv.apply_symm_apply])).mpr ψ.2⟩
  left_inv χ := Subtype.ext ((innerEquiv D hG).symm_apply_apply χ)
  right_inv ψ := Subtype.ext ((innerEquiv D hG).apply_symm_apply ψ)
  map_add' χ ψ := Subtype.ext (map_add (innerEquiv D hG) χ.val ψ.val)

end CharacteristicZero

section NumberField

variable [NumberField F] (A : EllipticEndoscopy L)

/-- The ambient map takes values in the base changes of the invariant
rational characters of the marked torus, independently of extension. -/
theorem ambient_le (hG : IsConnectedReductive G) : (ambient A D).range ≤ (torus A).range := by
  rintro _ ⟨χ, rfl⟩
  let ψ := fixedEquiv D hG χ
  refine ⟨⟨_, (restriction_fixed_iff A.E.torus ψ).mpr ψ.2⟩, ?_⟩
  exact (ambient_apply A D χ ψ (innerEquiv_spec D hG χ).symm).symm

theorem comparison_of_extensions (hG : IsConnectedReductive G)
    (hx : Extension A.E.torus) (hh : Function.Surjective (characterRestrict A.H.i)) :
    (endoscopic A).range = (ambient A D).range :=
  comparison A D (innerDescent D hG) hx hh

end NumberField

end Langlands.Stabilization.TwistedElliptic.MarkedCharacters
