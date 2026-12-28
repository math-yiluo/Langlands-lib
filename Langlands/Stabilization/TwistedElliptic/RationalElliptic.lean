import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.RationalInnerComparison
import Langlands.Stabilization.TwistedElliptic.TwistedSplitTransport
import Langlands.Stabilization.TwistedElliptic.SpecialCentralDescent

/-! # Ellipticity under the comparison associated with a rational prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer InnerComparison TwistedSplitTransport

universe u

section

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- If the inclusions correspond under a square and the split tori in the
subgroups correspond, their composites into the ambient groups correspond. -/
private theorem comp_square {i : I ⟶ G} {j : J ⟶ H} {e : overClosure G ≅ overClosure H}
    {f : overClosure I ≅ overClosure J} (hf : f.hom ≫ (B).map j = (B).map i ≫ e.hom)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ I} {b : A.toGrp ⟶ J}
    (hab : (B).map a ≫ f.hom = (B).map b) :
    (B).map (a ≫ i) ≫ e.hom = (B).map (b ≫ j) := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← hf, ← Category.assoc, hab]

end

set_option maxHeartbeats 800000 in
theorem rationalElliptic_of_transfer
    (central : ∀ {F : Type u} [Field F] [NumberField F]
      {G H : GroupScheme (Spec (CommRingCat.of F))}
      [Smooth G.X.hom] [IsAffineHom G.X.hom] [Smooth H.X.hom] [IsAffineHom H.X.hom]
      (e : overClosure G ≅ overClosure H),
      (∀ σ : Gal F, ∃ c : Geom H, ∀ g : Geom G,
        geomIso e (σ • g) = c * (σ • geomIso e g) * c⁻¹) →
      ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ G),
        IsCentralSplitTorus a → ∃ b : A.toGrp ⟶ H, IsCentralSplitTorus b ∧
          (GroupScheme.baseChange (toAlgebraicClosure F)).map a ≫ e.hom =
          (GroupScheme.baseChange (toAlgebraicClosure F)).map b)
    (split : ∀ {F : Type u} [Field F] [NumberField F]
      {G H : GroupScheme (Spec (CommRingCat.of F))}
      [Smooth G.X.hom] [IsAffineHom G.X.hom] [Smooth H.X.hom] [IsAffineHom H.X.hom]
      (e : overClosure G ≅ overClosure H),
      (∀ σ : Gal F, ∃ c : Geom H, ∀ g : Geom G,
        geomIso e (σ • g) = c * (σ • geomIso e g) * c⁻¹) →
      ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ G),
        IsSplitComponent a → ∃ b : A.toGrp ⟶ H, IsSplitComponent b ∧
          (GroupScheme.baseChange (toAlgebraicClosure F)).map a ≫ e.hom =
          (GroupScheme.baseChange (toAlgebraicClosure F)).map b) :
    RationalEllipticStatement.{u} := by
  intro F _ _ G hG θ L D q M p w hd
  let e := D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)
  have h : InnerComparison (stableι hG θ p) q e := hd.translatedComparison
  have hi : IsClosedSubgroup (stableι hG θ p) := StableIndexCount.stableι_closed _ _ _
  obtain ⟨f, hf, hfgal⟩ := h.subgroupIso hi M
  have hegal : ∀ σ : Gal F, ∃ c : Geom L.group, ∀ g : Geom G,
      geomIso e (σ • g) = c * (σ • geomIso e g) * c⁻¹ := by
    obtain ⟨d, _, hd'⟩ := h.2.2.1
    exact fun σ => ⟨d σ, hd' σ⟩
  have hL := L.quasiSplit.isConnectedReductive
  let := hG.smooth
  let := hG.isAffineHom
  let := hL.smooth
  let := hL.isAffineHom
  constructor
  · rintro ⟨_, A, a, ha, ht⟩
    obtain ⟨b, hb, hab⟩ := split f hfgal a ha
    refine ⟨A, b, hb, ?_⟩
    exact transport hG e (central e hegal) (central e.symm (reverse_discrepancy e hegal))
      (fun _ b _ hb => fixed_iff D w _ b hb) (comp_square hf hab) ht
  · rintro ⟨A, b, hb, ht⟩
    obtain ⟨a, ha, hba⟩ := split f.symm (reverse_discrepancy f hfgal) b hb
    refine ⟨hd.2.2.1, A, a, ha, ?_⟩
    have hf' : f.symm.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map
        (stableι hG θ p) = (GroupScheme.baseChange (toAlgebraicClosure F)).map M.i ≫ e.symm.hom := by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, hf,
        Category.assoc, e.hom_inv_id, Category.comp_id]
    refine transport hL e.symm (central e.symm (reverse_discrepancy e hegal))
      (central e hegal) ?_ (comp_square hf' hba) ht
    intro C b' a' hbc _ hba'
    apply Iff.symm
    apply fixed_iff D w a' b' hbc
    rw [← hba', Category.assoc]
    exact (congrArg (fun g => (GroupScheme.baseChange (toAlgebraicClosure F)).map b' ≫ g)
      e.inv_hom_id).trans (Category.comp_id _)

theorem rationalElliptic : RationalEllipticStatement.{u} := by
  apply rationalElliptic_of_transfer
  · intro F _ _ G H _ _ _ _ e h A a ha
    obtain ⟨b, hb, he⟩ := centralSplitTorus e h ha
    exact ⟨b, hb, he.symm⟩
  · intro F _ _ G H _ _ _ _ e h A a ha
    obtain ⟨b, hb, he⟩ := splitComponent e h ha
    exact ⟨b, hb, he.symm⟩

end Langlands.Stabilization.TwistedElliptic
