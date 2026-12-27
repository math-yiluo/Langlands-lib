import Langlands.Stabilization.TwistedElliptic.CriterionHasseChart
import Langlands.GroupScheme.SimplyConnected.HomLift
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.Derived.Functoriality

/-! # Lifting a geometric chart to the simply connected derived covers -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.HasseChart

open GroupScheme GaloisH1

universe u

variable {F : Type u} [Field F]
  {G H J K C D : GroupScheme (Spec (CommRingCat.of F))}
  {d : J ⟶ G} {p : C ⟶ J} {i : K ⟶ H} {q : D ⟶ K}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem lift_hom (hG : IsSimplyConnectedDerivedCover d p)
    (hH : IsSimplyConnectedDerivedCover i q) (f : overClosure G ⟶ overClosure H) :
    ∃ a : overClosure C ⟶ overClosure D, a ≫ (B).map (q ≫ i) = (B).map (p ≫ d) ≫ f := by
  have := hG.isConnectedReductive.isAffineHom
  have := hH.isConnectedReductive.isAffineHom
  have hd : IsDerivedSubgroup ((B).map d) := hG.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  have hi : IsDerivedSubgroup ((B).map i) := hH.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  have hc : IsSimplyConnected (overClosure C) :=
    isSimplyConnectedFieldExtension F (AlgebraicClosure F) C hG.isSimplyConnectedCover.isSimplyConnected
  have hq := hH.isSimplyConnectedCover.isCentralIsogeny.baseChange (toAlgebraicClosure F)
  have hr := hH.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    |>.baseChange_toAlgebraicClosure
  have := hH.isSimplyConnectedCover.isSemisimple.isConnectedReductive.baseChange_toAlgebraicClosure.isAffineHom
  let b := (B).map p ≫ hd.map hi f
  refine ⟨SimplyConnectedHomLift.liftHom b ((B).map q) hq hc hr inferInstance, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, SimplyConnectedHomLift.liftHom_comp]
  dsimp only [b]
  rw [Category.assoc, IsDerivedSubgroup.map_comp, Category.assoc]

private theorem eq_id (hG : IsSimplyConnectedDerivedCover d p) (a : overClosure C ⟶ overClosure C)
    (ha : a ≫ (B).map (p ≫ d) = (B).map (p ≫ d)) : a = 𝟙 _ := by
  have := hG.isConnectedReductive.isAffineHom
  have hd : IsDerivedSubgroup ((B).map d) := hG.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  have : Mono ((B).map d).hom.hom := hd.isRepresentedBy.1
  have hp := hG.isSimplyConnectedCover.isCentralIsogeny.baseChange (toAlgebraicClosure F)
  have hc := hG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    |>.baseChange_toAlgebraicClosure
  apply hp.cancel_of_connectedReductive hc
  rw [Category.id_comp]
  apply Grp.hom_ext
  apply (cancel_mono ((B).map d).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, ← Functor.map_comp, ha]

/-- The geometric isomorphism lifts to the chosen covers on each side. -/
theorem lift_iso (hG : IsSimplyConnectedDerivedCover d p)
    (hH : IsSimplyConnectedDerivedCover i q) (f : overClosure G ≅ overClosure H) :
    ∃ e : overClosure C ≅ overClosure D, e.hom ≫ (B).map (q ≫ i) = (B).map (p ≫ d) ≫ f.hom := by
  obtain ⟨a, ha⟩ := lift_hom hG hH f.hom
  obtain ⟨b, hb⟩ := lift_hom hH hG f.inv
  have hab : a ≫ b = 𝟙 _ := by
    apply eq_id hG
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, f.hom_inv_id, Category.comp_id]
  have hba : b ≫ a = 𝟙 _ := by
    apply eq_id hH
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, f.inv_hom_id, Category.comp_id]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

end Langlands.Stabilization.TwistedElliptic.HasseChart
