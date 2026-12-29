import Langlands.Stabilization.TwistedElliptic.CriterionZKernel
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.SimplyConnected.HomLift
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData

/-! # The Hasse principle on the image of a simply connected derived cover -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {C D G : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D}

/-- The map from the simply connected cover lifts to the derived subgroup
of any z-extension of the ambient group. -/
theorem exists_derived_lift (h : IsSimplyConnectedDerivedCover d π)
    (z : ZExtension G) {D' : GroupScheme (Spec (CommRingCat.of F))} {j : D' ⟶ z.H}
    (hj : IsDerivedSubgroup j) (hD' : IsSimplyConnected D') :
    ∃ r : C ⟶ D', (r ≫ j) ≫ z.p = π ≫ d := by
  have hp : IsCentral (kernelι z.p) := by
    rw [isCentral_iff_range_le_center, z.isZExtension.quotient.2.2.2]
    exact (isCentral_iff_range_le_center _).mp z.isZExtension.central
  have : Surjective z.p.hom.hom.left := z.isZExtension.quotient.2.1
  have hd := h.isDerivedSubgroup
  let f := hj.map hd z.p
  have hf : IsCentralIsogeny f :=
    hj.isCentralIsogeny_map hd z.p z.isZExtension.source_reductive h.isConnectedReductive hp
  have hC := h.isSimplyConnectedCover.isSimplyConnected
  have hred := hD'.isSemisimple.isConnectedReductive
  have : IsAffineHom D.X.hom := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  have hsep : IsSeparated D.X.hom := inferInstance
  refine ⟨SimplyConnectedHomLift.liftHom π f hf hC hred hsep, ?_⟩
  rw [Category.assoc, ← hj.map_comp hd z.p, ← Category.assoc,
    SimplyConnectedHomLift.liftHom_comp]

variable [NumberField F]
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

/-- For a simply connected derived subgroup, local triviality of the image
already implies its global triviality. -/
theorem isTrivial_map_derived (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d)
    (hD : IsSimplyConnected D) (ξ : Cocycle D U) (hl : (ξ.map d).LocallyTrivial) :
    (ξ.map d).IsTrivial := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨T, i, hi⟩ := maximalTorusExistence F G
  obtain ⟨Q, q, hQa, hq, hQ, -⟩ := cocenterQuotientExistence F G D d hG hd
  have : QuasiCompact q.hom.hom.left := inferInstance
  have hrep : (SubgroupFunctor.range d).IsRepresentedBy d := hd.2 ▸ hd.isRepresentedBy
  have : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hD.isSemisimple.isConnectedReductive.smooth
  have : Surjective q.hom.hom.left := hq.2.1
  have hK : IsSimplyConnected (kernel q) := IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hD
  have hs : Surjective (i ≫ q).hom.hom.left :=
    hd.surjective_comp_of_surjective_product i q
      (derivedMaximalTorusProductSurjectivity F G D T d i hG hd hi) hq.2.1
  apply Cocycle.isTrivial_of_isTrivial_map_torus i q hi.1 hQ hs hK _ hl
  refine ⟨1, fun a b => ?_⟩
  rw [MonObj.comp_one, MonObj.comp_one, inv_one, mul_one]
  change (ξ.toFun a b ≫ d.hom.hom) ≫ q.hom.hom = 1
  rw [← mem_range_kernelι_iff, hq.2.2.2]
  exact ⟨ξ.toFun a b, rfl⟩

omit [NumberField F] in
private theorem map_map_eq {D' H : GroupScheme (Spec (CommRingCat.of F))}
    (ξ : Cocycle C U) (r : C ⟶ D') (j : D' ⟶ H) (p : H ⟶ G) (e : (r ≫ j) ≫ p = π ≫ d) :
    ((ξ.map r).map j).map p = ξ.map (π ≫ d) := by
  rw [← e]
  suffices ∀ c₁ c₂ : Cocycle G U, (∀ {Z} (a b : Z ⟶ U), c₁.toFun a b = c₂.toFun a b) → c₁ = c₂ by
    apply this
    intro Z a b
    simp only [Cocycle.map, Grp.comp_hom_hom, Category.assoc]
  rintro ⟨x, _, _⟩ ⟨y, _, _⟩ he
  congr
  funext Z a b
  exact he a b

/-- A class represented by a cocycle in the simply connected derived cover
is trivial in the ambient group as soon as it is locally trivial there. -/
theorem isTrivial_map_cover (h : IsSimplyConnectedDerivedCover d π)
    (ξ : Cocycle C U) (hl : (ξ.map (π ≫ d)).LocallyTrivial) :
    (ξ.map (π ≫ d)).IsTrivial := by
  obtain ⟨z⟩ := zExtensionExistence F G h.isConnectedReductive
  obtain ⟨D', j, hj, hD'⟩ := z.isZExtension.derived_simplyConnected
  obtain ⟨r, hr⟩ := exists_derived_lift h z hj hD'
  have e := map_map_eq ξ r j z.p hr
  rw [← e] at hl ⊢
  have hl' := zExtension_locallyTrivial z ((ξ.map r).map j) hl
  exact (isTrivial_map_derived z.isZExtension.source_reductive hj hD' (ξ.map r) hl').map z.p

end Langlands.Stabilization.TwistedElliptic.Adelic
