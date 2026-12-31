import Langlands.Stabilization.TwistedElliptic.InnerCocenterTransport
import Langlands.Stabilization.TwistedElliptic.RealCentralLift
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # The Hasse kernel order for connected reductive groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (c : Cocenter F G)

section Transport

variable (d : QuasiSplitInnerForm G)

include hG in
/-- Simple connectedness of the derived group passes to the quasi-split model. -/
theorem simplyConnectedDerived_model (h : HasSimplyConnectedDerivedGroup G) :
    HasSimplyConnectedDerivedGroup d.model := by
  obtain ⟨D, i, hi, hsc⟩ := h
  let hM := d.isQuasiSplit.isConnectedReductive
  let a := chosenChoice F d.model hM
  have ha := a.isCover.isDerivedSubgroup
  have := hM.isAffineHom
  have := hG.isAffineHom
  refine ⟨a.derived, a.derivedInclusion, ha, ?_⟩
  apply (isSimplyConnected_fieldExtension_iff (K := d.carrier) _).mp
  have he := (ha.baseChange_algebra d.carrier).comp_iso_via_comap d.localIso.toBaseChangeIso
  exact GroupScheme.IsSimplyConnected.of_iso (he.iso (hi.baseChange_algebra d.carrier))
    (isSimplyConnectedFieldExtension F d.carrier D hsc)

include hG in
private theorem smooth_cocenter_projection : Smooth c.quotient.hom.hom.left := by
  let a := chosenChoice F G hG
  have ha := a.isCover.isDerivedSubgroup
  have := hG.isAffineHom
  have := c.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine c.torus.X.left := isAffine_of_isAffineHom c.torus.X.hom
  have : IsAffineHom c.quotient.hom.hom.left := isAffineHom_of_isAffine _
  exact c.isQuotient.smooth_of_smooth_kernel ha.isRepresentedBy
    (derivedSubgroupSemisimple F G a.derived a.derivedInclusion hG ha).isConnectedReductive.smooth

include hG in
/-- Transport to the model preserves the full fppf cocenter quotient. -/
theorem isQuotient_model (r : InnerCocenterTransport d c.quotient) :
    RelativeRoot.IsFppfQuotient (derivedSubgroup d.model) r.projection := by
  let b := algebraBaseMap F d.carrier
  let L := GroupScheme.baseChange b
  let e : L.obj d.model ≅ L.obj G := d.localIso.toBaseChangeIso
  have he : L.map r.projection = e.hom ≫ L.map c.quotient := r.baseChange_eq
  obtain ⟨hs, hf, hc⟩ := fieldExtension_fpqc F d.carrier
  have : Surjective b := hs
  have : Flat b := hf
  have : QuasiCompact b := hc
  have : IsIso e.hom.hom.hom.left :=
    ((Grp.forget (Over (Spec (CommRingCat.of d.carrier)))) ⋙ Over.forget _).map_isIso e.hom
  have := smooth_cocenter_projection hG c
  have := c.isQuotient.2.1
  have : Smooth (L.map c.quotient).hom.hom.left :=
    MorphismProperty.of_isPullback (overBaseChange_isPullback b c.quotient.hom.hom).flip inferInstance
  have : Surjective (L.map c.quotient).hom.hom.left :=
    MorphismProperty.of_isPullback (overBaseChange_isPullback b c.quotient.hom.hom).flip inferInstance
  have : Smooth r.projection.hom.hom.left := by
    apply smooth_overHom_of_baseChange b r.projection.hom.hom
    change Smooth (L.map r.projection).hom.hom.left
    rw [he, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have : Surjective r.projection.hom.hom.left := by
    apply surjective_overHom_of_baseChange b r.projection.hom.hom
    change Surjective (L.map r.projection).hom.hom.left
    rw [he, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hkernel : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι r.projection))
      r.projection := ⟨inferInstance, inferInstance, inferInstance, rfl⟩
  refine ⟨hkernel.1, hkernel.2.1, hkernel.2.2.1, ?_⟩
  let hM := d.isQuasiSplit.isConnectedReductive
  let a := chosenChoice F d.model hM
  have := hM.isAffineHom
  have := hG.isAffineHom
  have : IsAffineHom b := inferInstanceAs (IsAffineHom (algebraBaseMap F d.carrier))
  apply SubgroupFunctor.eq_of_isRepresentedBy_baseChange_eq b
    (i := kernelι r.projection) ⟨inferInstance, rfl⟩ a.isCover.isDerivedSubgroup.isRepresentedBy
  rw [← (hkernel.baseChange b).2.2.2, derivedSubgroup_baseChange_eq_of_field,
    ← derivedSubgroup_comap_iso e, ← derivedSubgroup_baseChange_eq_of_field b G,
    ← (c.isQuotient.baseChange b).2.2.2, he]
  ext V x
  change x ∈ (SubgroupFunctor.range (kernelι (e.hom ≫ L.map c.quotient))).carrier V ↔
    x ≫ e.hom.hom.hom ∈ (SubgroupFunctor.range (kernelι (L.map c.quotient))).carrier V
  rw [mem_range_kernelι_iff, mem_range_kernelι_iff, Grp.comp_hom_hom, Category.assoc]

end Transport

variable [NumberField F]

include hG in
/-- The real-place lifting criterion for the inner form follows from the
central lift on the quasi-split model and compatibility of the two projections. -/
theorem shaOrder_of_simplyConnectedDerived (h : HasSimplyConnectedDerivedGroup G) :
    HasShaOrder hG := by
  obtain ⟨c⟩ := nonempty_cocenter F G hG
  obtain ⟨d⟩ := quasiSplitInnerFormExistence F G hG
  obtain ⟨r⟩ := nonempty_innerCocenterTransport d c.quotient
  let m : Cocenter F d.model := ⟨c.torus, r.projection, c.isTorus, isQuotient_model hG c d r⟩
  apply (shaOrder_iff_real_cocenter_lift hG c h).mpr
  intro ξ hξ
  obtain ⟨l⟩ := nonempty_realCentralLift m d.isQuasiSplit (simplyConnectedDerived_model hG d h) ξ hξ
  obtain ⟨f, hf⟩ := r.exists_compatible l.inclusion l.central
  have hp : ξ.Cohomologous (l.lift.map (l.inclusion ≫ r.projection)) := l.projects
  rw [← hf] at hp
  refine ⟨l.lift.map f, l.real.map f, ?_⟩
  obtain ⟨g, hg⟩ := hp
  refine ⟨g, fun a b => ?_⟩
  simpa only [Cocycle.map, Grp.comp_hom_hom, Category.assoc] using hg a b

/-- The Hasse kernel and the dual centre localization kernel have the same
order for every connected reductive group over a number field. -/
theorem shaOrder_of_connectedReductive : HasShaOrder hG := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  exact (shaOrder_iff_zExtension z hG).mpr
    (shaOrder_of_simplyConnectedDerived z.isZExtension.source_reductive
      z.isZExtension.derived_simplyConnected)

/-- For a simply connected derived group the cocenter projection induces
an equivalence on the Hasse kernels. -/
def cocenterHasseEquiv (hG : IsConnectedReductive G) (c : Cocenter F G)
    (h : HasSimplyConnectedDerivedGroup G) :
    NumberFieldHasseKernel F G ≃ NumberFieldHasseKernel F c.torus.toGrp :=
  Equiv.ofBijective (NumberFieldHasseKernel.map c.quotient) ⟨hasse_injective_cocenter hG c h,
    (shaOrder_iff_surjective_cocenter hG c h).mp (shaOrder_of_connectedReductive hG)⟩

theorem cocenterHasseEquiv_apply (h : HasSimplyConnectedDerivedGroup G)
    (x : NumberFieldHasseKernel F G) :
    cocenterHasseEquiv hG c h x = NumberFieldHasseKernel.map c.quotient x := rfl

end Langlands.Stabilization.TwistedElliptic
