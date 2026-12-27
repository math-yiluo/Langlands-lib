import Langlands.Stabilization.TwistedElliptic.StableModelResolution
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection
import Langlands.GroupScheme.Reductive.NormalUnipotentRadicalIntersectionReduction
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit

/-! # The toral subgroup of a resolution and its preimage on the derived cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- The group scheme representing the subgroup `S` in the torus resolution. -/
abbrev toralPart : CommGroupScheme (Spec (CommRingCat.of F)) :=
  CommGroupScheme.kernel (Additive.ofMul R.v : R.T ⟶ R.V)

theorem toralPart_range : SubgroupFunctor.range (GroupScheme.kernelι R.v ≫ R.t) = R.S := by
  rw [range_comp_eq_inf _ _ R.S R.quotient.2.2.2]
  apply SubgroupFunctor.ext
  intro U
  ext x
  exact and_iff_right_of_imp (fun hx => R.contains U hx)

private theorem toralPart_factor :
    ∃ f : R.toralPart.toGrp ⟶ I, f ≫ i = GroupScheme.kernelι R.v ≫ R.t := by
  have : Mono i.hom.hom := R.closed.mono_overHom
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have : Mono (GroupScheme.kernelι R.v ≫ R.t).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  apply SubgroupFunctor.exists_factor_of_range_le
  rw [R.toralPart_range]
  exact fun _ _ hx => hx.1

/-- Inclusion of the toral subgroup in the group being resolved. -/
def toralPartι : R.toralPart.toGrp ⟶ I := R.toralPart_factor.choose

theorem toralPartι_comp : R.toralPartι ≫ i = GroupScheme.kernelι R.v ≫ R.t :=
  R.toralPart_factor.choose_spec

theorem toralPartι_closed : IsClosedSubgroup R.toralPartι := by
  apply IsClosedSubgroup.of_comp R.closed
  rw [R.toralPartι_comp]
  have : IsAffineHom R.V.toGrp.X.hom := R.torusV.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsClosedImmersion R.t.hom.hom.left := R.maxT.2.1
  change IsClosedImmersion ((GroupScheme.kernelι R.v).hom.hom.left ≫ R.t.hom.hom.left)
  infer_instance

/-- The map from the simply connected derived cover into the original group. -/
def derivedMap : R.CI ⟶ I := R.πI ≫ R.dI ≫ identityComponentι I

theorem range_toralPartι :
    SubgroupFunctor.range R.toralPartι = torusCentralizer (R.s ≫ R.derivedMap) := by
  have : Mono i.hom.hom := R.closed.mono_overHom
  rw [← range_comp_comap_of_mono R.toralPartι i, R.toralPartι_comp, R.toralPart_range,
    torusCentralizer_eq_comap_of_mono _ i, torusCentralizer_eq_centralizer_range]
  apply SubgroupFunctor.ext
  intro U
  ext x
  exact and_iff_right (show x ≫ i.hom.hom ∈ (SubgroupFunctor.range i).carrier U from ⟨x,rfl⟩)

theorem center_le_toralPart : center I ≤ SubgroupFunctor.range R.toralPartι := by
  rw [R.range_toralPartι]
  exact center_le_torusCentralizer _

/-- The inverse image of the full toral subgroup on the cover is exactly
its chosen maximal torus, on every test scheme. -/
theorem toralPart_comap_derived :
    (SubgroupFunctor.range R.toralPartι).comap R.derivedMap = SubgroupFunctor.range R.s := by
  have : Mono R.dI.hom.hom := R.coverI.isDerivedSubgroup.isRepresentedBy.1
  have : Mono (identityComponentι I).hom.hom := Over.mono_of_mono_left _
  have : Mono (R.dI ≫ identityComponentι I).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
  have hc := R.coverI.isSimplyConnectedCover
  rw [R.range_toralPartι, derivedMap, ← Category.assoc R.s R.πI,
    SubgroupFunctor.comap_comp R.πI (R.dI ≫ identityComponentι I),
    torusCentralizer_comp_comap_of_mono, hc.isCentralIsogeny.torusCentralizer_comap R.maxSsc.1]
  exact maximalTorusCentralizer F R.CI hc.isSimplyConnected.isSemisimple.isConnectedReductive
    R.Ssc R.s R.maxSsc

private theorem derivedTorus_zero :
    (Additive.ofMul (R.f ≫ R.r) : R.Ssc ⟶ R.T) ≫ (Additive.ofMul R.v : R.T ⟶ R.V) = 0 := by
  apply CommGroupScheme.hom_ext_points
  intro U x
  rw [comp_groupHom_zero]
  change x ≫ ((R.f ≫ R.r) ≫ R.v).hom.hom = 1
  rw [Category.assoc, Grp.comp_hom_hom]
  exact R.complex U x

/-- The cover torus mapping to the toral subgroup. -/
def derivedTorus : R.Ssc.toGrp ⟶ R.toralPart.toGrp :=
  CommGroupScheme.groupHom (CommGroupScheme.kernelLift _ _ R.derivedTorus_zero)

theorem derivedTorus_kernelι : R.derivedTorus ≫ GroupScheme.kernelι R.v = R.f ≫ R.r :=
  congrArg CommGroupScheme.groupHom (CommGroupScheme.kernelLift_ι _ _ R.derivedTorus_zero)

theorem derivedTorus_comp : R.derivedTorus ≫ R.toralPartι = R.s ≫ R.derivedMap := by
  have : Mono i.hom.hom := R.closed.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  simp only [← Grp.comp_hom_hom]
  rw [Category.assoc, R.toralPartι_comp, ← Category.assoc, R.derivedTorus_kernelι,
    Category.assoc R.f R.r, R.r_spec, ← Category.assoc R.f R.tsc, R.f_spec,
    Category.assoc R.s R.lift, R.square]
  simp only [derivedMap, Category.assoc]

end Langlands.Stabilization.TwistedElliptic.TorusResolution
