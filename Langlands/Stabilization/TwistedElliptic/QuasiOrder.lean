import Langlands.Stabilization.TwistedElliptic.ZCocenter
import Langlands.Stabilization.TwistedElliptic.TorusTransferRegular
import Langlands.Stabilization.Elliptic.RegularClassCountProof
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.CentralIsogeny.TorusLift
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.Geometry.Building.Kottwitz.ReductiveMapStructuralReduction

/-! # Hasse classes of quasi-split groups via the cocenter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] {G D : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (c : Cocenter F G) {d : D ⟶ G}

section Tori

variable {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {s : S.toGrp ⟶ D} {t : T.toGrp ⟶ G} {f : S.toGrp ⟶ T.toGrp}

/-- A maximal torus of the derived group accounts for the whole kernel on any
ambient maximal torus containing it, on arbitrary test schemes. -/
theorem kernel_cocenter_restriction (hD : IsConnectedReductive D) (hd : IsDerivedSubgroup d)
    (hs : IsMaximalTorus s) (ht : IsMaximalTorus t) (hf : f ≫ t = s ≫ d) :
    SubgroupFunctor.range (kernelι (t ≫ c.quotient)) = SubgroupFunctor.range f := by
  have hq : SubgroupFunctor.range (kernelι c.quotient) = SubgroupFunctor.range d :=
    c.isQuotient.2.2.2.trans hd.2.symm
  have hm : Mono d.hom.hom := hd.1.mono_overHom
  have hn : Mono t.hom.hom := ht.2.1.mono_overHom
  have he : f.hom.hom ≫ t.hom.hom = s.hom.hom ≫ d.hom.hom :=
    congrArg (fun g => g.hom.hom) hf
  ext U x
  rw [mem_range_kernelι_iff, Grp.comp_hom_hom, ← Category.assoc,
    ← mem_range_kernelι_iff, hq]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    have hyc : y ∈ (torusCentralizer s).carrier U := by
      intro V a z
      apply (commute_iff_eq _ _).mpr
      apply (cancel_mono d.hom.hom).mp
      rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, hy, ← he,
        ← Category.assoc, ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
    rw [maximalTorusCentralizer F D hD S s hs] at hyc
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hyc
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨z, (cancel_mono t.hom.hom).mp ?_⟩
    rw [Category.assoc, he, ← Category.assoc, hz, hy]
  · intro hx
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨z ≫ s.hom.hom, by rw [Category.assoc, ← he, Category.assoc]⟩

include hG in
theorem isZExtension_cocenter_restriction (hD : IsConnectedReductive D) (hd : IsDerivedSubgroup d)
    (hs : IsMaximalTorus s) (hS : IsInducedTorus S) (ht : IsMaximalTorus t)
    (hf : f ≫ t = s ≫ d) : IsZExtension f (t ≫ c.quotient) := by
  let hT := ht.1.isConnectedReductive_of_fieldSplitting
  let hC := c.isTorus.isConnectedReductive_of_fieldSplitting
  have hcl : IsClosedSubgroup f := IsClosedSubgroup.of_comp ht.2.1 (hf.symm ▸ hs.2.1.comp hd.1)
  have := hC.isAffineHom
  have hsurj := hd.surjective_comp_of_surjective_product t c.quotient
    (derivedMaximalTorusProductSurjectivity F G D T d t hG hd ht) c.isQuotient.2.1
  refine ⟨hS, hcl, ?_, ⟨ht.1.flat_of_surjective_hom c.isTorus _ hsurj, hsurj, ?_,
    kernel_cocenter_restriction c hD hd hs ht hf⟩, hT, hC,
    hasSimplyConnectedDerivedGroup_of_commutative T hT⟩
  · intro U x
    rw [mem_center]
    intro V a y
    exact mul_comm _ _
  · have := hC.smooth
    have := hT.smooth
    have : IsLocallyNoetherian c.torus.toGrp.X.left :=
      LocallyOfFiniteType.isLocallyNoetherian c.torus.toGrp.X.hom
    have : LocallyOfFiniteType (t ≫ c.quotient).hom.hom.left := by
      have : LocallyOfFiniteType ((t ≫ c.quotient).hom.hom.left ≫ c.torus.toGrp.X.hom) := by
        rw [Over.w]
        infer_instance
      exact locallyOfFiniteType_of_comp _ c.torus.toGrp.X.hom
    infer_instance

end Tori

include hG in
/-- Restricting to a maximal torus extending a Borel torus of the derived
group gives a z-extension of the cocenter. -/
theorem exists_cocenter_torus_zExtension (hd : IsDerivedSubgroup d)
    (hsc : IsSimplyConnected D) (hqs : IsQuasiSplit D) :
    ∃ (T S : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G) (f : S.toGrp ⟶ T.toGrp),
      IsMaximalTorus t ∧ IsZExtension f (t ≫ c.quotient) := by
  obtain ⟨B, b, hb⟩ := hqs.exists_isGeometricBorelSubgroup
  obtain ⟨S, i, hi⟩ := StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel
    hqs.isConnectedReductive hb
  have := hqs.isConnectedReductive.isAffineHom
  have := hqs.isConnectedReductive.smooth
  have hS := isInducedTorus_of_borelMaximalTorus hsc b hb i hi
  have := hG.smooth
  have := hG.isAffineHom
  obtain ⟨T, t, ht, f, hf⟩ := exists_maximalTorus_extension_of_finiteType G
    ((i ≫ b) ≫ d) hi.1 (hi.2.1.comp hd.1)
  exact ⟨T, S, t, f, ht, isZExtension_cocenter_restriction hG c hqs.isConnectedReductive
    hd hi hS ht hf⟩

/-- The induced map of derived groups is a central isogeny. -/
theorem quasiSplit_zDerived (hqs : IsQuasiSplit G) (z : ZExtension G)
    {E : GroupScheme (Spec (CommRingCat.of F))} {e : E ⟶ z.H} (he : IsDerivedSubgroup e) :
    IsQuasiSplit E := by
  let a := chosenChoice F G hqs.isConnectedReductive
  have hH := z.isZExtension.source_reductive
  have : Surjective z.p.hom.hom.left := z.isZExtension.quotient.2.1
  have hc : IsCentral (kernelι z.p) := by
    rw [isCentral_iff_range_le_center, z.isZExtension.quotient.2.2.2,
      ← isCentral_iff_range_le_center]
    exact z.isZExtension.central
  have hp := he.isCentralIsogeny_map a.isCover.isDerivedSubgroup z.p hH
    hqs.isConnectedReductive hc
  exact centralIsogenyQuasiSplitLift F E a.derived _ hp
    (derivedSubgroupSemisimple F z.H E e hH he).isConnectedReductive
    (TorusTransfer.isQuasiSplit_derived hqs a.isCover.isDerivedSubgroup)

variable [NumberField F]

include hG in
theorem bijective_cocenter_of_quasiSplit_derived (hd : IsDerivedSubgroup d)
    (hsc : IsSimplyConnected D) (hqs : IsQuasiSplit D) :
    Function.Bijective (NumberFieldHasseKernel.map (F := F) c.quotient) := by
  obtain ⟨T, S, t, f, -, hz⟩ := exists_cocenter_torus_zExtension hG c hd hsc hqs
  let z : ZExtension c.torus.toGrp := ⟨S, T.toGrp, f, t ≫ c.quotient, hz⟩
  refine ⟨hasse_injective_cocenter hG c ⟨D, d, hd, hsc⟩, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := (bijective_hasse_zExtension z).surjective x
  exact ⟨NumberFieldHasseKernel.map t y, (hasseKernel_map_comp t c.quotient y).symm.trans hy⟩

/-- The actual projection on torsor classes for simply connected quasi-split derived group. -/
def cocenterHasseEquivOfQuasiSplitDerived (hG : IsConnectedReductive G) (c : Cocenter F G)
    (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D) (hqs : IsQuasiSplit D) :
    NumberFieldHasseKernel F G ≃ NumberFieldHasseKernel F c.torus.toGrp :=
  Equiv.ofBijective _ (bijective_cocenter_of_quasiSplit_derived hG c hd hsc hqs)

theorem bijective_zCocenter_of_quasiSplit (hqs : IsQuasiSplit G) (z : ZExtension G)
    (t : Cocenter F z.H) :
    Function.Bijective (NumberFieldHasseKernel.map (F := F) t.quotient) := by
  obtain ⟨E, e, he, hsc⟩ := z.isZExtension.derived_simplyConnected
  exact bijective_cocenter_of_quasiSplit_derived z.isZExtension.source_reductive t he hsc
    (quasiSplit_zDerived hqs z he)

/-- Lift a class through the extension, then project to its cocenter. -/
def zCocenterHasseEquivOfQuasiSplit (hqs : IsQuasiSplit G) (z : ZExtension G)
    (t : Cocenter F z.H) : NumberFieldHasseKernel F G ≃ NumberFieldHasseKernel F t.torus.toGrp :=
  (zExtensionHasseEquiv z).symm.trans
    (Equiv.ofBijective _ (bijective_zCocenter_of_quasiSplit hqs z t))

theorem zCocenterHasseEquivOfQuasiSplit_apply (hqs : IsQuasiSplit G) (z : ZExtension G)
    (t : Cocenter F z.H) (x : NumberFieldHasseKernel F G) :
    zCocenterHasseEquivOfQuasiSplit hqs z t x = zCocenterEmbedding z t x := rfl

theorem shaOrder_of_quasiSplit (hqs : IsQuasiSplit G) :
    HasShaOrder hqs.isConnectedReductive := by
  obtain ⟨z⟩ := zExtensionExistence F G hqs.isConnectedReductive
  obtain ⟨t⟩ := nonempty_cocenter F z.H z.isZExtension.source_reductive
  exact (shaOrder_iff_surjective_zCocenter hqs.isConnectedReductive z t).mpr
    (bijective_zCocenter_of_quasiSplit hqs z t).surjective

end Langlands.Stabilization.TwistedElliptic
