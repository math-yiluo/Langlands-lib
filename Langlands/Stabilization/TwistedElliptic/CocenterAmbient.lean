import Langlands.Stabilization.TwistedElliptic.CocenterComplex
import Langlands.Stabilization.TwistedElliptic.CocenterSha
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.CentralIsogeny.TorusLift
import Langlands.GroupScheme.Torus.CentralizerSmooth
import Langlands.GroupScheme.SimplyConnected.CommutativeDerivedCoverConstruction
import Langlands.GroupScheme.Derived.CommutativeTriviality

/-! # The ambient cohomology of a reductive group with simply connected derived group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CocenterIntegration

open GroupScheme Adelic InnerAbCore

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
  {S T Q : CommGroupScheme (Spec (CommRingCat.of F))}
  {B D H : GroupScheme (Spec (CommRingCat.of F))}

private theorem class_exact {r : S.toGrp ⟶ T.toGrp} {q : T.toGrp ⟶ Q.toGrp}
    (hs : IsTorus S.toGrp) (ht : IsTorus T.toGrp) (hu : IsTorus Q.toGrp)
    (hr : IsClosedSubgroup r) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range r) q) :
    Function.Injective (classMap r) ∧ Function.Surjective (classMap q) ∧
    ∀ x, classMap q x = 1 ↔ x ∈ (classMap r).range := by
  have hT := ht.isConnectedReductive_of_fieldSplitting
  have hQ := hu.isConnectedReductive_of_fieldSplitting
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H t =>
    exact (QuotientGroup.eq_one_iff t).mpr
      (RationalGeometric.diagonal_of_map hr ((QuotientGroup.eq_one_iff (wideMap r t)).mp hx))
  · intro x
    induction x using QuotientGroup.induction_on with
    | H v =>
    obtain ⟨t,rfl⟩ := wide_lift hr hq hs.isConnectedReductive_of_fieldSplitting hT hQ v
    exact ⟨proj T t, rfl⟩
  · intro x
    constructor
    · induction x using QuotientGroup.induction_on with
      | H t =>
      intro hx
      obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff (wideMap q t)).mp hx
      obtain ⟨b, hb⟩ := geom_lift hq hT hQ y
      have hk : wideMap q (t * (diagonal T.toGrp b)⁻¹) = 1 := by
        rw [map_mul, map_inv, InnerAbCore.wideMap_diagonal, hb, hy, mul_inv_cancel]
      obtain ⟨s, hs'⟩ := (wide_kernel_iff hq _).mpr hk
      refine ⟨proj S s, ?_⟩
      change proj T (wideMap r s) = proj T t
      have he : proj T (diagonal T.toGrp b) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩
      rw [hs', map_mul, map_inv, he, inv_one, mul_one]
    · rintro ⟨s,rfl⟩
      induction s using QuotientGroup.induction_on with
      | H s =>
      change proj Q (wideMap q (wideMap r s)) = 1
      rw [wide_kernel hq, map_one]

section Restriction

variable [Smooth B.X.hom] [IsAffineHom B.X.hom] (R : TorusResolution (𝟙 B))

omit [NumberField F] in
private theorem restrict (hB : IsConnectedReductive B) (hD : IsSimplyConnected R.DG)
    (q : B ⟶ Q.toGrp) (hQ : IsTorus Q.toGrp) (hs : Surjective q.hom.hom.left)
    (hk : SubgroupFunctor.range (kernelι q) = derivedSubgroup B) :
    IsClosedSubgroup R.r ∧
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range R.r) (R.t ≫ q) := by
  have hd := R.coverG.isDerivedSubgroup
  have hc := R.coverG.isSimplyConnectedCover
  have : IsIso R.πG := hD.central_isogeny_isIso R.CG R.πG
    hc.isSimplyConnected.isSemisimple hc.isCentralIsogeny
  have hcl : IsClosedSubgroup (R.πG ≫ R.dG) :=
    (IsClosedSubgroup.of_iso (asIso R.πG)).comp hd.1
  have hr : IsClosedSubgroup R.r := by
    apply IsClosedSubgroup.of_comp R.maxT.2.1
    rw [R.r_spec]
    exact R.maxTsc.2.1.comp hcl
  have := hQ.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hsurj := hd.surjective_comp_of_surjective_product R.t q
    (derivedMaximalTorusProductSurjectivity F B R.DG R.T R.dG R.t hB hd R.maxT) hs
  refine ⟨hr, R.maxT.1.flat_of_surjective_hom hQ _ hsurj, hsurj, ?_, ?_⟩
  · have := hQ.smooth
    have := R.maxT.1.smooth
    have : IsLocallyNoetherian Q.toGrp.X.left :=
      LocallyOfFiniteType.isLocallyNoetherian Q.toGrp.X.hom
    have : LocallyOfFiniteType (R.t ≫ q).hom.hom.left := by
      have : LocallyOfFiniteType ((R.t ≫ q).hom.hom.left ≫ Q.toGrp.X.hom) := by
        rw [Over.w]
        infer_instance
      exact locallyOfFiniteType_of_comp _ Q.toGrp.X.hom
    infer_instance
  · have hkg : SubgroupFunctor.range (kernelι q) = SubgroupFunctor.range (R.πG ≫ R.dG) :=
      hk.trans (hd.2.symm.trans (SubgroupFunctor.range_precomp_iso (asIso R.πG) R.dG).symm)
    have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
    have he : R.r.hom.hom ≫ R.t.hom.hom = R.tsc.hom.hom ≫ (R.πG ≫ R.dG).hom.hom :=
      congrArg (fun g => g.hom.hom) R.r_spec
    ext U x
    rw [mem_range_kernelι_iff, Grp.comp_hom_hom, ← Category.assoc,
      ← mem_range_kernelι_iff, hkg]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
      have hy' : y ∈ ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).carrier U :=
        ⟨x,hy.symm⟩
      rw [← R.preimage] at hy'
      obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp hy'
      refine SubgroupFunctor.mem_range.mpr ⟨z, (cancel_mono R.t.hom.hom).mp ?_⟩
      rw [Category.assoc, he, ← Category.assoc, hz, hy]
    · intro hx
      obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      exact SubgroupFunctor.mem_range.mpr ⟨z ≫ R.tsc.hom.hom,
        by rw [Category.assoc, ← he, Category.assoc]⟩

end Restriction

private def single (Q : CommGroupScheme (Spec (CommRingCat.of F))) : CoeffComplex (Gal F) where
  A := PUnit.{u+1}
  B := Classes Q
  C := PUnit.{u+1}
  α := 1
  β := classAction Q
  «γ» := 1
  f := 1
  g := 1
  naturalF σ _ := (map_one (classAction Q σ)).symm
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

private theorem ambient_card [Smooth B.X.hom] [IsAffineHom B.X.hom]
    (R : TorusResolution (𝟙 B)) (hB : IsConnectedReductive B) (hD : IsSimplyConnected R.DG)
    (q : B ⟶ Q.toGrp) (hQ : IsTorus Q.toGrp) (hs : Surjective q.hom.hom.left)
    (hk : SubgroupFunctor.range (kernelι q) = derivedSubgroup B) :
    Nat.card R.AmbientClassH1 = Nat.card (single Q).H0 := by
  obtain ⟨hr, hp⟩ := restrict R hB hD q hQ hs hk
  obtain ⟨hinj, hsurj, he⟩ := class_exact R.maxTsc.1 R.maxT.1 hQ hr hp
  have : Subsingleton R.shiftedAmbient.C := inferInstanceAs (Subsingleton PUnit.{u+1})
  have : Subsingleton (single Q).A := inferInstanceAs (Subsingleton PUnit.{u+1})
  have : Subsingleton (single Q).C := inferInstanceAs (Subsingleton PUnit.{u+1})
  let φ : R.shiftedAmbient.Map (single Q) := {
    a := 1, b := classMap (R.t ≫ q), c := 1
    actA := fun _ _ => Subsingleton.elim _ _
    actB := classMap_action _
    actC := fun _ _ => Subsingleton.elim _ _
    squareF := fun x => (he _).mpr ⟨x, rfl⟩
    squareG := fun _ => Subsingleton.elim _ _ }
  have hd : R.shiftedAmbient.DiscreteAction := by
    refine ⟨AdelicCoefficient.isLocallyConstant_classes R.Tsc R.maxTsc.1,
      AdelicCoefficient.isLocallyConstant_classes R.T R.maxT.1, fun x => ?_⟩
    exact IsLocallyConstant.const x
  exact Nat.card_congr (Equiv.ofBijective φ.onH0 (project_bijective φ hd hinj hsurj he))

theorem order_eq {i : D ⟶ B} {p : B ⟶ H} (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsTorus H) (hH' : IsConnectedReductive H)
    {x y : ℝ} (hx : HasConnectedOrder hB x) (hy : HasConnectedOrder hH' y) : x = y := by
  have := hB.smooth
  have := hB.isAffineHom
  have := hH'.smooth
  have := hH'.isAffineHom
  let Q : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := H, comm := hH.isCommMonObj }
  obtain ⟨R, rfl⟩ := hx
  obtain ⟨U, rfl⟩ := hy
  have hR : IsSimplyConnected R.DG := hD.of_iso
    (R.coverG.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy hi.isRepresentedBy)
  have := hH.isCommMonObj
  have hU : IsSimplyConnected U.DG :=
    isSimplyConnected_trivial.of_iso U.coverG.isDerivedSubgroup.commSourceIsoTrivial
  have hk : SubgroupFunctor.range (kernelι (𝟙 H)) = derivedSubgroup H := by
    rw [derivedSubgroup_eq_bot_of_isCommMonObj]
    ext V v
    rw [mem_range_kernelι_iff, SubgroupFunctor.bot_carrier, Subgroup.mem_bot]
    simp
  rw [card_sha hi hD hp hB hH, ambient_card (Q := Q) R hB hR p hH hp.2.1 (hp.2.2.2.trans hi.2),
    ambient_card (Q := Q) U hH' hU (𝟙 H) hH (inferInstanceAs (Surjective (𝟙 H.X.left))) hk]

end Langlands.Stabilization.TwistedElliptic.CocenterIntegration
