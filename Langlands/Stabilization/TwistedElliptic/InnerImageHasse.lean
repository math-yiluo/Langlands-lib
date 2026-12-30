import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Rational.CentralMuCocycleLift
import Langlands.GroupScheme.Rational.RealPlacesTorusCohomology
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel
import Langlands.GroupScheme.Rational.NumberFieldOrthogonalHasseReduction
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof

/-! # The Hasse kernel in the image of a simply connected derived cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.InnerImage

open GroupScheme GroupScheme.GaloisCocycle

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Local

variable {S : Scheme.{u}} {A B C : GroupScheme S} {U : Over S}

/-- A kernel with vanishing first cohomology detects triviality through the quotient.
The lifted cochain is needed only on the pullback of the quotient. -/
private theorem trivial_of_quotient [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (i : A ⟶ B) [Mono i.hom.hom] (p : B ⟶ C) [IsAffineHom p.hom.hom.left]
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hv : ∀ (V : Over S) [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom]
      (d : Cocycle A V), d.IsTrivial)
    (ξ : Cocycle B U) (ht : (ξ.map p).IsTrivial) : ξ.IsTrivial := by
  obtain ⟨x, hx⟩ := ht
  let V : Over S := Over.mk (pullback.fst x.left p.hom.hom.left ≫ U.hom)
  let r : V ⟶ U := Over.homMk (pullback.fst x.left p.hom.hom.left) rfl
  let g : V ⟶ B.X := Over.homMk (pullback.snd x.left p.hom.hom.left) (by
    change _ = pullback.fst x.left p.hom.hom.left ≫ U.hom
    rw [← Over.w p.hom.hom, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x])
  have hg : g ≫ p.hom.hom = r ≫ x := by
    apply Over.OverMorphism.ext
    exact (pullback.condition (f := x.left) (g := p.hom.hom.left)).symm
  have : Flat p.hom.hom.left := hp.1
  have : Surjective p.hom.hom.left := hp.2.1
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom (pullback.fst x.left p.hom.hom.left) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ ‹IsAffineHom p.hom.hom.left›
  have : IsAffineHom V.hom :=
    inferInstanceAs (IsAffineHom (pullback.fst x.left p.hom.hom.left ≫ U.hom))
  have : Flat V.hom := inferInstanceAs (Flat (pullback.fst x.left p.hom.hom.left ≫ U.hom))
  have : Surjective V.hom :=
    inferInstanceAs (Surjective (pullback.fst x.left p.hom.hom.left ≫ U.hom))
  let twisted := (ξ.refine r).twist g
  have hker {Z : Over S} (a b : Z ⟶ V) :
      ∃ y : Z ⟶ A.X, y ≫ i.hom.hom = twisted.toFun a b := by
    apply SubgroupFunctor.mem_range.mp
    rw [← hp.2.2.2, mem_range_kernelι_iff]
    change ((a ≫ g)⁻¹ * ξ.toFun (a ≫ r) (b ≫ r) * (b ≫ g)) ≫ p.hom.hom = 1
    have hab := hx (a ≫ r) (b ≫ r)
    change ξ.toFun (a ≫ r) (b ≫ r) ≫ p.hom.hom = _ at hab
    simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hg, hab]
    group
  exact Cocycle.IsTrivial.of_refine_fpqcCover r
    (Cocycle.IsTrivial.of_twist (Cocycle.IsTrivial.of_lift (hv V (twisted.lift i hker))))

end Local

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem weil_vanish (K B : Type u) [Field K] [Algebra F K]
    [CommRing B] [Algebra F B] [Module.Finite F B] [Module.Projective F B]
    (e : G ≅ WeilGm.groupScheme (CommRingCat.of F) B)
    {V : Over (Spec (CommRingCat.of K))} [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom]
    (d : Cocycle ((baseChange (algebraBaseMap F K)).obj G) V) : d.IsTrivial := by
  let eK : (baseChange (algebraBaseMap F K)).obj G ≅
      WeilGm.groupScheme (CommRingCat.of K) (K ⊗[F] B) :=
    (baseChange (algebraBaseMap F K)).mapIso e ≪≫
      WeilGm.algebraBaseChangeIso (CommRingCat.of F) (CommRingCat.of K) B
  exact Cocycle.isTrivial_of_weilPresentation_of_semilocal
    (A := CommRingCat.of K) (B := CommRingCat.of (K ⊗[F] B)) d eK

private theorem induced_vanish (K : Type u) [Field K] [Algebra F K]
    (P : CommGroupScheme (Spec (CommRingCat.of F))) (hP : IsInducedTorus P)
    (V : Over (Spec (CommRingCat.of K))) [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom]
    (d : Cocycle ((baseChange (algebraBaseMap F K)).obj P.toGrp) V) : d.IsTrivial := by
  obtain ⟨D, _, _, hfin, hgal, hsplit, _⟩ := id hP
  let : FiniteDimensional F D := hfin
  let : IsGalois F D := hgal
  obtain ⟨n, Es, ⟨e⟩⟩ := inducedTorusWeilDecomposition F D P hsplit hP
  exact weil_vanish K (∀ j, Es j) (Langlands.CommGroupScheme.groupIso e) d

private theorem local_lift (z : ZExtension G) (K E : Type u) [Field K] [Field E]
    [Algebra F K] [Algebra F E] (ξ : Cocycle z.H (cover F E))
    (ht : ((ξ.map z.p).baseChange (algebraBaseMap F K) _
      ((Over.mapPullbackAdj (algebraBaseMap F K)).counit.app (cover F E))).IsTrivial) :
    (ξ.baseChange (algebraBaseMap F K) _
      ((Over.mapPullbackAdj (algebraBaseMap F K)).counit.app (cover F E))).IsTrivial := by
  let b := algebraBaseMap F K
  let U := cover F E
  let V := (Over.pullback b).obj U
  have : Flat U.hom := (fieldExtension_fpqc F E).2.1
  have : Surjective U.hom := (fieldExtension_fpqc F E).1
  have : IsAffineHom U.hom := inferInstanceAs (IsAffineHom (algebraBaseMap F E))
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom V.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) U.hom b
    ‹IsAffineHom U.hom›
  have : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom b))
  have : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom b))
  have : Mono ((baseChange b).map z.i).hom.hom := (z.isZExtension.closed.baseChange b).mono_overHom
  have : IsAffineHom G.X.hom := z.isZExtension.target_reductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom z.H.X.hom := z.isZExtension.source_reductive.isAffineHom
  have : IsAffine z.H.X.left := isAffine_of_isAffineHom z.H.X.hom
  have : IsAffineHom ((baseChange b).map z.p).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsAffineHom) b z.p.hom.hom (isAffineHom_of_isAffine _)
  have hp := z.isZExtension.quotient.baseChange b
  rw [← SubgroupFunctor.range_baseChangeHom] at hp
  refine trivial_of_quotient (U := V) ((baseChange b).map z.i) ((baseChange b).map z.p)
    hp (induced_vanish K z.Z z.isZExtension.induced) _ ?_
  refine Cocycle.IsTrivial.of_toFun_eq (fun a c => ?_) ht
  exact (Cocycle.baseChange_map_toFun ξ z.p b V ((Over.mapPullbackAdj b).counit.app U) a c).symm

variable [NumberField F] {C D : GroupScheme (Spec (CommRingCat.of F))}

private theorem locallyTrivial_lift (z : ZExtension G) (E : Type u) [Field E] [Algebra F E]
    (ξ : Cocycle z.H (cover F E)) (ht : (ξ.map z.p).LocallyTrivial) : ξ.LocallyTrivial := by
  rintro (w | v)
  · exact local_lift z w.Completion E ξ (ht (.inl w))
  · exact local_lift z (v.adicCompletion F) E ξ (ht (.inr v))

/-- On a reductive group with simply connected derived group, the cocenter
quotient detects triviality of locally trivial classes. Here the cocycle
already factors through the derived inclusion. -/
private theorem derived_vanish {H J : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (j : J ⟶ H) (hj : IsDerivedSubgroup j)
    (hJ : IsSimplyConnected J) (f : C ⟶ J)
    (E : IntermediateField F (AlgebraicClosure F)) (ξ : Cocycle C (cover F E))
    (hloc : (ξ.map (f ≫ j)).LocallyTrivial) : (ξ.map (f ≫ j)).IsTrivial := by
  let lifted := ξ.map (f ≫ j)
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨Q, q, hQa, hq, hQ, _⟩ := cocenterQuotientExistence F H J j hH hj
  have : IsAffineHom Q.X.hom := isAffineHom_of_isAffine _
  have : QuasiCompact q.hom.hom.left := inferInstance
  have hrep : (SubgroupFunctor.range j).IsRepresentedBy j := hj.2 ▸ hj.isRepresentedBy
  have : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hJ.isSemisimple.isConnectedReductive.smooth
  have : Surjective q.hom.hom.left := hq.2.1
  have hK := IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hJ
  obtain ⟨P, i, hiP⟩ := maximalTorusExistence F H
  have hs := hj.surjective_comp_of_surjective_product i q
    (derivedMaximalTorusProductSurjectivity F H J P j i hH hj hiP) hq.2.1
  let r := coverMap F E (AlgebraicClosure F)
  have htriv : ((lifted.refine r).map q).IsTrivial := by
    refine ⟨1, fun a b => ?_⟩
    simp only [MonObj.comp_one, inv_one, mul_one]
    apply (mem_range_kernelι_iff q ((lifted.refine r).toFun a b)).mp
    rw [hq.2.2.2]
    exact SubgroupFunctor.mem_range.mpr
      ⟨ξ.toFun (a ≫ r) (b ≫ r) ≫ f.hom.hom, Category.assoc _ _ _⟩
  have h := Cocycle.isTrivial_of_isTrivial_map_torus i q hiP.1 hQ hs hK
    (lifted.refine r) (hloc.refine r) htriv
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Surjective (cover F (AlgebraicClosure F)).hom := hsurj
  have : Flat (cover F (AlgebraicClosure F)).hom := hflat
  have : QuasiCompact (cover F (AlgebraicClosure F)).hom := hqc
  exact Cocycle.IsTrivial.of_refine_fpqcCover r h

/-- The Hasse kernel meets the image of the simply connected derived cover
in the neutral class. -/
theorem trivial_projection {π : C ⟶ D} {d : D ⟶ G} (hc : IsSimplyConnectedDerivedCover d π)
    (E : IntermediateField F (AlgebraicClosure F)) (ξ : Cocycle C (cover F E))
    (hξ : (ξ.map (π ≫ d)).LocallyTrivial) : (ξ.map (π ≫ d)).IsTrivial := by
  obtain ⟨z⟩ := zExtensionExistence F G hc.isConnectedReductive
  have hH := z.isZExtension.source_reductive
  obtain ⟨J, j, hj, hJ⟩ := z.isZExtension.derived_simplyConnected
  have : Surjective z.p.hom.hom.left := z.isZExtension.quotient.2.1
  have hcen : IsCentral (kernelι z.p) := by
    rw [isCentral_iff_range_le_center, z.isZExtension.quotient.2.2.2]
    exact (isCentral_iff_range_le_center _).mp z.isZExtension.central
  have hi := hj.isCentralIsogeny_map hc.isDerivedSubgroup z.p hH hc.isConnectedReductive hcen
  let f := hc.isSimplyConnectedCover.lift hJ.isSemisimple hi
  have hf : (f ≫ j) ≫ z.p = π ≫ d := by
    rw [Category.assoc, ← hj.map_comp hc.isDerivedSubgroup z.p, ← Category.assoc]
    rw [hc.isSimplyConnectedCover.lift_comp hJ.isSemisimple hi]
  let lifted := ξ.map (f ≫ j)
  have hproj {Z : Over (Spec (CommRingCat.of F))} (a b : Z ⟶ cover F E) :
      (ξ.map (π ≫ d)).toFun a b = (lifted.map z.p).toFun a b := by
    rw [← hf]
    exact (Category.assoc (ξ.toFun a b) (f ≫ j).hom.hom z.p.hom.hom).symm
  have hloc : lifted.LocallyTrivial := by
    have hh := Cocycle.LocallyTrivial.of_cohomologous (Cocycle.cohomologous_of_toFun_eq hproj) hξ
    exact locallyTrivial_lift z E lifted hh
  have h := derived_vanish hH j hj hJ f E ξ hloc
  exact Cocycle.IsTrivial.of_toFun_eq hproj (h.map z.p)

end Langlands.Stabilization.TwistedElliptic.InnerImage
