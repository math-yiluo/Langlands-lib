import Langlands.Stabilization.TwistedElliptic.BorelQuotients
import Langlands.Stabilization.TwistedElliptic.RealCocenter
import Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel

/-! # Central lifts that are trivial at the real places -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "S" => Spec (CommRingCat.of F)
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

/-- A lift through a central morphism, with trivializations at every real
place already in the source of that morphism. -/
structure RealCentralLift (c : Cocenter F G) (ξ : Cocycle c.torus.toGrp U) where
  group : GroupScheme S
  inclusion : group ⟶ G
  central : IsCentral inclusion
  lift : Cocycle group U
  real : lift.RealLocallyTrivial
  projects : ξ.Cohomologous (lift.map (inclusion ≫ c.quotient))

section Tori

/-- Adjust the quotient trivialization by a global section so that the
kernel twist is locally trivial at the real places. -/
theorem exists_real_kernel_lift {T P : CommGroupScheme S} (q : T.toGrp ⟶ P.toGrp)
    (hT : IsTorus T.toGrp) (hP : IsTorus P.toGrp)
    [Surjective q.hom.hom.left] [LocallyOfFinitePresentation q.hom.hom.left]
    (ξ : Cocycle T.toGrp U) (hr : ξ.RealLocallyTrivial) (hq : (ξ.map q).IsTrivial) :
    ∃ δ : Cocycle (GroupScheme.kernel q) U,
      δ.RealLocallyTrivial ∧ ξ.Cohomologous (δ.map (kernelι q)) := by
  let K := fun w : RealPlaceIndex F => Global.placeCompletion F (.inl w.1)
  let Y := fun w : RealPlaceIndex F => Spec (CommRingCat.of (K w))
  let p : ∀ w : RealPlaceIndex F, Y w ⟶ S := fun w => algebraBaseMap F (K w)
  have hcoset : ∀ c : ∀ w : RealPlaceIndex F,
      Over.mk (𝟙 (Y w)) ⟶ ((GroupScheme.baseChange (p w)).obj P.toGrp).X,
      ∃ y : Over.mk (𝟙 S) ⟶ P.toGrp.X, ∀ w,
        toUnit ((Over.map (p w)).obj (Over.mk (𝟙 (Y w)))) ≫ y ∈
          Cocycle.quotientPointTranslate q (p w) (c w) := by
    intro c
    obtain ⟨z, hz⟩ := realQuotientPointApproximation F hT hP q inferInstance c
    refine ⟨z, fun w => ?_⟩
    obtain ⟨x, hx⟩ := hz w
    let x' : Over.mk (𝟙 (Y w)) ⟶ ((GroupScheme.baseChange (p w)).obj T.toGrp).X := x
    have hx' : c w = baseChangeSectionHom (p w) P.toGrp z *
        (x' ≫ ((GroupScheme.baseChange (p w)).map q).hom.hom) := hx
    refine ⟨x'⁻¹, ?_⟩
    change baseChangePointsEquiv (p w) P.toGrp _ (c w * _) = _
    rw [hx', GrpObj.inv_comp, mul_inv_cancel_right, baseChangePointsEquiv_baseChangeSectionHom]
    exact congrArg (· ≫ z) (toUnit_unique _ _)
  let V := fun w => (Over.pullback (p w)).obj U
  let r := fun w => (Over.mapPullbackAdj (p w)).counit.app U
  obtain ⟨hs, hf, hc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Surjective (U).hom := hs
  have : Flat (U).hom := hf
  have : QuasiCompact (U).hom := hc
  let : ∀ w, EffectiveEpi (V w).hom := fun w => by
    change EffectiveEpi (pullback.snd (U).hom (p w))
    infer_instance
  obtain ⟨v, f, hv, hf, hproj⟩ := Cocycle.exists_compatible_quotient_trivializations_family
    q p r hcoset hq (fun w => hr w.1 w.2)
  obtain ⟨u, hu⟩ := exists_rationalPoint_lift_of_mem_range (k := AlgebraicClosure F)
    q.hom.hom.left v.left (q.hom.hom.left.surjective _)
  let g : U ⟶ T.toGrp.X := Over.homMk u (by
    rw [← Over.w q.hom.hom, ← Category.assoc, hu, Over.w]
    rfl)
  have hg : g ≫ q.hom.hom = v := Over.OverMorphism.ext hu
  have he {Z : Over S} (a b : Z ⟶ U) :
      (ξ.map q).toFun a b = (Cocycle.coboundary (g ≫ q.hom.hom)).toFun a b := by
    rw [hg]
    exact hv a b
  refine ⟨ξ.kernelTwist q g he, ?_, g, fun a b => ξ.kernelTwist_toFun_comp q g he a b⟩
  intro w hw
  let i : RealPlaceIndex F := ⟨w, hw⟩
  apply ξ.isTrivial_kernelTwist_baseChange q g he (p i) (V i) (r i) (f i) (hf i)
  rw [hg]
  exact hproj i

end Tori

theorem nonempty_realCentralLift (c : Cocenter F G) (hqs : IsQuasiSplit G)
    (h : HasSimplyConnectedDerivedGroup G) (ξ : Cocycle c.torus.toGrp U) (hξ : ξ.LocallyTrivial) :
    Nonempty (RealCentralLift c ξ) := by
  obtain ⟨t⟩ := nonempty_borelQuotients c hqs h
  let z : ZExtension c.torus.toGrp :=
    ⟨t.intersection, t.torus.toGrp, t.i, t.inclusion ≫ c.quotient, t.extension⟩
  obtain ⟨y, hy⟩ := (bijective_hasse_zExtension z).surjective (NumberFieldHasseKernel.mk ξ hξ)
  obtain ⟨⟨ζ, hζ⟩, rfl⟩ := Quotient.exists_rep y
  have he : ξ.Cohomologous (ζ.map (t.inclusion ≫ c.quotient)) := Quotient.exact hy.symm
  obtain ⟨hs, hf, -⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Surjective (U).hom := hs
  have : Flat (U).hom := hf
  have : IsAffineHom (U).hom := inferInstanceAs (IsAffineHom (algebraBaseMap F (AlgebraicClosure F)))
  have := t.quotient.2.1
  have := t.quotient.2.2.1
  obtain ⟨δ, hr, hd⟩ := exists_real_kernel_lift t.projection t.maximal.1 t.induced.isTorus ζ
    (fun w _ => hζ (.inl w)) ((ζ.map t.projection).isTrivial_of_isInducedTorus t.induced)
  refine ⟨⟨GroupScheme.kernel t.projection, kernelι t.projection ≫ t.inclusion, ?_, δ, hr,
    he.trans ?_⟩⟩
  · intro V x
    have hx : x ≫ (kernelι t.projection).hom.hom ∈ (SubgroupFunctor.range
        (kernelι t.projection)).carrier V := SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
    rw [t.quotient.2.2.2] at hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hx
  · obtain ⟨f, hf⟩ := hd.map (t.inclusion ≫ c.quotient)
    refine ⟨f, fun a b => ?_⟩
    simpa only [Cocycle.map, Grp.comp_hom_hom, Category.assoc] using hf a b

end Langlands.Stabilization.TwistedElliptic
