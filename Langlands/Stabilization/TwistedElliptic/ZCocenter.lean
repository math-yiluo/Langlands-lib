import Langlands.Stabilization.TwistedElliptic.ZOrder
import Langlands.Stabilization.TwistedElliptic.CocenterOrder
import Langlands.Stabilization.TwistedElliptic.ClassicalHasse

/-! # The cocenter bound for localization kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic Singular HasseFinite
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G)

local notation "S" => Spec (CommRingCat.of F)
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

include hG in
/-- A class in the Hasse kernel admits a cocycle representative with central values. -/
theorem exists_central_hasse_representative (ξ : Cocycle G U) (hξ : ξ.LocallyTrivial) :
    ∃ δ : Cocycle G U, ξ.Cohomologous δ ∧
      ∀ {Y : Over S} (a b : Y ⟶ U), δ.toFun a b ∈ (center G).carrier Y := by
  obtain ⟨A, p, hp⟩ := adjointQuotientExistence F G hG
  have ha := hasse_of_adjoint hp.isAdjoint
  obtain ⟨f, hf⟩ := (NumberFieldHasseKernel.mk_eq_trivial_iff (ξ.map p) (hξ.map p)).mp
    (ha.elim _ _)
  let : LocallyOfFinitePresentation p.hom.hom.left := hp.locallyOfFinitePresentation
  let : Surjective p.hom.hom.left := hp.surjective
  obtain ⟨g, hg⟩ := exists_rationalPoint_lift_of_mem_range (k := AlgebraicClosure F)
    p.hom.hom.left f.left (p.hom.hom.left.surjective _)
  let t : U ⟶ G.X := Over.homMk g (by
    rw [← Over.w p.hom.hom, ← Category.assoc, hg, Over.w])
  have ht : t ≫ p.hom.hom = f := Over.OverMorphism.ext hg
  refine ⟨ξ.twist t, ξ.cohomologous_twist t, ?_⟩
  intro Y a b
  apply (hp.mem_center_iff_comp_eq_one _ _).2
  have hab : ξ.toFun a b ≫ p.hom.hom = (a ≫ f) * (b ≫ f)⁻¹ := hf a b
  simp only [Cocycle.twist, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ht, hab]
  group

/-- The identity chart for a central cocycle. -/
private def centralChart (δ : Cocycle G U)
    (hc : ∀ {Y : Over S} (a b : Y ⟶ U), δ.toFun a b ∈ (center G).carrier Y) :
    δ.InnerTwist where
  obj := G
  chart := { toFun := fun _ => MulEquiv.refl _, naturality := fun _ _ _ => rfl }
  transition := by
    intro Y a b g
    change g = (δ.toFun a b)⁻¹ * g * δ.toFun a b
    rw [mul_assoc, ← (commute_of_mem_center (hc a b) g).eq, inv_mul_cancel_left]

include hG in
/-- On the Hasse kernel, triviality of the neutral fibre suffices for injectivity
of a homomorphism to any commutative group scheme. -/
theorem hasse_injective_of_neutral_fibre {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : G ⟶ T.toGrp) (h : ∀ x : NumberFieldHasseKernel F G,
      NumberFieldHasseKernel.map q x = NumberFieldHasseKernel.trivial →
        x = NumberFieldHasseKernel.trivial) :
    Function.Injective (NumberFieldHasseKernel.map (F := F) q) := by
  intro x y hxy
  obtain ⟨⟨ξ, hξ⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨ζ, hζ⟩, rfl⟩ := Quotient.exists_rep y
  have he : (ξ.map q).Cohomologous (ζ.map q) := Quotient.exact hxy
  obtain ⟨δ, hδ, hc⟩ := exists_central_hasse_representative hG ξ hξ
  let D := centralChart δ hc
  have hloc : δ.LocallyCohomologous ζ := fun v =>
    (Cocycle.LocallyTrivial.of_cohomologous hδ hξ v).cohomologous (hζ v)
  have hdiff : (D.difference ζ).LocallyTrivial := D.difference_locallyTrivial hloc
  refine Quotient.sound (hδ.trans ((D.cohomologous_iff_difference_isTrivial ζ).2 ?_))
  apply (NumberFieldHasseKernel.mk_eq_trivial_iff _ hdiff).mp
  apply h
  rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.mk_eq_trivial_iff]
  obtain ⟨f, hf⟩ := (hδ.symm.map q).trans he
  refine ⟨f⁻¹, fun {Y} a b => ?_⟩
  have hab : ζ.toFun a b ≫ q.hom.hom =
      (a ≫ f)⁻¹ * (δ.toFun a b ≫ q.hom.hom) * (b ≫ f) := hf a b
  change (ζ.toFun a b * (δ.toFun a b)⁻¹) ≫ q.hom.hom = _
  rw [MonObj.mul_comp, GrpObj.inv_comp, hab, GrpObj.comp_inv, GrpObj.comp_inv, inv_inv]
  rw [mul_assoc (a ≫ f)⁻¹, mul_comm (δ.toFun a b ≫ q.hom.hom), ← mul_assoc,
    mul_inv_cancel_right]

variable (c : Cocenter F G)

include hG in
theorem hasse_injective_cocenter (h : HasSimplyConnectedDerivedGroup G) :
    Function.Injective (NumberFieldHasseKernel.map (F := F) c.quotient) := by
  apply hasse_injective_of_neutral_fibre hG
  let a := chosenChoice F G hG
  obtain ⟨_, _, hd, hsc⟩ := h
  have hs := IsSimplyConnected.of_iso (a.isCover.isDerivedSubgroup.iso hd) hsc
  have := c.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have ha : IsAffine c.torus.X.left := isAffine_of_isAffineHom c.torus.X.hom
  apply trivialFibre a hG hs _ _ ha c.isTorus
  simpa only [a.isCover.isDerivedSubgroup.2] using c.isQuotient

include hG in
theorem card_cocenter_hasse (h : HasSimplyConnectedDerivedGroup G) :
    Nat.card (NumberFieldHasseKernel F c.torus.toGrp) = Nat.card (DualCentreSha hG) := by
  obtain ⟨D, d, hd, hsc⟩ := h
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) c.quotient := by
    simpa only [hd.2] using c.isQuotient
  exact ((shaOrder_iff_hasseOrder _).mp (shaOrder_torus c.isTorus)).trans
    (Nat.card_congr (cocenterDualCentreEquiv hG hd hsc c.isTorus hq).toEquiv)

include hG in
theorem shaOrder_iff_surjective_cocenter (h : HasSimplyConnectedDerivedGroup G) :
    HasShaOrder hG ↔ Function.Surjective (NumberFieldHasseKernel.map (F := F) c.quotient) := by
  have := finite_torus_hasseKernel c.isTorus
  have hi := hasse_injective_cocenter hG c h
  rw [shaOrder_iff_hasseOrder, ← card_cocenter_hasse hG c h]
  exact ⟨fun he => (hi.bijective_of_nat_card_le he.ge).surjective,
    fun hs => Nat.card_congr (Equiv.ofBijective _ ⟨hi, hs⟩)⟩

variable (z : ZExtension G) (t : Cocenter F z.H)

/-- Lift a Hasse class to a z-extension and project to its cocenter. -/
def zCocenterEmbedding : NumberFieldHasseKernel F G ↪ NumberFieldHasseKernel F t.torus.toGrp :=
  (zExtensionHasseEquiv z).symm.toEmbedding.trans
    ⟨NumberFieldHasseKernel.map t.quotient, hasse_injective_cocenter z.isZExtension.source_reductive
      t z.isZExtension.derived_simplyConnected⟩

theorem shaOrder_iff_surjective_zCocenter :
    HasShaOrder hG ↔ Function.Surjective (NumberFieldHasseKernel.map (F := F) t.quotient) :=
  (shaOrder_iff_zExtension z hG).trans (shaOrder_iff_surjective_cocenter
    z.isZExtension.source_reductive t z.isZExtension.derived_simplyConnected)

/-- The upper bound holds without a restriction on the fundamental group or derived group. -/
theorem card_shaOne_le_dualCentreSha : Nat.card (ShaOne G) ≤ Nat.card (DualCentreSha hG) := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  obtain ⟨t⟩ := nonempty_cocenter F z.H z.isZExtension.source_reductive
  have := finite_torus_hasseKernel t.isTorus
  let := hG.smooth
  let := hG.isAffineHom
  let := hG.connectedSpace
  rw [ShaOne.card_eq_hasse, card_dualCentreSha_zExtension z,
    ← card_cocenter_hasse z.isZExtension.source_reductive t z.isZExtension.derived_simplyConnected]
  exact Nat.card_le_card_of_injective _ (zCocenterEmbedding z t).injective

end Langlands.Stabilization.TwistedElliptic
