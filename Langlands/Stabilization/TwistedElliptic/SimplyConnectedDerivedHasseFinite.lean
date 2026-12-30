import Langlands.Stabilization.TwistedElliptic.TorusHasseFinite
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Rational.NumberFieldHassePrincipleProof
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.ZExtension

/-! # The Hasse kernel for a group with simply connected derived subgroup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.HasseFinite

open GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "S" => Spec (CommRingCat.of F)
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

private theorem adjoint_trivial (hG : IsAdjoint G) (ξ : Cocycle G U)
    (hξ : ξ.LocallyTrivial) : ξ.IsTrivial := by
  let := hG.isSemisimple.isConnectedReductive.isAffineHom
  let := hG.isSemisimple.isConnectedReductive.smooth
  obtain ⟨R⟩ := Cocycle.exists_finiteGaloisRepresentative ξ hξ
  let z : Cocycle G (GaloisCocycle.cover F R.field) := Cocycle.coboundary 1
  have hz : z.IsTrivial := ⟨1, fun _ _ => rfl⟩
  have h : z.Cohomologous R.cocycle := numberFieldHassePrinciple F G (Or.inr (Or.inl hG))
    R.field z R.cocycle (fun v => (hz.baseChange _ _ _).cohomologous (R.locallyTrivial v))
  exact Cocycle.IsTrivial.of_cohomologous R.cohomologous.symm
    ((Cocycle.IsTrivial.of_cohomologous h hz).refine R.refinement)

/-- Triviality in the adjoint quotient lets us choose central values on the
original geometric cover. -/
private theorem central_representative (hG : IsConnectedReductive G)
    (ξ : Cocycle G U) (hξ : ξ.LocallyTrivial) :
    ∃ δ : Cocycle G U, ξ.Cohomologous δ ∧
      ∀ {Z : Over S} (a b : Z ⟶ U), δ.toFun a b ∈ (center G).carrier Z := by
  obtain ⟨A, p, hp⟩ := adjointQuotientExistence F G hG
  obtain ⟨f, hf⟩ := adjoint_trivial hp.isAdjoint (ξ.map p) (hξ.map p)
  let : LocallyOfFinitePresentation p.hom.hom.left := hp.locallyOfFinitePresentation
  let : Surjective p.hom.hom.left := hp.surjective
  obtain ⟨g, hg⟩ := exists_rationalPoint_lift_of_mem_range (k := AlgebraicClosure F)
    p.hom.hom.left f.left (p.hom.hom.left.surjective _)
  let t : U ⟶ G.X := Over.homMk g (by
    rw [← Over.w p.hom.hom, ← Category.assoc, hg, Over.w])
  have ht : t ≫ p.hom.hom = f := Over.OverMorphism.ext hg
  refine ⟨ξ.twist t, ξ.cohomologous_twist t, ?_⟩
  intro Z a b
  apply (hp.mem_center_iff_comp_eq_one _ _).2
  have hab : ξ.toFun a b ≫ p.hom.hom = (a ≫ f) * (b ≫ f)⁻¹ := hf a b
  simp only [Cocycle.twist, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ht, hab]
  group

/-- A central cocycle gives a twist with identity charts. -/
private def centralTwist (ξ : Cocycle G U)
    (hc : ∀ {Z : Over S} (a b : Z ⟶ U), ξ.toFun a b ∈ (center G).carrier Z) :
    ξ.InnerTwist where
  obj := G
  chart := { toFun := fun _ => MulEquiv.refl _, naturality := fun _ _ _ => rfl }
  transition := by
    intro Z a b g
    have he : Commute (ξ.toFun a b) g := by
      simpa only [Category.id_comp] using (hc a b Z (𝟙 Z) g)
    change g = (ξ.toFun a b)⁻¹ * g * ξ.toFun a b
    rw [mul_assoc, ← he.eq, inv_mul_cancel_left]

private theorem injective_of_trivial_fibre (hG : IsConnectedReductive G)
    {Q : CommGroupScheme S} (q : G ⟶ Q.toGrp)
    (h : ∀ ξ : Cocycle G U, ξ.LocallyTrivial → (ξ.map q).IsTrivial → ξ.IsTrivial) :
    Function.Injective (NumberFieldHasseKernel.map (F := F) q) := by
  intro x y hxy
  obtain ⟨⟨ξ, hξ⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨ζ, hζ⟩, rfl⟩ := Quotient.exists_rep y
  have he : (ξ.map q).Cohomologous (ζ.map q) := Quotient.exact hxy
  obtain ⟨δ, hδ, hc⟩ := central_representative hG ξ hξ
  let D := centralTwist δ hc
  have hδ' := Cocycle.LocallyTrivial.of_cohomologous hδ hξ
  have hloc : δ.LocallyCohomologous ζ := fun v => (hδ' v).cohomologous (hζ v)
  refine Quotient.sound (hδ.trans ((D.cohomologous_iff_difference_isTrivial ζ).2
    (h (D.difference ζ) (D.difference_locallyTrivial hloc) ?_)))
  obtain ⟨f, hf⟩ := (hδ.symm.map q).trans he
  refine ⟨f⁻¹, fun {Z} a b => ?_⟩
  have hab : ζ.toFun a b ≫ q.hom.hom =
      (a ≫ f)⁻¹ * (δ.toFun a b ≫ q.hom.hom) * (b ≫ f) := hf a b
  change (ζ.toFun a b * (δ.toFun a b)⁻¹) ≫ q.hom.hom = _
  rw [MonObj.mul_comp, GrpObj.inv_comp, hab, GrpObj.comp_inv, GrpObj.comp_inv, inv_inv]
  rw [mul_assoc (a ≫ f)⁻¹, mul_comm (δ.toFun a b ≫ q.hom.hom), ← mul_assoc,
    mul_inv_cancel_right]

/-- The map to the Hasse kernel of the torus quotient by the derived group
is injective when the derived group is simply connected. -/
theorem finite_of_simplyConnectedDerived (hG : IsConnectedReductive G)
    (hder : HasSimplyConnectedDerivedGroup G) : Finite (NumberFieldHasseKernel F G) := by
  obtain ⟨H, d, hd, hsc⟩ := hder
  obtain ⟨Q, q, hQa, hq, hQ, -⟩ := cocenterQuotientExistence F G H d hG hd
  let := hG.isAffineHom
  let := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : QuasiCompact q.hom.hom.left := inferInstance
  have hrep : (SubgroupFunctor.range d).IsRepresentedBy d := hd.2 ▸ hd.isRepresentedBy
  let : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hsc.isSemisimple.isConnectedReductive.smooth
  let : Surjective q.hom.hom.left := hq.2.1
  let : IsAffineHom Q.toGrp.X.hom := hQ.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hK : IsSimplyConnected (kernel q) := IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hsc
  obtain ⟨P, i, hi⟩ := maximalTorusExistence F G
  have hsurj := hd.surjective_comp_of_surjective_product i q
    (derivedMaximalTorusProductSurjectivity F G H P d i hG hd hi) hq.2.1
  let := finite_torus_hasseKernel hQ
  exact Finite.of_injective _ (injective_of_trivial_fibre hG q
    (Cocycle.isTrivial_of_isTrivial_map_torus i q hi.1 hQ hsurj hK))

end Langlands.Stabilization.TwistedElliptic.HasseFinite
