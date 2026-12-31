import Langlands.GroupScheme.Rational.InnerFormCenterDescent
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormExistenceProof
import Langlands.GroupScheme.InnerTwistQuotient

/-! # Transport of central maps and commutative quotients under inner forms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (d : QuasiSplitInnerForm G) {C : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "S" => Spec (CommRingCat.of F)
local notation "b" => algebraBaseMap F d.carrier
local notation "U" => Over.mk b

/-- A map out of an inner form to a commutative group read on the quasi-split
model, with its compatibility on every point of the splitting cover. -/
structure InnerCocenterTransport (q : G ⟶ C.toGrp) where
  projection : d.model ⟶ C.toGrp
  local_eq : ∀ {V : Over S} (a : V ⟶ U) (x : V ⟶ d.model.X),
    x ≫ projection.hom.hom = d.localIso.toFun a x ≫ q.hom.hom

private def localProjection (q : G ⟶ C.toGrp) : LocalGroupHom d.model C.toGrp U where
  toFun a :=
    { toFun := fun x => d.localIso.toFun a x ≫ q.hom.hom
      map_one' := by rw [map_one, MonObj.one_comp]
      map_mul' x y := by rw [map_mul, MonObj.mul_comp] }
  naturality t a x := by
    change d.localIso.toFun (t ≫ a) (t ≫ x) ≫ q.hom.hom =
      t ≫ d.localIso.toFun a x ≫ q.hom.hom
    rw [d.localIso.naturality, Category.assoc]

/-- Lift the discrepancy to the quasi-split group on an fpqc refinement.
There it acts by conjugation and hence becomes trivial in the target. -/
private theorem localProjection_independent (q : G ⟶ C.toGrp) :
    (localProjection d q).IsIndependent := by
  intro V a c g
  let x := d.cocycle.toFun a c
  let π := d.quotient
  let W := Over.mk (pullback.fst x.left π.hom.hom.left ≫ V.hom)
  let p : W ⟶ V := Over.homMk (pullback.fst x.left π.hom.hom.left) rfl
  let y : W ⟶ d.model.X := Over.homMk (pullback.snd x.left π.hom.hom.left) (by
    change pullback.snd x.left π.hom.hom.left ≫ d.model.X.hom =
      pullback.fst x.left π.hom.hom.left ≫ V.hom
    rw [← Over.w π.hom.hom, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x])
  have hy : y ≫ π.hom.hom = p ≫ x := Over.OverMorphism.ext pullback.condition.symm
  have : Flat π.hom.hom.left := d.isAdjointQuotient.flat
  have : Surjective π.hom.hom.left := d.isAdjointQuotient.surjective
  have := d.isQuasiSplit.isConnectedReductive.isAffineHom
  have := d.isQuasiSplit_adjoint.isConnectedReductive.isAffineHom
  have : IsAffine d.model.X.left := isAffine_of_isAffineHom d.model.X.hom
  have : IsAffine d.adjoint.X.left := isAffine_of_isAffineHom d.adjoint.X.hom
  have : IsAffineHom π.hom.hom.left := isAffineHom_of_isAffine _
  have : EffectiveEpi p.left := inferInstanceAs (EffectiveEpi (pullback.fst x.left π.hom.hom.left))
  change d.localIso.toFun a g ≫ q.hom.hom = d.localIso.toFun c g ≫ q.hom.hom
  have h : p ≫ d.localIso.toFun a g ≫ q.hom.hom = p ≫ d.localIso.toFun c g ≫ q.hom.hom := by
    rw [← d.hasDiscrepancy a c g, ← Category.assoc, ← Category.assoc,
      ← d.localIso.naturality, ← d.localIso.naturality, d.isAdjointQuotient.innerAction.naturality]
    change _ = d.localIso.toFun (p ≫ a) (d.isAdjointQuotient.innerAction.act (p ≫ x) (p ≫ g)) ≫ _
    rw [← hy, d.isAdjointQuotient.innerAction_act_lift, map_mul, map_mul, map_inv,
      MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      mul_comm (d.localIso.toFun _ y ≫ q.hom.hom), mul_assoc, mul_inv_cancel, mul_one]
  exact Over.OverMorphism.ext ((cancel_epi p.left).mp (congrArg (fun f => f.left) h))

theorem nonempty_innerCocenterTransport (q : G ⟶ C.toGrp) :
    Nonempty (InnerCocenterTransport d q) := by
  obtain ⟨hs, hf, hc⟩ := fieldExtension_fpqc F d.carrier
  have : Surjective (U).hom := hs
  have : Flat (U).hom := hf
  have : QuasiCompact (U).hom := hc
  let e := localProjection d q
  have he : e.IsIndependent := localProjection_independent d q
  refine ⟨⟨e.descend he, fun {V} a x => ?_⟩⟩
  rw [LocalGroupHom.comp_descend]
  have h := e.comp_value he (𝟙 V) a x
  simp only [Category.id_comp] at h
  exact h

variable {d} {q : G ⟶ C.toGrp}

/-- The transported projection over the extension field. -/
theorem InnerCocenterTransport.baseChange_eq (r : InnerCocenterTransport d q) :
    (GroupScheme.baseChange b).map r.projection =
      d.localIso.toBaseChangeIso.hom ≫ (GroupScheme.baseChange b).map q := by
  apply hom_ext_points
  intro V g
  apply (baseChangePointsEquiv b C.toGrp V).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, baseChangePointsEquiv_comp,
    baseChangePointsEquiv_comp]
  exact (r.local_eq (@LocalGroupIso.baseChangeTestPoint S U V)
    (baseChangePointsEquiv b d.model V g)).trans
    (congrArg (· ≫ q.hom.hom) (d.localIso.toBaseChangeIso_hom_points V g).symm)

variable (d) {Z : GroupScheme (Spec (CommRingCat.of F))}

private def localCentralMap (z : Z ⟶ d.model) : LocalGroupHom Z G U where
  toFun a :=
    { toFun := fun x => d.localIso.toFun a (x ≫ z.hom.hom)
      map_one' := by rw [MonObj.one_comp, map_one]
      map_mul' x y := by rw [MonObj.mul_comp, map_mul] }
  naturality t a x := by
    change d.localIso.toFun (t ≫ a) ((t ≫ x) ≫ z.hom.hom) =
      t ≫ d.localIso.toFun a (x ≫ z.hom.hom)
    rw [Category.assoc, d.localIso.naturality]

variable {d}

/-- A central map to the model transfers to the inner form without changing
its composite to the common commutative quotient. -/
theorem InnerCocenterTransport.exists_compatible (r : InnerCocenterTransport d q)
    (z : Z ⟶ d.model) (hz : IsCentral z) : ∃ f : Z ⟶ G, f ≫ q = z ≫ r.projection := by
  obtain ⟨hs, hf, hc⟩ := fieldExtension_fpqc F d.carrier
  have : Surjective (U).hom := hs
  have : Flat (U).hom := hf
  have : QuasiCompact (U).hom := hc
  let e := localCentralMap d z
  have he : e.IsIndependent := by
    intro V a c x
    have h := d.hasDiscrepancy a c (x ≫ z.hom.hom)
    rw [d.isAdjointQuotient.innerAction_act_of_mem_center _ _ (hz V x)] at h
    exact h
  refine ⟨e.descend he, hom_ext_points fun V x => ?_⟩
  have heq : fst V U ≫ x ≫ (e.descend he ≫ q).hom.hom =
      fst V U ≫ x ≫ (z ≫ r.projection).hom.hom := by
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc x, ← Category.assoc x,
      LocalGroupHom.comp_descend, ← Category.assoc, e.value_fac, ← Category.assoc,
      r.local_eq (snd V U), ← Category.assoc (fst V U) x]
    rfl
  have : EffectiveEpi (CartesianMonoidalCategory.fst V U).left :=
    inferInstanceAs (EffectiveEpi (pullback.fst V.hom (U).hom))
  exact Over.OverMorphism.ext ((cancel_epi (CartesianMonoidalCategory.fst V U).left).mp
    (congrArg (fun f => f.left) heq))

end Langlands.Stabilization.TwistedElliptic
