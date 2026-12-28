import Langlands.Stabilization.TwistedElliptic.CriterionCochains
import Langlands.Stabilization.TwistedElliptic.SpecialSeparation

/-! # Locally trivial classes in degree one for a complex of three tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

namespace CoeffComplex

variable {Γ : Type u} [Group Γ] (D : CoeffComplex Γ)

/-- The three components of a degree-one cochain. -/
abbrev DegreeOne := (Γ × Γ × Γ → D.A) × (Γ × Γ → D.B) × (Γ → D.C)

/-- Left sides divided by right sides in the equations defining `IsCycle`. -/
def differential : D.Triples →* D.DegreeOne where
  toFun x :=
    (fun p => D.α p.1 (x.1 p.2) * x.1 (p.1, p.2.1 * p.2.2) /
       (x.1 (p.1 * p.2.1, p.2.2) * x.1 (p.1, p.2.1)),
     fun p => D.β p.1 (x.2.1 p.2) * x.2.1 p.1 / (D.f (x.1 p) * x.2.1 (p.1 * p.2)),
     fun σ => D.γ σ x.2.2 / (D.g (x.2.1 σ) * x.2.2))
  map_one' := by
    refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
    all_goals simp
  map_mul' := by
    intro x y
    refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
    all_goals
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, div_eq_mul_inv,
        mul_inv_rev]
      ac_rfl

variable [TopologicalSpace Γ]

/-- Degree-zero cochains with discrete coefficients. -/
def cochains : Subgroup D.Triples where
  carrier := {x | IsLocallyConstant x.1 ∧ IsLocallyConstant x.2.1}
  one_mem' := ⟨IsLocallyConstant.one, IsLocallyConstant.one⟩
  mul_mem' := fun hx hy => ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩
  inv_mem' := fun hx => ⟨hx.1.inv, hx.2.inv⟩

theorem mem_cycles_iff (x : D.Triples) :
    x ∈ D.cycles ↔ x ∈ D.cochains ∧ D.differential x = 1 := by
  change D.IsCycle x ↔ (IsLocallyConstant x.1 ∧ IsLocallyConstant x.2.1) ∧ _
  simp only [IsCycle, differential, MonoidHom.coe_mk, OneHom.coe_mk,
    Prod.ext_iff, Prod.fst_one, Prod.snd_one, funext_iff, Pi.one_apply, Prod.forall,
    div_eq_one, and_assoc]

end CoeffComplex

namespace ThreeTori

variable {F : Type u} [Field F] [NumberField F] (D : ThreeTori F)

/-- Continuous adelic cochains with diagonal differential. -/
def lifts : Subgroup D.adelic.Triples :=
  D.adelic.cochains ⊓ D.classes.cycles.comap D.projection.triples

/-- Continuous diagonal cochains. -/
def diagonalCochains : Subgroup D.adelic.Triples :=
  D.adelic.cochains ⊓ D.projection.triples.ker

/-- The class of the projected triple, before quotienting by the adelic image. -/
def projectedClass : D.lifts →* D.classes.H0 :=
  D.classes.classOf.comp ((D.projection.triples.comp D.lifts.subtype).codRestrict
    D.classes.cycles (fun x => x.property.2))

/-- Project a lift to its class modulo the adelic image. -/
def cokernelMap : D.lifts →* D.classes.H0 ⧸ D.projection.onH0.range :=
  (QuotientGroup.mk' _).comp D.projectedClass

/-- Send a lift to the class of its differential modulo diagonal boundaries. -/
def connecting : D.lifts →* D.adelic.DegreeOne ⧸ D.diagonalCochains.map D.adelic.differential :=
  (QuotientGroup.mk' _).comp (D.adelic.differential.comp D.lifts.subtype)

/-- Diagonal degree-one classes which become boundaries over the adeles,
presented by their adelic primitives. -/
abbrev KerOne := D.connecting.range

private theorem proj_surjective (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    Function.Surjective (proj T) := QuotientGroup.mk'_surjective _

theorem exists_lift (x : D.classes.cycles) :
    ∃ y : D.lifts, D.projection.triples y.val = x.val := by
  obtain ⟨a, ha⟩ := (show Function.Surjective D.projection.a from
    proj_surjective D.A).hasRightInverse
  obtain ⟨b, hb⟩ := (show Function.Surjective D.projection.b from
    proj_surjective D.B).hasRightInverse
  obtain ⟨c, hc⟩ := (show Function.Surjective D.projection.c from
    proj_surjective D.C) x.val.2.2
  let y : D.adelic.Triples := (a ∘ x.val.1, b ∘ x.val.2.1, c)
  have hy : D.projection.triples y = x.val :=
    Prod.ext (funext fun p => ha (x.val.1 p)) (Prod.ext (funext fun σ => hb (x.val.2.1 σ)) hc)
  have hx : D.classes.IsCycle x.val := x.property
  refine ⟨⟨y, ⟨⟨hx.1.comp a, hx.2.1.comp b⟩, ?_⟩⟩, hy⟩
  change D.projection.triples y ∈ D.classes.cycles
  rw [hy]
  exact x.property

theorem cokernelMap_surjective : Function.Surjective D.cokernelMap := by
  intro z
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective D.projection.onH0.range z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D.classes.boundaries w
  obtain ⟨y, hy⟩ := D.exists_lift x
  exact ⟨y, congrArg (fun x => QuotientGroup.mk' D.projection.onH0.range (D.classes.classOf x))
    (Subtype.ext hy)⟩

/-- Correcting a primitive by a continuous diagonal cochain makes it a cycle
exactly when the connecting class vanishes. -/
theorem connecting_eq_one_iff (y : D.lifts) :
    D.connecting y = 1 ↔
      ∃ z : D.adelic.cycles, D.projection.triples z.val = D.projection.triples y.val := by
  change QuotientGroup.mk' _ (D.adelic.differential y.val) = 1 ↔ _
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    have ht : y.val / v ∈ D.adelic.cycles := by
      rw [CoeffComplex.mem_cycles_iff, map_div, he, div_eq_one]
      exact ⟨D.adelic.cochains.div_mem y.property.1 hv.1, rfl⟩
    refine ⟨⟨_, ht⟩, ?_⟩
    change D.projection.triples (y.val / v) = _
    rw [map_div, show D.projection.triples v = 1 from hv.2, div_one]
  · rintro ⟨z, hz⟩
    have h := (D.adelic.mem_cycles_iff z.val).mp z.property
    refine ⟨y.val / z.val, ⟨D.adelic.cochains.div_mem y.property.1 h.1, ?_⟩, ?_⟩
    · change D.projection.triples (y.val / z.val) = 1
      rw [map_div, hz, div_eq_one]
    · rw [map_div, h.2, div_one]

theorem lift_boundary (u : LocallyConstant (Gal F) D.classes.A) (v : D.classes.B) :
    ∃ z : D.adelic.cycles, D.projection.triples z.val = D.classes.boundary (u,v) := by
  obtain ⟨a, ha⟩ : ∃ a : LocallyConstant (Gal F) D.adelic.A, a.map D.projection.a = u :=
    exists_lift_cochain D.A u
  obtain ⟨b, hb⟩ := (show Function.Surjective D.projection.b from proj_surjective D.B) v
  refine ⟨D.adelic.toCycles (adelicCoefficient.1 D).1 (a,b), ?_⟩
  change D.projection.triples (D.adelic.boundary (a,b)) = _
  rw [CoeffComplex.Map.triples_boundary, ha, hb]

theorem ker_cokernelMap : D.cokernelMap.ker = D.connecting.ker := by
  ext y
  let x : D.classes.cycles := ⟨D.projection.triples y.val, y.property.2⟩
  change QuotientGroup.mk' D.projection.onH0.range (D.classes.classOf x) = 1 ↔
    D.connecting y = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, D.connecting_eq_one_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective D.adelic.boundaries w
    change D.classes.classOf (D.projection.cycles z) = D.classes.classOf x at hw
    obtain ⟨⟨u,v⟩, huv⟩ := QuotientGroup.eq.mp hw
    change D.classes.boundary (u,v) = (D.projection.triples z.val)⁻¹ *
      D.projection.triples y.val at huv
    obtain ⟨t, ht⟩ := D.lift_boundary u v
    refine ⟨z * t, ?_⟩
    change D.projection.triples (z.val * t.val) = _
    rw [map_mul, ht, huv, mul_inv_cancel_left]
  · rintro ⟨z, hz⟩
    exact ⟨D.adelic.classOf z, congrArg D.classes.classOf
      (show D.projection.cycles z = x from Subtype.ext hz)⟩

/-- The last map in the adelic exact sequence induces the cokernel isomorphism. -/
def cokernelEquivKerOne : (D.classes.H0 ⧸ D.projection.onH0.range) ≃* D.KerOne :=
  (QuotientGroup.quotientKerEquivOfSurjective D.cokernelMap D.cokernelMap_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq D.ker_cokernelMap).trans
      (QuotientGroup.quotientKerEquivRange D.connecting))

theorem div_mem_range_of_differential_eq (x y : D.lifts)
    (he : D.adelic.differential x.val = D.adelic.differential y.val) :
    D.projectedClass x / D.projectedClass y ∈ D.projection.onH0.range := by
  rw [← map_div, ← QuotientGroup.eq_one_iff]
  change x / y ∈ D.cokernelMap.ker
  rw [D.ker_cokernelMap]
  change D.connecting (x / y) = 1
  rw [map_div, div_eq_one]
  exact congrArg (QuotientGroup.mk' (D.diagonalCochains.map D.adelic.differential)) he

end ThreeTori

/-- The degree-one finiteness input for the three-term complexes in IV.1,
in the presentation by adelic primitives. -/
def ThreeToriKernelFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (D : ThreeTori F), Finite D.KerOne

/-- The character calculation of V.3.1 for a fixed resolution. -/
theorem TorusResolution.separation_iff_finite_kerOne
    {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {q : Geom L.group} {M : StableModel L q} (R : TorusResolution M.i) :
    R.Separation ↔ Finite R.tori.KerOne := by
  rw [R.separation_iff_finite]
  exact ⟨fun _ => Finite.of_equiv _ R.tori.cokernelEquivKerOne.toEquiv,
    fun _ => Finite.of_equiv _ R.tori.cokernelEquivKerOne.symm.toEquiv⟩

end Langlands.Stabilization.TwistedElliptic
