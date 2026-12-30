import Langlands.Stabilization.TwistedElliptic.KernelFamily
import Langlands.Stabilization.TwistedElliptic.KernelFixed
import Langlands.Stabilization.TwistedElliptic.KernelSource

/-! # Finiteness of the adelically trivial degree-one classes of three tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global ClassFieldTheory.Global Adelic GroupScheme.TorusPointsTensorGalois

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

namespace KernelLevel

variable {F : Type u} [Field F] [NumberField F] (D : ThreeTori F)

abbrev Coker := D.classes.H0 ⧸ D.projection.onH0.range

local instance : CommGroup (Coker D) :=
  QuotientGroup.Quotient.commGroup D.projection.onH0.range

def obstruction : D.classes.cycles →* Coker D :=
  (QuotientGroup.mk' D.projection.onH0.range).comp D.classes.classOf

theorem obstruction_surj : Function.Surjective (obstruction D) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

theorem obstruction_proj (z : D.adelic.cycles) : obstruction D (D.projection.cycles z) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨D.adelic.classOf z,rfl⟩

/-- The subgroup of obstructions coming from the last term alone. -/
def lastMap : fixedClasses D.C →* Coker D :=
  (QuotientGroup.mk' D.projection.onH0.range).comp
    (D.classes.edge (fixedClasses D.C).subtype (fun σ x => x.property σ))

theorem last_eq (m : fixedClasses D.C) (x : D.classes.cycles) (hx : x.val = (1,1,m.val)) :
    lastMap D m = obstruction D x := by
  let y : D.classes.cycles := ⟨(1,1,m.val), hx ▸ x.property⟩
  exact congrArg (obstruction D) (show y = x from Subtype.ext hx.symm)

theorem finite_last : Finite (lastMap D).range := by
  refine finite_fixed_image D.C D.torusC (lastMap D) ?_
  intro m p hp e
  let z : D.adelic.cycles := ⟨(1,1,p), by
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro σ
      simp only [Pi.one_apply, map_one, one_mul]
      exact hp σ⟩
  refine (last_eq D m (D.projection.cycles z) ?_).trans (obstruction_proj D z)
  exact Prod.ext (funext fun _ => map_one D.projection.a)
    (Prod.ext (funext fun _ => map_one D.projection.b) e)

/-- After factoring out the last term it suffices to lift the first two cochains. -/
abbrev Reduced := Coker D ⧸ (lastMap D).range

def reduced : D.classes.cycles →* Reduced D :=
  (QuotientGroup.mk' (lastMap D).range).comp (obstruction D)

theorem reduced_eq_one (x : D.classes.cycles) (z : D.adelic.cycles)
    (hd : x.val.1 = (D.projection.cycles z).val.1)
    (hw : x.val.2.1 = (D.projection.cycles z).val.2.1) : reduced D x = 1 := by
  let y := x / D.projection.cycles z
  have hy : y.val.1 = 1 := div_eq_one.mpr hd
  have hw' : y.val.2.1 = 1 := div_eq_one.mpr hw
  have hm : y.val.2.2 ∈ fixedClasses D.C := by
    intro σ
    have e := y.property.2.2.2.2 σ
    rw [hw', Pi.one_apply, map_one, one_mul] at e
    exact e
  change QuotientGroup.mk' (lastMap D).range (obstruction D x) = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨⟨_,hm⟩, (last_eq D _ y (Prod.ext hy (Prod.ext hw' rfl))).trans ?_⟩
  rw [show y = x / D.projection.cycles z from rfl, map_div, obstruction_proj, div_one]

section Level

variable {D} {E : IntermediateField F (AlgebraicClosure F)} [NumberField E] [IsGalois F E]
  [FiniteDimensional F E] {hA : Split D.A E} {hB : Split D.B E}
  (a : cocycles₂ (relativeIdeleClassRepresentation F E))
  (ha : Tate.IsTateClass (relativeIdeleClassRepresentation F E) (H2π _ a))

include ha in
/-- Equality of the finite coordinates implies equality modulo the last term. -/
theorem compare_models {x y : D.classes.cycles} (p : Model D E hA hB x) (q : Model D E hA hB y)
    (m : p.Form a) (n : q.Form a) (he : coord E D m.x = coord E D n.x) :
    reduced D x = reduced D y := by
  have := latticeRepresentation_free F E D.B hB
  have := NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E D.B hB
  obtain ⟨t,ht⟩ := coord_kernel E D hA hB (m.x - n.x) (by rw [map_sub, he, sub_self])
  obtain ⟨s,u,v,hz,hd,hw⟩ := KernelTensor.compare _ _ _ (post D.f E) a ha m n t ht
  obtain ⟨z,hz₁,hz₂⟩ := lift_source E D hA hB s hz a
  let U : LocallyConstant (Gal F) D.classes.A :=
    ⟨fun σ => value E hA (u (res E σ)), (res_lc E).comp (fun g => value E hA (u g))⟩
  let V : D.classes.B := value E hB v
  obtain ⟨b,hb⟩ := D.lift_boundary U V
  have hb' : (D.projection.cycles (z*b)).val = D.projection.triples z.val * D.classes.boundary (U,V) := by
    change D.projection.triples (z.val*b.val) = _
    rw [map_mul,hb]
  apply div_eq_one.mp
  rw [← map_div]
  apply reduced_eq_one D _ (z*b)
  · rw [hb']
    funext ⟨σ,τ⟩
    change x.val.1 (σ,τ) / y.val.1 (σ,τ) = proj D.A (z.val.1 (σ,τ)) *
      (classAction D.A σ (value E hA (u (res E τ))) * value E hA (u (res E σ)) /
        value E hA (u (res E (σ*τ))))
    rw [← p.hd, ← q.hd, ← value_sub, hd, value_add, value_add, value_sub, value_act, hz₂,
      map_mul (res E), div_mul_eq_mul_div]
  · rw [hb']
    funext σ
    change x.val.2.1 σ / y.val.2.1 σ = proj D.B (z.val.2.1 σ) *
      (classMap D.f (value E hA (u (res E σ))) * classAction D.B σ (value E hB v) / value E hB v)
    rw [← p.hw, ← q.hw, ← value_sub, hw, value_add, value_sub, value_act, hz₁, Pi.one_apply,
      map_one, one_mul, mul_div_assoc]
    exact congrArg (fun t => t * (classAction D.B σ (value E hB v) / value E hB v))
      (value_push D.f E hA hB (u (res E σ)))

end Level

theorem finite_reduced : Finite (Reduced D) := by
  classical
  have := finite_bound D
  by_contra h
  let : Infinite (Reduced D) := ⟨h⟩
  let N := Nat.card (Bound D)
  let z (i : Fin (N + 1)) := Infinite.natEmbedding (Reduced D) i.val
  have hsur : Function.Surjective (reduced D) :=
    (QuotientGroup.mk'_surjective (lastMap D).range).comp (obstruction_surj D)
  choose y hy using fun i => hsur (z i)
  obtain ⟨L,hA,hB,hL⟩ := common_level y
  have : NumberField L := NumberField.of_module_finite F L
  let p (i) := Classical.choice (hL i)
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective (H2π (relativeIdeleClassRepresentation F L))).mp
    inferInstance (fundamentalClasses F L)
  have ht : Tate.IsTateClass (relativeIdeleClassRepresentation F L) (H2π _ a) := by
    rw [ha]
    exact fundamentalTate F L
  let m (i) := Classical.choice ((p i).exists_form a ht)
  let key (i : Fin (N+1)) : Bound D := ⟨coord L.toIntermediateField D (m i).x,
    coord_torsion L.toIntermediateField D hB _ _ (m i).norm⟩
  have hinj : Function.Injective key := by
    intro i j hij
    have he := compare_models a ht (p i) (p j) (m i) (m j) (congrArg Subtype.val hij)
    rw [hy, hy] at he
    exact Fin.ext ((Infinite.natEmbedding (Reduced D)).injective he)
  have hc : Nat.card (Fin (N+1)) ≤ N := Nat.card_le_card_of_injective key hinj
  rw [Nat.card_fin] at hc
  exact Nat.not_succ_le_self N hc

theorem finite_coker : Finite (Coker D) := by
  have := finite_reduced D
  exact ((lastMap D).range.finite_iff_finite_and_finiteIndex).mpr
    ⟨finite_last D, Subgroup.finiteIndex_of_finite_quotient⟩

end KernelLevel

/-- Degree-one adelic kernel finiteness for three tori over a number field. -/
theorem threeToriKernelFiniteness : ThreeToriKernelFinitenessStatement.{u} := by
  intro F _ _ D
  have := KernelLevel.finite_coker D
  exact Finite.of_equiv _ D.cokernelEquivKerOne.toEquiv

end Langlands.Stabilization.TwistedElliptic
