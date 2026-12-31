import Langlands.TraceFormula.Ordinary.OutsideKernelHecke
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Passing algebraic parameter bounds from kernels to operator entries -/

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Analysis.NormalizedAverage
open scoped CompactlySupported InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

section Compact

private theorem dual_top {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (U : Submodule ℂ (Module.Dual ℂ E)) (hu : U.dualCoannihilator = ⊥) : U = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℂ) (V := E) (W := U), hu,
    Submodule.dualAnnihilator_bot]

variable {K X : Type} [TopologicalSpace K] (S : Submodule ℂ (X → ℂ))

/-- On a finite space of profiles, every linear functional preserves any
linear condition on the dependence of point evaluations on a parameter. -/
theorem functional_mem (W : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ W]
    (a : X → C(K, ℂ)) (ha : ∀ x, a x ∈ W) (h : ∀ k, (fun x => a x k) ∈ S)
    (L : C(K, ℂ) →ₗ[ℂ] ℂ) : (fun x => L (a x)) ∈ S := by
  let J : Module.Dual ℂ W →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun l x => l ⟨a x, ha x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U := S.comap J
  have hu : U.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    change v = 0
    apply Subtype.ext
    ext k
    let D : Module.Dual ℂ W :=
      { toFun := fun a => a.val k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (Submodule.mem_dualCoannihilator v).mp hv D (h k)
  change L.comp W.subtype ∈ U
  rw [dual_top (E := ↥W) U hu]
  exact Submodule.mem_top

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk]

/-- The bilinear row integral as a linear functional of the continuous row. -/
def rowFunctional (v : Lp ℂ 2 dk) : C(K, ℂ) →ₗ[ℂ] ℂ where
  toFun z := ⟪ContinuousMap.toLp 2 dk ℂ (star z), v⟫_ℂ
  map_add' a b := by rw [star_add, map_add, inner_add_left]
  map_smul' c a := by
    rw [star_smul, map_smul, inner_smul_left, RingHom.id_apply, smul_eq_mul]
    simp

theorem profile_entry_mem (B : X → C(K × K, ℂ))
    (W Z : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (hw : ∀ x l, (⟨fun k => B x (k,l), by fun_prop⟩ : C(K, ℂ)) ∈ W)
    (hz : ∀ x k, (B x).curry k ∈ Z)
    (h : ∀ k l, (fun x => B x (k,l)) ∈ S) (u v : Lp ℂ 2 dk) :
    (fun x => ⟪u, ContinuousMap.toLp 2 dk ℂ (continuousKernelProfile dk (B x) v)⟫_ℂ) ∈ S := by
  let L := (innerSL ℂ u).toLinearMap.comp (ContinuousMap.toLp 2 dk ℂ).toLinearMap
  refine functional_mem S W (fun x => continuousKernelProfile dk (B x) v)
    (fun x => profile_mem dk (B x) W W.closed_of_finiteDimensional (hw x) v) ?_ L
  intro k
  exact functional_mem S Z (fun x => (B x).curry k) (fun x => hz x k) (h k)
    (rowFunctional dk v)

end Compact

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group M] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  (I : IwasawaChart G M) (f : C_c(G, ℂ)) (dm : Measure M) (du : Measure I.U)
  (dk : Measure I.K) [IsFiniteMeasureOnCompacts dm] [IsFiniteMeasureOnCompacts du]
  [IsFiniteMeasure dk]

/-- The profiles of right compact translates lie in a finite-dimensional space. -/
def RightFinite : Prop :=
  ∃ Z : Submodule ℂ (I.K → ℂ), FiniteDimensional ℂ Z ∧
    ∀ g : G, (fun k : I.K => f (g * k.val)) ∈ Z

theorem row_mem (w : C(M, ℂ)) (Z : Submodule ℂ C(I.K, ℂ))
    (hc : IsClosed (Z : Set C(I.K, ℂ)))
    (h : ∀ g : G, (⟨fun k : I.K => f (g * k.val), by fun_prop⟩ : C(I.K, ℂ)) ∈ Z)
    (k : I.K) : (kernel I f dm du w).toContinuousMap.curry k ∈ Z := by
  let b : M × I.U → C(I.K, ℂ) := fun p =>
    ⟨fun l => w p.1 * f (k.val⁻¹ * (I.i p.1 * p.2.val) * l.val), by fun_prop⟩
  have hb : Continuous b := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [b, ContinuousMap.coe_mk]
    fun_prop
  have hs : HasCompactSupport b := by
    obtain ⟨s, hs, hz⟩ := support_box I f
    apply HasCompactSupport.intro hs
    rintro ⟨m,u⟩ hp
    ext l
    exact mul_eq_zero_of_right _ (hz m u hp k l)
  have hi := hb.integrable_of_hasCompactSupport hs (μ := dm.prod du)
  have he : (kernel I f dm du w).toContinuousMap.curry k = ∫ p, b p ∂dm.prod du := by
    ext l
    rw [ContinuousMap.integral_apply hi]
    rfl
  rw [he]
  exact integral_mem_of_isClosed Z hc hi (fun p => Z.smul_mem (w p.1)
    (h (k.val⁻¹ * (I.i p.1 * p.2.val))))

private theorem finite_continuous_profiles {K : Type} [TopologicalSpace K]
    (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (W.comap (ContinuousMap.coeFnLinearMap (α := K) (M := ℂ) ℂ)) := by
  let c := ContinuousMap.coeFnLinearMap (α := K) (M := ℂ) ℂ
  let V := W.comap c
  let u : V →ₗ[ℂ] W := (c.domRestrict V).codRestrict W (fun p => p.property)
  have hu : Function.Injective u := by
    intro a b h
    apply Subtype.ext
    exact ContinuousMap.ext (congrFun (congrArg (fun z : W => z.val) h))
  exact FiniteDimensional.of_injective u hu

theorem operator_entry_mem {X : Type} (S : Submodule ℂ (X → ℂ)) (w : X → C(M, ℂ))
    (hl : LeftFinite I f) (hr : RightFinite I f)
    (h : ∀ k l : I.K, (fun x => kernel I f dm du (w x) (k,l)) ∈ S)
    (u v : Lp ℂ 2 dk) : (fun x => ⟪u, operator I f dm du dk (w x) v⟫_ℂ) ∈ S := by
  obtain ⟨W, hW, a⟩ := hl
  obtain ⟨Z, hZ, b⟩ := hr
  let c := ContinuousMap.coeFnLinearMap (α := I.K) (M := ℂ) ℂ
  have := finite_continuous_profiles W
  have := finite_continuous_profiles Z
  exact profile_entry_mem S dk (fun x => (kernel I f dm du (w x)).toContinuousMap)
    (W.comap c) (Z.comap c)
    (fun x => column_mem I f dm du (w x) _ (W.comap c).closed_of_finiteDimensional a)
    (fun x => row_mem I f dm du (w x) _ (Z.comap c).closed_of_finiteDimensional b) h u v

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped _root_.CategoryTheory.MonObj
open private finite_cosets from Langlands.TraceFormula.Ordinary.OutsideKernelHecke

theorem rightFinite_ordinary {F : Type} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
    {N : Type} [Group N] [TopologicalSpace N]
    (J : IwasawaChart (AdelicGroupPoints F A) N)
    (D : TestCompacts F A) (a : D.ordinary.space)
    (hK : ∀ k : J.K, infinite F A k.val ∈ D.K) :
    RightFinite J (adelicTest D a) := by
  obtain ⟨b,hb⟩ := a.property.2.2.2
  let q : J.K → FiniteAdelicGroupPoints F A := fun k => finite F A k.val
  let t : J.K → D.ordinary.K := fun k => ⟨infinite F A k.val, hK k⟩
  obtain ⟨s,j,hj⟩ := finite_cosets q ((finite F A).continuous.comp continuous_subtype_val) b.level
  let T : (↥s → b.coeff) →ₗ[ℂ] (J.K → ℂ) :=
    { toFun := fun v k => (v (j k)).val (t k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : FiniteDimensional ℂ b.coeff := b.finite
  refine ⟨LinearMap.range T, Module.Finite.range T, ?_⟩
  intro g
  refine ⟨fun y => ⟨_, hb.2.1 (g * ofFinite F A y.val)⟩, ?_⟩
  funext k
  let z := (j k).val⁻¹ * q k
  have he : k.val = ofFinite F A (j k).val * ofInfinite F A (t k).val * ofFinite F A z := by
    apply (AdelicGroupPoints.split F A).injective
    rw [split_apply, split_apply]
    simp only [map_mul, infinite_ofFinite, infinite_ofInfinite, finite_ofFinite,
      finite_ofInfinite, one_mul, mul_one, z, mul_inv_cancel_left]
    rfl
  change a.val (g * ofFinite F A (j k).val * ofInfinite F A (t k).val) = a.val (g * k.val)
  conv_rhs => rw [he, ← mul_assoc, ← mul_assoc]
  exact (hb.2.2.2 z (hj k) (g * ofFinite F A (j k).val * ofInfinite F A (t k).val)).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
