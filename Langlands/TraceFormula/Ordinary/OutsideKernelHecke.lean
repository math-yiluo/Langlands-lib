import Langlands.TraceFormula.Ordinary.OutsideKernelFinite
import Langlands.TraceFormula.Ordinary.NormOneTest
import Langlands.Global.AdelicGroupProduct

/-! # Compact profiles of ordinary adelic Hecke tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

private theorem finite_cosets {X H : Type} [TopologicalSpace X] [CompactSpace X]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (q : X → H)
    (hq : Continuous q) (U : OpenSubgroup H) :
    ∃ (s : Finset H) (j : X → s), ∀ x, (j x).val⁻¹ * q x ∈ U := by
  classical
  let O := fun h : H => {x : X | h⁻¹ * q x ∈ U}
  have ho (h : H) : IsOpen (O h) := U.isOpen.preimage (continuous_const.mul hq)
  have hU : Set.univ ⊆ ⋃ h, O h := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨q x, by simp [O]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O ho hU
  have he (x : X) : ∃ h : s, h.val⁻¹ * q x ∈ U := by
    obtain ⟨h, hm, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨h,hm⟩, hx⟩
  choose j hj using he
  exact ⟨s,j,hj⟩

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {M : Type} [Group M] [TopologicalSpace M]
  (I : IwasawaChart (AdelicGroupPoints F G) M)
  (D : TestCompacts F G) (f : D.ordinary.space)

/-- Keep a Hecke test on the full adelic group. -/
def adelicTest : C_c(AdelicGroupPoints F G, ℂ) :=
  ⟨⟨f.val, (D.isTest f).1.1⟩, (D.isTest f).2.1⟩

/-- The full compact subgroup can have any finite projection. -/
theorem leftFinite_ordinary
    (hK : ∀ k : I.K, infinite F G k.val ∈ D.K) :
    LeftFinite I (adelicTest D f) := by
  obtain ⟨b,hb⟩ := f.property.2.2.2
  let q : I.K → FiniteAdelicGroupPoints F G := fun k => finite F G k.val
  let a : I.K → D.ordinary.K := fun k => ⟨infinite F G k.val, hK k⟩
  obtain ⟨s,j,hj⟩ := finite_cosets q ((finite F G).continuous.comp continuous_subtype_val) b.level
  let T : (↥s → b.coeff) →ₗ[ℂ] (I.K → ℂ) :=
    { toFun := fun v k => (v (j k)).val (a k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : FiniteDimensional ℂ b.coeff := b.finite
  refine ⟨LinearMap.range T, Module.Finite.range T, ?_⟩
  intro g
  refine ⟨fun y => ⟨_, hb.1 ((ofFinite F G y.val)⁻¹ * g)⟩, ?_⟩
  funext k
  let z := (j k).val⁻¹ * q k
  have he : k.val = ofFinite F G (j k).val * ofInfinite F G (a k).val * ofFinite F G z := by
    apply (AdelicGroupPoints.split F G).injective
    rw [split_apply, split_apply]
    simp only [map_mul, infinite_ofFinite, infinite_ofInfinite, finite_ofFinite,
      finite_ofInfinite, one_mul, mul_one, z, mul_inv_cancel_left]
    rfl
  change f.val ((ofInfinite F G (a k).val)⁻¹ * ((ofFinite F G (j k).val)⁻¹ * g)) =
    f.val (k.val⁻¹ * g)
  conv_rhs => rw [he, mul_inv_rev, mul_inv_rev, ← map_inv, mul_assoc, mul_assoc,
    hb.2.2.1 z⁻¹ (b.level.inv_mem (hj k))]

variable [LocallyOfFiniteType G.X.hom] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (dm : Measure M) (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts dm] [IsFiniteMeasureOnCompacts du] [IsFiniteMeasure dk]
  [SFinite dm] [SFinite du]

theorem trace_ordinary (hK : ∀ k : I.K, infinite F G k.val ∈ D.K) (δ χ : C(M, ℂ)) :
    IsTraceClass (operator I (adelicTest D f) dm du dk (δ * χ)) ∧
    operatorTrace (operator I (adelicTest D f) dm du dk (δ * χ)) =
      ∫ m, descend I (adelicTest D f) du dk δ m * χ m ∂dm := by
  have h := leftFinite_ordinary I D f hK
  exact ⟨traceClass I _ dm du dk h _, trace_of_leftFinite I _ dm du dk h δ χ⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
