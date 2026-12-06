import Langlands.Global.AdelicFunctoriality.CompletedRamification
import Langlands.Global.AdelicFunctoriality.IntegralLocalComparisonProof
import Langlands.Representation.Unramified.WeakTransfer
import Langlands.TraceFormula.CyclicInductionNonregularOrbitVanishing
import Langlands.TraceFormula.GeneralLinearBaseChangeGoodPlaces

/-! # Integral bases at almost all unique finite places -/

noncomputable section

universe uF uE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open IsDedekindDomain Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension Langlands.Unramified
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {l : ℕ} (b : Module.Basis (Fin l) F E)

/-- The basis obtained by completion at the only place above `p` is an integral basis at
almost all such `p`. -/
def CyclicInductionIntegralBasisStatement : Prop :=
  ∀ᶠ p : FinitePlace F in Filter.cofinite,
    ∀ (w : FinitePlacesAbove E p) (hw : ∀ w', w' = w) (x : FiniteCompletion E w.1),
      x ∈ w.1.adicCompletionIntegers E ↔
        ∀ j, (inductionBasisAtUniquePlace w hw b).repr x j ∈ p.adicCompletionIntegers F

set_option maxHeartbeats 6500000 in
theorem cyclicInductionIntegralBasis : CyclicInductionIntegralBasisStatement b := by
  classical
  let Z := NumberField.RingOfIntegers.basis E
  have hCoeff := eventually_forall_algebraMap_mem_placeIntegers F
    (fun ij : Module.Free.ChooseBasisIndex ℤ (𝓞 E) × Fin l => b.repr ((Z ij.1 : 𝓞 E) : E) ij.2)
  have hBasis := eventually_forall_algebraMap_mem_placeIntegers E b
  let S := (Filter.eventually_cofinite.mp hBasis).toFinset
  filter_upwards [hCoeff, SpectralSystem.eventually_avoidsAbove (F := F) S] with p hp hS
  intro w hw x
  let K := FiniteCompletion F p
  let L := FiniteCompletion E w.1
  let B := inductionBasisAtUniquePlace w hw b
  let OF := (p.adicCompletionIntegers F).toSubring
  let OE := (w.1.adicCompletionIntegers E).toSubring
  have hBasisInt (j : Fin l) : B j ∈ OE := by
    simp only [B, inductionBasisAtUniquePlace, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change uniquePlaceTensorEquiv w hw ((1 : K) ⊗ₜ[F] b j) ∈ OE
    rw [uniquePlaceTensorEquiv_apply, finiteTensorMap_one_tmul]
    have he := hS w
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at he
    exact he j
  have hRepr (y : E) (j : Fin l) :
      B.repr (algebraMap E L y) j = algebraMap F K (b.repr y j) := by
    have he := (uniquePlaceTensorEquiv_apply w hw ((1 : K) ⊗ₜ[F] y)).trans
      (finiteTensorMap_one_tmul p y w)
    rw [← he]
    change (b.baseChange K).repr ((uniquePlaceTensorEquiv w hw).symm
      (uniquePlaceTensorEquiv w hw ((1 : K) ⊗ₜ[F] y))) j = _
    rw [AlgEquiv.symm_apply_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  have hAlgInt (y : 𝓞 E) (j : Fin l) : B.repr (algebraMap (𝓞 E) L y) j ∈ OF := by
    change B.repr (algebraMap E L (y : E)) j ∈ OF
    rw [hRepr]
    have hy : (y : E) = ∑ i, (Z.repr y i : ℤ) • ((Z i : 𝓞 E) : E) := by
      conv_lhs => rw [← Z.sum_repr y]
      push_cast
      rfl
    rw [hy, map_sum, Finsupp.finsetSum_apply, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_zsmul, Finsupp.smul_apply, map_zsmul]
    exact zsmul_mem (hp (i, j)) _
  constructor
  · intro hx j
    let y : ∀ q : FinitePlacesAbove E p, FiniteCompletion E q.1 := Pi.single w x
    have hY : y ∈ Set.pi Set.univ (fun q : FinitePlacesAbove E p =>
        (q.1.adicCompletionIntegers E : Set (FiniteCompletion E q.1))) := by
      intro q _
      by_cases h : q = w
      · subst q
        simpa [y] using hx
      · simp [y, Pi.single_eq_of_ne h]
    rw [← (integralLocalTensorComparison F E p).2.1] at hY
    obtain ⟨z, hz⟩ := hY
    have hX : (integralTensorComparison E p (integralTensorInclusion E p z)) w = x :=
      (congrFun hz w).trans (by simp [y])
    rw [← hX]
    clear hz hX
    induction z using TensorProduct.inductionOn with
    | tmul y a =>
      rw [integralTensorInclusion_tmul, integralTensorComparison_tmul, mul_comm]
      change B.repr (algebraMap K L (a : K) * algebraMap (𝓞 E) L y) j ∈ OF
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact OF.mul_mem a.property (hAlgInt y j)
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, Pi.add_apply, Finsupp.add_apply]
      exact OF.add_mem h₁ h₂
  · intro hx
    change x ∈ OE
    rw [← B.sum_repr x]
    refine OE.sum_mem (fun j _ => ?_)
    rw [Algebra.smul_def]
    exact OE.mul_mem ((completionMap_mem_integers_iff p w.1 (B.repr x j)).mpr (hx j)) (hBasisInt j)

end Langlands.TraceFormula
