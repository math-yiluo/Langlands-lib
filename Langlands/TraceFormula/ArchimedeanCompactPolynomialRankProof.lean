import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Archimedean.CompactCoefficientIdentity
import Langlands.Representation.Archimedean.CompactCyclicCornerIdentity
import Langlands.Representation.Archimedean.UnitaryOperatorIdentityDensity
import Langlands.TraceFormula.ArchimedeanCompactPolynomialReproducingWeight
import Langlands.TraceFormula.ArchimedeanPolynomialTensorCyclic

/-! # Polynomial rank bounds for standard compact averaging -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Archimedean

universe uF uE

variable (F : Type uF) [Field F] [NumberField F] (n : ℕ)

local notation "G" => InfiniteAdelicGL F n
local notation "K" => standardInfiniteCompact F n
local notation "J" d:max => PolynomialTensorWord F n d

private theorem polynomialTensorCoefficientDetection :
    CompactCoefficientDetection (polynomialTensorRepresentation F n)
      (continuous_polynomialTensorRepresentation F n) := by
  intro S hS L hL hcoeff
  apply polynomialTensorCoefficient_detects_zero F n S hS L hL
  intro d i j
  let x : EuclideanSpace ℂ (J d) := PiLp.single 2 j (1 : ℂ)
  let l : EuclideanSpace ℂ (J d) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : J d => ℂ) i
  have he : CompactAverageKernel.coefficient (polynomialTensorRepresentation F n d)
      (continuous_polynomialTensorRepresentation F n d) S x l =
      polynomialTensorCoefficient F n S d i j := by
    ext g
    change polynomialTensorRepresentation F n d g.val x i = polynomialTensorMatrix F n d g.val i j
    rw [polynomialTensorRepresentation_apply_coord]
    rw [Finset.sum_eq_single j]
    · simp only [x, PiLp.single_eq_same, mul_one]
    · intro k _ hk
      simp only [x, PiLp.single_eq_of_ne 2 hk, mul_zero]
    · simp
  rw [← he]
  exact hcoeff d x l

section CompactWeights

variable [MeasurableSpace (standardInfiniteCompact F n)] [BorelSpace (standardInfiniteCompact F n)]
  (ν : Measure (standardInfiniteCompact F n)) [IsFiniteMeasure ν]

local instance : SecondCountableTopology (standardInfiniteCompact F n) :=
  let : SecondCountableTopology (InfiniteAdelicGL F n) := infiniteGL_secondCountableTopology F n
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private def weightKernel (w : C(K, ℂ)) : CompactAverageKernel.{uF} G :=
  CompactAverageKernel.ofMap ν w ⟨Subtype.val, continuous_subtype_val⟩

private theorem tensor_compactCorner [ν.IsMulRightInvariant] (m d : ℕ)
    (φ ψ : compactPolynomialWeights F n m)
    (a b : Fin (Module.finrank ℂ (compactPolynomialWeights F n m) *
      Module.finrank ℂ (compactPolynomialWeights F n m) + 1) → G) :
    let τ := polynomialTensorRepresentation F n d
    let hτ := continuous_polynomialTensorRepresentation F n d
    let P := (weightKernel F n ν φ.val).action τ hτ
    let Q := (weightKernel F n ν ψ.val).action τ hτ
    interleavedAlternation (fun i => P * τ (b i) * Q) (fun i => P * τ (a i) * Q) = 0 := by
  let τ := polynomialTensorRepresentation F n d
  refine interleavedAlternation_compactAverages_eq_zero_of_cyclicSubspaces
    (standardInfiniteCompact F n) ν τ (continuous_polynomialTensorRepresentation F n d)
    (fun g => ⟨archimedeanAdjoint F n g, polynomialTensorRepresentation_adjoint F n d g⟩) ?_
    (compactPolynomialWeights F n m) (compactPolynomialWeights_rightTranslate F n m) φ ψ a b
  intro W hW hInv
  obtain ⟨v, _, hv, hc⟩ := exists_compactCyclic_invariant F n d W hW hInv
  exact ⟨v, hv, hc⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem finiteDimensional_range_polynomialAverage
    [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (π : G →* (E →L[ℂ] E)) (hπ : IsIrreducibleUnitaryRepresentation π)
    (p : MvPolynomial (Fin (Module.finrank ℝ (ArchimedeanMatrix F n))) ℂ) :
    let P := compactPolynomialAverage ν π hπ.1.1 p
    let D := Module.finrank ℂ (compactPolynomialWeights F n p.totalDegree)
    FiniteDimensional ℂ P.toLinearMap.range ∧ Module.finrank ℂ P.toLinearMap.range ≤ D * D := by
  let m := p.totalDegree
  let W := compactPolynomialWeights F n m
  let D := Module.finrank ℂ W
  let φ : W := ⟨compactCoordinatePolynomial F n p,
    ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl, rfl⟩⟩
  let φinv : W := ⟨φ.val.comp ⟨Inv.inv, continuous_inv⟩, compactPolynomialWeights_inv F n m φ⟩
  let ψ : W := ⟨star φinv.val, compactPolynomialWeights_star F n m φinv⟩
  let hcont := hπ.1.1
  let P := weightKernel F n ν φ.val
  let Q := weightKernel F n ν ψ.val
  have hP : P.action π hcont = compactPolynomialAverage ν π hcont p := rfl
  have hQ : (P.action π hcont).adjoint = Q.action π hcont := by
    let σ := π.comp (standardInfiniteCompact F n).subtype
    let hσ : Continuous fun z : K × E => σ z.1 z.2 :=
      hcont.comp (continuous_subtype_val.prodMap continuous_id)
    exact adjoint_compactAverage ν σ hσ (fun k => hπ.1.2 k.val) φ.val ψ.val (fun _ => rfl)
  have hgroup (a b : Fin (D * D + 1) → G) :
      interleavedAlternation (fun i => P.action π hcont * π (b i) * Q.action π hcont)
        (fun i => P.action π hcont * π (a i) * Q.action π hcont) = 0 :=
    interleavedAlternation_compactKernel_corner_eq_zero_of_tests
      (polynomialTensorRepresentation F n) (continuous_polynomialTensorRepresentation F n)
      π hcont (polynomialTensorCoefficientDetection F n) P Q a b
      (fun d => tensor_compactCorner F n ν m d φ ψ a b)
  have hAll (X Y : Fin (D * D + 1) → (E →L[ℂ] E)) :
      interleavedAlternation (fun i => P.action π hcont * Y i * (P.action π hcont).adjoint)
        (fun i => P.action π hcont * X i * (P.action π hcont).adjoint) = 0 := by
    rw [hQ]
    exact interleavedAlternation_corner_eq_zero_of_group_operators π hπ.1.2 hπ.2
      (P.action π hcont) (Q.action π hcont) hgroup X Y
  rw [← hP]
  exact finiteDimensional_range_of_interleavedAlternation_eq_zero (P.action π hcont) D hAll

end CompactWeights

/-- Standard compact polynomial averages in every irreducible unitary
representation have rank bounded polynomially in the total degree. -/
theorem archimedeanCompactPolynomialRank : ArchimedeanCompactPolynomialRankStatement.{uF, uE} := by
  intro F _ _ n _ _ ν hν E _ _ _ π hπ
  let : SecondCountableTopology (InfiniteAdelicGL F n) := infiniteGL_secondCountableTopology F n
  let : SecondCountableTopology (standardInfiniteCompact F n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ν.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace ν
  let : ν.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant ν
  let s := Module.finrank ℝ (ArchimedeanMatrix F n)
  refine ⟨1, s + s, fun p => ?_⟩
  have h := finiteDimensional_range_polynomialAverage F n ν π hπ p
  refine ⟨h.1, h.2.trans ?_⟩
  simpa only [one_mul, pow_add] using Nat.mul_le_mul
    (compactPolynomialWeights_finrank_le F n p.totalDegree)
    (compactPolynomialWeights_finrank_le F n p.totalDegree)

end Langlands.TraceFormula.ArchimedeanUnitary
