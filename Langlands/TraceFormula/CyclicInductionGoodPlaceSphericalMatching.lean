import Langlands.TraceFormula.CyclicInductionInertSphericalTensorMatching
import Langlands.TraceFormula.CyclicInductionSplitSphericalInsertion
import Langlands.TraceFormula.CyclicInductionLocalAlgebras
import Langlands.TraceFormula.CyclicInductionFiniteLevel
import Langlands.TraceFormula.CyclicInductionIntegralBasis

/-! # Spherical tests for the finite-level cyclic induction comparison -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u uι

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private theorem sum_single_apply {ι : Type uι} {A : Type u} [Fintype ι] [DecidableEq A] (α : ι → A)
    (f : A → ℂ) :
    (∑ j, Finsupp.single (α j) (1 : ℂ)).sum (fun β z => z * f β) = ∑ j, f (α j) := by
  change Finsupp.linearCombination ℂ f (∑ j, Finsupp.single (α j) (1 : ℂ)) = _
  simp only [map_sum, Finsupp.linearCombination_single, one_smul]

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
  (v : Langlands.Global.FinitePlace K) {l m : ℕ}

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "Pᵤ" q => CompletionPadic.padicField (q : W).1
set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "UpperTests" => (∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m)
set_option hygiene false in local notation "μG" => finiteIntegralHaar K (r + 1) v
set_option hygiene false in local notation "μH" => finiteWeilProductHaar K L (m + 1) v

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ :=
  (CompletionPadic.topologicalData v).localField
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary)

set_option maxHeartbeats 3200000 in
/-- Every lower spherical test has a finite sum of upper spherical tensors
that matches it and computes the induced Satake evaluation. -/
def HasCyclicInductionSphericalMatchingAt : Prop :=
  ∀ φ : SphericalHeckeAlgebra P r,
    ∃ u : UpperTests →₀ ℂ,
      AreWeightedTransferMatching (algebraRestrictionEmbedding
        (show Module.Basis (Fin (l + 1)) Fᵥ Eᵥ from b.baseChange Fᵥ) (m + 1))
        ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG μH (finiteSphericalTest v r φ)
        (fun x => u.sum fun α z => z * ∏ q : W,
          α q (finiteTensorGLCoordinates K L v (m + 1) x q)) ∧
      ∀ (s : Eigenvalues (r + 1)) (t : W → Eigenvalues (m + 1))
        (ω : SphericalHeckeAlgebra P r →ₐ[ℂ] ℂ)
        (η : ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m →ₐ[ℂ] ℂ),
        IsSatakeCharacter P r s ω → (∀ q, IsSatakeCharacter (Pᵤ q) m (t q) (η q)) →
        s.eulerPolynomial = ∏ q, Polynomial.expand ℂ (q.1.asIdeal.inertiaDeg (𝓞 K)) (t q).eulerPolynomial →
        ω φ = u.sum fun α z => z * ∏ q, η q (α q)

omit [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] in
private theorem inertiaDeg_eq_finrank (q : W) (hRam : q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    letI : q.1.asIdeal.LiesOver v.asIdeal := q.2
    q.1.asIdeal.inertiaDeg (𝓞 K) = Module.finrank Fᵥ (q.1.adicCompletion L) := by
  let : q.1.asIdeal.LiesOver v.asIdeal := q.2
  rw [localDegree_eq v q.1, hRam, one_mul]

omit [FiniteDimensional K L] in
private theorem splitCharacter (w : W) (hNorm : χ.HasNormKernel L)
    (hDegree : Module.finrank Fᵥ (w.1.adicCompletion L) = 1) :
    cyclicInductionPlaceCharacter χ hχ (.inr v) = 1 := by
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  apply MonoidHom.ext
  intro a
  change a ∈ (cyclicInductionPlaceCharacter χ hχ (.inr v)).ker
  rw [cyclicInductionPlaceCharacter_ker_finite v w χ hχ hNorm]
  refine ⟨Units.map (algebraMap Fᵥ (w.1.adicCompletion L)).toMonoidHom a, ?_⟩
  apply Units.ext
  let a' : Fᵥˣ := a
  change Algebra.norm Fᵥ (algebraMap Fᵥ (w.1.adicCompletion L) a'.val) = a'.val
  rw [Algebra.norm_algebraMap, hDegree, pow_one]

set_option maxHeartbeats 3200000 in
private theorem sphericalMatching_split
    (hσ : IsCyclicAlgebra σ (l + 1)) (hNorm : χ.HasNormKernel L)
    (hSplit : IsCyclicShiftSplit K L Fᵥ σ (l + 1))
    (hDegree : ∀ q : W, Module.finrank Fᵥ (q.1.adicCompletion L) = 1)
    (hRam : ∀ q : W, q.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hNZ : e₀ ≠ 0) (hSign : σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀) :
    HasCyclicInductionSphericalMatchingAt (m := m) v σ b e₀ χ hχ := by
  classical
  intro φ
  obtain ⟨c, hShift⟩ := hSplit
  let τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ := tensorFactorAut Fᵥ σ
  let bD : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ := b.baseChange Fᵥ
  let eD : Eᵥ := Algebra.TensorProduct.includeRight e₀
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hτ : IsCyclicAlgebra τ (l + 1) := hσ.scalarExtension Fᵥ
  have hUnit : IsUnit eD :=
    (isUnit_iff_ne_zero.mpr hNZ).map (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ)
  have hEig : τ eD = (-1) ^ ((m + 1) * ((l + 1) - 1)) * eD := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
    rw [hSign, map_mul, map_pow, map_neg, map_one]
  have hCoordinates := splitUpperPlaceCoordinates K L v (l + 1) c
  obtain ⟨index, _, _, _, _⟩ := hCoordinates
  let w : W := index.symm 0
  have hκ := splitCharacter v χ hχ w hNorm (hDegree w)
  have hΔ : cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀ (.inr v) =
      algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue Fᵥ).toMonoidHom
        bD 1 τ eD := by
    unfold cyclicInductionPlaceFactor
    rw [hκ, cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue v]
    rfl
  have hInsertion := cyclicInductionSplitSphericalInsertion (m := m) v c τ bD eD
    hτ hShift hUnit hEig φ
  obtain ⟨N, α, hMatch, hSatake⟩ := hInsertion
  let u : UpperTests →₀ ℂ := ∑ j, Finsupp.single (α j) 1
  refine ⟨u, ?_, ?_⟩
  · have hFun :
        (fun x : GeneralLinear (m + 1) Eᵥ => u.sum fun β z => z * ∏ q : W,
          β q (finiteTensorGLCoordinates K L v (m + 1) x q)) =
        (fun x => ∑ j, ∏ q, α j q (finiteTensorGLCoordinates K L v (m + 1) x q)) := by
      funext x
      exact sum_single_apply α _
    rw [hFun, hΔ, hκ, MonoidHom.one_comp]
    exact hMatch
  · intro s t ω η hω hη hEuler
    have hEuler₀ : s.eulerPolynomial = ∏ q, (t q).eulerPolynomial :=
      hEuler.trans (Finset.prod_congr rfl fun q _ => by
        rw [inertiaDeg_eq_finrank v q (hRam q), hDegree q, Polynomial.expand_one])
    exact (hSatake s t ω η hω hη hEuler₀).trans
      (sum_single_apply α (fun β : UpperTests => ∏ q : W, η q (β q))).symm

set_option maxHeartbeats 3200000 in
private theorem sphericalMatching_inert
    (hFL : CyclicInductionFundamentalLemmaStatement.{u,u}) (hσ : IsCyclicAlgebra σ (l + 1))
    (hNorm : χ.HasNormKernel L) (w : W) (hw : ∀ q, q = w)
    (hDegree : Module.finrank Fᵥ (w.1.adicCompletion L) = l + 1)
    (hRam : w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hLarge : r + 1 < CompletionPadic.residuePrime v)
    (hBasis : ∀ x : w.1.adicCompletion L, x ∈ w.1.adicCompletionIntegers L ↔
      ∀ i, (inductionBasisAtUniquePlace w hw b).repr x i ∈ v.adicCompletionIntegers K)
    (hNZ : e₀ ≠ 0) (hSign : σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀)
    (hInt : algebraMap L (w.1.adicCompletion L) e₀ ∈ w.1.adicCompletionIntegers L)
    (hIntInv : algebraMap L (w.1.adicCompletion L) e₀⁻¹ ∈ w.1.adicCompletionIntegers L) :
    HasCyclicInductionSphericalMatchingAt (m := m) v σ b e₀ χ hχ := by
  classical
  have hInsertion := cyclicInductionInertSphericalTensorMatching (m := m) v w hw σ b e₀ χ hχ
    hFL hσ hNorm hRam hLarge hBasis hNZ hSign hInt hIntInv
  obtain ⟨A, hMatch, hSatake⟩ := hInsertion
  intro φ
  let : Unique W := ⟨⟨w⟩, hw⟩
  let α : UpperTests := fun q => (hw q).symm ▸ A φ
  have hα : α w = A φ := by simp [α]
  let u : UpperTests →₀ ℂ := Finsupp.single α 1
  refine ⟨u, ?_, ?_⟩
  · have hFun :
        (fun x : GeneralLinear (m + 1) Eᵥ => u.sum fun β z => z * ∏ q : W,
          β q (finiteTensorGLCoordinates K L v (m + 1) x q)) =
        (fun x => A φ (finiteTensorGLCoordinates K L v (m + 1) x w)) := by
      funext x
      simp only [u, Finsupp.sum_single_index, zero_mul, one_mul, Fintype.prod_unique]
      exact congrArg (fun f : SphericalHeckeAlgebra (Pᵤ w) m =>
        f (finiteTensorGLCoordinates K L v (m + 1) x w)) hα
    rw [hFun]
    exact hMatch φ
  · intro s t ω η hω hη hEuler
    have hEuler₀ : s.eulerPolynomial = Polynomial.expand ℂ (l + 1) (t w).eulerPolynomial := by
      simpa only [Fintype.prod_unique, hw default, inertiaDeg_eq_finrank v w hRam, hDegree] using hEuler
    have hEval := DFunLike.congr_fun (hSatake s (t w) ω (η w) hω (hη w) hEuler₀) φ
    calc
      ω φ = η w (A φ) := hEval.symm
      _ = η w (α w) := congrArg (η w) hα.symm
      _ = _ := by
        simp only [u, Finsupp.sum_single_index, zero_mul, one_mul, Fintype.prod_unique]
        rfl

/-- At an unramified good place of a prime degree cyclic extension, the matching
and Satake identities hold in either decomposition type. -/
def CyclicInductionGoodPlaceSphericalMatchingStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (v : Langlands.Global.FinitePlace K) {l m : ℕ} (σ : L ≃ₐ[K] L)
    (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary) : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  (l + 1).Prime → IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L →
  r + 1 < CompletionPadic.residuePrime v →
  (∀ (w : W) (hw : ∀ q, q = w) (x : w.1.adicCompletion L),
    x ∈ w.1.adicCompletionIntegers L ↔
      ∀ i, (inductionBasisAtUniquePlace w hw b).repr x i ∈ v.adicCompletionIntegers K) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  (∀ w : W, w.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
    algebraMap L (w.1.adicCompletion L) e₀ ∈ w.1.adicCompletionIntegers L ∧
    algebraMap L (w.1.adicCompletion L) e₀⁻¹ ∈ w.1.adicCompletionIntegers L) →
  HasCyclicInductionSphericalMatchingAt (m := m) v σ b e₀ χ hχ

set_option maxHeartbeats 1300000 in
theorem cyclicInductionGoodPlaceSphericalMatching :
    CyclicInductionGoodPlaceSphericalMatchingStatement (m := m) v σ b e₀ χ hχ := by
  intro hFL hPrime hσ hNorm hLarge hBasis hNZ hSign hRam
  have hCases := (cyclicInductionLocalAlgebras σ (l + 1) hPrime hσ).1 v
  rcases hCases with ⟨hSplit, hDegree⟩ | ⟨w, hw, hDegree⟩
  · exact sphericalMatching_split v σ b e₀ χ hχ hσ hNorm hSplit hDegree
      (fun q => (hRam q).1) hNZ hSign
  · exact sphericalMatching_inert v σ b e₀ χ hχ hFL hσ hNorm w hw hDegree
      (hRam w).1 hLarge (hBasis w hw) hNZ hSign (hRam w).2.1 (hRam w).2.2

/-- A finite level containing prescribed base and upper places can be chosen
so that spherical test matching and its Satake evaluation hold everywhere
outside the base level. -/
def CyclicInductionCofiniteSphericalMatchingStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {l m : ℕ} (σ : L ≃ₐ[K] L)
    (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary) : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  (l + 1).Prime → IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  ∀ (T : Finset (Langlands.Global.FinitePlace K)) (U : Finset (Langlands.Global.FinitePlace L)),
    ∃ S : Finset (Langlands.Global.FinitePlace K), T ⊆ S ∧ U ⊆ cyclicInductionUpperLevel (E := L) S ∧
      ∀ p ∉ S, χ.IsUnramifiedAt p ∧
        (∀ w : FinitePlacesAbove L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
        HasCyclicInductionSphericalMatchingAt (m := m) p σ b e₀ χ hχ

set_option maxHeartbeats 2400000 in
theorem cyclicInductionCofiniteSphericalMatching :
    CyclicInductionCofiniteSphericalMatchingStatement (m := m) σ b e₀ χ hχ := by
  classical
  intro hFL hPrime hσ hNorm hNZ hSign T U
  have hBasis := cyclicInductionIntegralBasis b
  let B := (Filter.eventually_cofinite.mp hBasis).toFinset
  have hLevel := cyclicInductionFiniteLevel (F := K) (E := L) (T ∪ B) U χ e₀ (r + 1)
  obtain ⟨S, hS, hU, hGood⟩ := hLevel
  refine ⟨S, fun p hp => hS (Finset.mem_union_left _ hp), hU, fun p hp => ?_⟩
  have hb : p ∉ B := fun h => hp (hS (Finset.mem_union_right _ h))
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
  obtain ⟨hUnram, hLarge, hRam⟩ := hGood p hp
  exact ⟨hUnram, fun q => (hRam q).1, cyclicInductionGoodPlaceSphericalMatching
    (m := m) p σ b e₀ χ hχ hFL hPrime hσ hNorm hLarge hb hNZ hSign hRam⟩

end Langlands.TraceFormula
