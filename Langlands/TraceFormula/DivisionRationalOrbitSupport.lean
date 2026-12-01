import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.Algebra.ReducedNormScalarExtension
import Langlands.JacquetLanglands.RegularDivisionParameters

/-! # Division orbit support for a regular local factor -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2300
set_option maxHeartbeats 2700000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.CentralSimple Langlands.JacquetLanglands

section Average

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A finite-coordinate vanishing condition persists under the canonical positive average. -/
theorem canonicalNormOneAverage_eq_zero_of_finiteCoordinate
    (hG : IsConnectedReductive G) (p : Langlands.Global.FinitePlace F)
    (f : AdelicGroupPoints F G → ℂ) (P : PlaceGroupPoints F G (.inr p) → Prop)
    (hf : ∀ y, P (atPlace F G (.inr p) y) → f y = 0)
    (x : normOneSubgroup F G) (hx : P (atPlace F G (.inr p) x.val)) :
    canonicalNormOneAverage F G hG f x = 0 := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hT := (isSplitComponent_canonicalComponent F G).1.1.1
  have hv (a : intrinsicSubgroup F T) : f (positivePointMap F G T i a * x.val) = 0 :=
    hf _ (by rwa [atPlace_positivePointMap_mul F G T i hT p a x.val])
  unfold canonicalNormOneAverage
  change (∫ a : intrinsicSubgroup F T, f (positivePointMap F G T i a * x.val) ∂_) = 0
  rw [show (fun a : intrinsicSubgroup F T => f (positivePointMap F G T i a * x.val)) =
    fun _ => 0 from funext hv, integral_zero]

end Average

section Arithmetic

variable {F K A B : Type} [Field F] [Field K] [Algebra F K]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [Algebra.IsCentral F B] [IsSimpleRing B]

private theorem reducedCharpoly_algEquiv (e : A ≃ₐ[F] B) (a : A) :
    reducedCharpoly F B (e a) = reducedCharpoly F A a := by
  let A₀ : CSA F := { toAlgCat := AlgCat.of F A }
  let B₀ : CSA F := { toAlgCat := AlgCat.of F B }
  let L := finiteGaloisSplittingField F B
  let s := finiteGaloisSplittingChart F B
  let t := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).trans s
  apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  change (reducedCharpoly F B₀ (e a)).map (algebraMap F L) =
    (reducedCharpoly F A₀ a).map (algebraMap F L)
  rw [reducedCharpoly_map_chart_fintype B₀ s, reducedCharpoly_map_chart_fintype A₀ t]
  simp only [t, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_refl, id_eq, AlgEquiv.coe_toAlgHom]

/-- A completion chart computes the localization of the rational reduced polynomial. -/
theorem reducedCharpoly_in_completion_chart
    {Δ : Type} [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
    (t : K ⊗[F] A ≃ₐ[K] Δ) (a : A) :
    reducedCharpoly K Δ (t (1 ⊗ₜ[F] a)) = (reducedCharpoly F A a).map (algebraMap F K) := by
  let A₀ : CSA F := { toAlgCat := AlgCat.of F A }
  let B₀ := Langlands.Brauer.baseChange K A₀
  let : Algebra.IsCentral K (K ⊗[F] A) := B₀.isCentral
  let : IsSimpleRing (K ⊗[F] A) := B₀.isSimple
  let : FiniteDimensional K (K ⊗[F] A) := B₀.fin_dim
  exact (reducedCharpoly_algEquiv t _).trans
    (reducedCharpoly_baseChange A₀ K a)

end Arithmetic

section Division

variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]

set_option hygiene false in
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

variable (p : Langlands.Global.FinitePlace F)

set_option hygiene false in
local notation "K" => FiniteCompletion F p

omit [Algebra.IsCentral F A] in
/-- The finite chart carries localization of a rational division unit to scalar extension. -/
theorem finiteAlgebraPlaceUnitEquiv_rational (r : RationalGroupPoints F D) :
    (finiteAlgebraPlaceUnitEquiv F A p (atPlace F D (.inr p) (rational F D r)) : K ⊗[F] A) =
      1 ⊗ₜ[F] (finiteAlgebraRationalUnit r : A) := by
  let coeffHom := CommAlgCat.ofHom (Algebra.ofId F K)
  have hp : atPlace F D (.inr p) (rational F D r) = (D).affinePointMap coeffHom r := by
    change (D).affinePointMap (CommAlgCat.ofHom (adeleProjection F (.inr p)))
      ((D).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F (Adeles F))) r) = _
    rw [← MonoidHom.comp_apply, ← GroupScheme.affinePointMap_comp]
    have he : CommAlgCat.ofHom (Algebra.ofId F (Adeles F)) ≫
        CommAlgCat.ofHom (adeleProjection F (.inr p)) = coeffHom := by
      ext1
      exact Subsingleton.elim _ _
    exact congrArg (fun f => (D).affinePointMap f r) he
  rw [hp]
  change (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F K)
      ((algSpec (CommRingCat.of F)).map coeffHom.op ≫ r) : K ⊗[F] A) = _
  rw [FiniteAlgebraUnits.affinePointsEquiv_naturality]
  let u := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F) r
  change Algebra.TensorProduct.map (Algebra.ofId F K) (AlgHom.id F A) u.val =
    1 ⊗ₜ[F] Algebra.TensorProduct.lid F A u.val
  have htensor (x : F ⊗[F] A) :
      Algebra.TensorProduct.map (Algebra.ofId F K) (AlgHom.id F A) x =
        1 ⊗ₜ[F] Algebra.TensorProduct.lid F A x := by
    refine TensorProduct.inductionOn x (fun c a => ?_) (fun x y hx hy => ?_)
    · simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, AlgHom.id_apply]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    · rw [map_add, map_add, TensorProduct.tmul_add, hx, hy]
  exact htensor u.val

variable {Δ : Type} [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
  (t : K ⊗[F] A ≃ₐ[K] Δ)

set_option hygiene false in
local notation "chart" => (finiteAlgebraPlaceUnitEquiv F A p).trans
  (Units.mapEquiv t.toRingEquiv.toMulEquiv)

/-- A rational division element with inseparable reduced polynomial cannot
contribute when the test has a regular finite factor. -/
theorem canonicalNormOneAverage_eq_zero_of_inseparable
    (hD : IsConnectedReductive D)
    (S : Finset (Langlands.Global.FinitePlace F)) (hp : p ∈ S)
    (fInf : InfiniteAdelicGroupPoints F D → ℂ)
    (φ : ∀ q : Langlands.Global.FinitePlace F, PlaceGroupPoints F D (.inr q) → ℂ)
    (U : ∀ q : Langlands.Global.FinitePlace F, Subgroup (PlaceGroupPoints F D (.inr q)))
    (f : AdelicGroupPoints F D → ℂ)
    (hf : IsAdelicInfiniteFactorization F D S fInf φ U f)
    (fₚ : Δˣ → ℂ) (hφ : ∀ x, φ p x = fₚ (chart x))
    (hreg : IsDivisionRegularSupported K Δ fₚ)
    (r : RationalGroupPoints F D) (hr : ¬ (reducedCharpoly F A (finiteAlgebraRationalUnit r : A)).Separable)
    (x : normOneSubgroup F D) :
    canonicalNormOneAverage F D hD f (x⁻¹ * rationalNormOne F D r * x) = 0 := by
  let c := chart
  let localR := c (atPlace F D (.inr p) (rational F D r))
  have hchar :
      reducedCharpoly K Δ (localR : Δ) =
        (reducedCharpoly F A (finiteAlgebraRationalUnit r : A)).map (algebraMap F K) := by
    change reducedCharpoly K Δ (t (finiteAlgebraPlaceUnitEquiv F A p
      (atPlace F D (.inr p) (rational F D r)) : K ⊗[F] A)) = _
    rw [finiteAlgebraPlaceUnitEquiv_rational, reducedCharpoly_in_completion_chart]
  have hnon : ¬ IsRegular K Δ localR := by
    intro h
    change (reducedCharpoly K Δ (localR : Δ)).Separable at h
    rw [hchar] at h
    exact hr ((Polynomial.separable_map (algebraMap F K)).mp h)
  refine canonicalNormOneAverage_eq_zero_of_finiteCoordinate F D hD p f
    (fun y => ¬ IsRegular K Δ (c y)) ?_ _ ?_
  · intro y hy
    have hzero : φ p (atPlace F D (.inr p) y) = 0 := by
      rw [hφ]
      by_contra h
      exact hy (hreg _ h)
    rw [hf y]
    let good := {y : AdelicGroupPoints F D | ∀ q ∉ S, atPlace F D (.inr q) y ∈ U q}
    change good.indicator _ y = 0
    by_cases h : y ∈ good
    · rw [Set.indicator_of_mem h, Finset.prod_eq_zero hp hzero, mul_zero]
    · exact Set.indicator_of_notMem h _
  · let u := c (atPlace F D (.inr p) x.val)
    have hc : c (atPlace F D (.inr p) (x⁻¹ * rationalNormOne F D r * x).val) =
        u⁻¹ * localR * u := by
      change c (atPlace F D (.inr p) (x.val⁻¹ * rational F D r * x.val)) = _
      simp only [map_mul, map_inv, u, localR]
    rw [hc]
    intro h
    apply hnon
    change (reducedCharpoly K Δ (u⁻¹ * localR * u : Δˣ).val).Separable at h
    rwa [reducedCharpoly_unit_conj] at h

end Division

end Langlands.TraceFormula
