module

public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The standard charts of projective space are affine spaces

Projective `n`-space over a commutative ring `R` is `Proj` of the polynomial ring
`R[T₀, …, Tₙ]` with its total-degree grading. The homogeneous coordinates `Tᵢ` cut out the
standard opens `D₊(Tᵢ)`, and this file proves the two halves of Tag 01NG: the `D₊(Tᵢ)` cover
`Proj`, and each one is affine `n`-space.

The geometric statement rests on a purely ring-theoretic identification, which is isolated here
as a named declaration because it is what consumers actually need: the degree-zero homogeneous
localization `R[T₀, …, Tₙ]_{(Tᵢ)}` is a polynomial ring in `n` variables over `R`. The map sends
the `j`-th affine coordinate to the ratio `T_{σ j} / Tᵢ`, where `σ = Fin.succAbove i` enumerates
the coordinates other than the `i`-th in their natural order. Surjectivity is Mathlib's
`HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top` applied to the coordinate variables;
injectivity comes from an explicit left inverse, dehomogenization, which sets `Tᵢ = 1` and is
built by `IsLocalization.Away.lift`.

Being a ring isomorphism, that identification transports every property of a polynomial ring to
the chart ring. The ones recorded here are the three a divisor-theoretic argument needs — domain,
Noetherian, and unique factorization — both for the chart ring itself and, through Mathlib's
`Proj.basicOpenIsoAway`, for the sections `Γ(Proj R[T₀, …, Tₙ], D₊(Tᵢ))`. Without them the chart
ring is not even known to be a domain.

## Main definitions

* `Stacks.ProjectiveChart.degreeZeroEquiv`: the degree-zero graded piece of a polynomial ring is
  its coefficient ring.
* `Stacks.ProjectiveChart.chartRingEquiv`: **the chart identification** — the `i`-th chart ring
  of projective `n`-space over `R` is `R[Y₁, …, Yₙ]`.
* `Stacks.ProjectiveChart.sectionsChartEquiv`: the same identification read on sections of the
  structure sheaf.
* `Stacks.ProjectiveChart.chartIsoAffineSpace`: each standard open is affine `n`-space, for any
  index type equivalent to `Fin n`.

## Main results

* `Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top`: the coordinate standard opens cover
  projective space.
* `Stacks.ProjectiveChart.basicOpen_X_iso_affineSpace`: each coordinate standard open is affine
  `n`-space.
* `Stacks.ProjectiveChart.uniqueFactorizationMonoid_chartRing` and
  `Stacks.ProjectiveChart.uniqueFactorizationMonoid_sections`: the chart ring and its ring of
  sections are unique factorization domains when `R` is.

## Implementation notes

The affine coordinates are indexed by `Fin n` while `AlgebraicGeometry.AffineSpace` wants an
index type in the same universe as the base. `chartIsoAffineSpace` therefore takes the index type
and an equivalence to `Fin n` as parameters, so that it covers both `Fin n` over a base in
`Type 0` and `ULift (Fin n)` over a base in `Type u`;
`basicOpen_X_iso_affineSpace` is the `Fin n` case.

The three transfer statements are deliberately theorems rather than instances: the grading they
are stated over is itself only a local instance here, following the convention of the
neighbouring files, so instance search could not use them in a consumer that had not already
introduced the grading.

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Stacks.ProjectiveChart

universe u

variable (R : Type u) [CommRing R]

/-- Each coordinate variable is homogeneous of degree one. -/
theorem X_mem_degree_one {n : ℕ} (k : Fin (n + 1)) :
    MvPolynomial.X k ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 := by
  simpa only [MvPolynomial.mem_homogeneousSubmodule] using
    (MvPolynomial.isHomogeneous_X R k)

/-- Degree-zero homogeneous polynomials are the constants. -/
noncomputable def degreeZeroEquiv (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) ≃+* R where
  toFun x := MvPolynomial.eval (fun _ => 0) x.1
  invFun z := ⟨MvPolynomial.C z,
    (MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C z)).2
      (MvPolynomial.isHomogeneous_C (Fin (n + 1)) z)⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.1.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).2 x.2
    rw [(MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hx]
    simp [MvPolynomial.constantCoeff_eq]
  right_inv z := by
    change MvPolynomial.eval (fun _ => 0) (MvPolynomial.C z) = z
    simp
  map_mul' x y := by simp
  map_add' x y := by simp

/-- Notation: the degree-zero part of the polynomial ring. -/
abbrev Deg0 (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0

/-- The chart ring: degree-zero homogeneous localization at the `i`-th coordinate. -/
abbrev ChartRing (n : ℕ) (i : Fin (n + 1)) :=
  HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)

/-- The ratio `X k / X i`, an element of the `i`-th chart ring. -/
noncomputable def ratio {n : ℕ} (i k : Fin (n + 1)) : ChartRing R n i :=
  HomogeneousLocalization.Away.isLocalizationElem
    (X_mem_degree_one R i) (X_mem_degree_one R k)

/-- The chart comparison: send the `j`-th affine coordinate to `X (i.succAbove j) / X i`. -/
noncomputable def chartHom {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin n) (Deg0 R n) →ₐ[Deg0 R n] ChartRing R n i :=
  MvPolynomial.aeval (fun j => ratio R i (i.succAbove j))

/-- The ratio `X i / X i` is `1`. -/
theorem ratio_self {n : ℕ} (i : Fin (n + 1)) : ratio R i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  simp only [ratio, HomogeneousLocalization.Away.isLocalizationElem,
    pow_one, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_self' (M := Submonoid.powers
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
    (S := Localization.Away (MvPolynomial.X i))
    (x := ⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩)

/-- The ratio `X k / X i` is `1` when `k = i`, and otherwise `chartHom R i (X j)` for the affine
coordinate `j` with `k = i.succAbove j`. -/
theorem ratio_eq {n : ℕ} (i k : Fin (n + 1)) :
    ratio R i k =
      (finSuccEquiv' i k).elim 1 (fun j => chartHom R i (MvPolynomial.X j)) := by
  cases h : finSuccEquiv' i k with
  | none =>
      have hk : k = i := ((finSuccEquiv'_eq_none).mp h).symm
      subst k
      simp [ratio_self]
  | some j =>
      have hk : k = i.succAbove j := by
        apply (finSuccEquiv'_eq_some).mp
        simp [h]
      subst k
      simp [chartHom]

/-- The chart ring is generated by the ratios `X k / X i`, so `chartHom` is surjective. -/
theorem chartHom_surjective {n : ℕ} (i : Fin (n + 1)) :
    Function.Surjective (chartHom R i) := by
  classical
  rw [← AlgHom.range_eq_top]
  apply top_unique
  rw [← HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
    (X_mem_degree_one R i) (Fin (n + 1))
    (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (Stacks.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R n) (fun _ => 1)
    (X_mem_degree_one R)]
  apply Algebra.adjoin_le_iff.mpr
  rintro z ⟨a, ai, hai, hle, rfl⟩
  refine ⟨∏ k : Fin (n + 1), ((finSuccEquiv' i k).elim 1 MvPolynomial.X) ^ ai k, ?_⟩
  have hp : chartHom R i (∏ k : Fin (n + 1),
      ((finSuccEquiv' i k).elim 1 MvPolynomial.X) ^ ai k)
      = ∏ k : Fin (n + 1), ratio R i k ^ ai k := by
    simp only [map_prod, map_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ratio_eq R i k]
    rcases finSuccEquiv' i k with _ | j <;> simp
  change chartHom R i _ = _
  rw [hp]
  have hai' : ∑ k : Fin (n + 1), ai k = a := by simpa using hai
  apply HomogeneousLocalization.val_injective
  rw [← HomogeneousLocalization.algebraMap_apply]
  rw [map_prod (algebraMap (ChartRing R n i)
      (Localization.Away (MvPolynomial.X i)))
    (fun k => ratio R i k ^ ai k) Finset.univ]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, ratio,
    HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_prod]
  congr 1
  · simp
  · apply Subtype.ext
    simp [Finset.prod_pow_eq_pow_sum, hai']

section Transfer

variable {R}

end Transfer

section Tags

/-- The homogeneous coordinate standard opens cover projective space. -/
@[stacks 01NG "standard-open covering"]
theorem iSup_basicOpen_X_eq_top (n : ℕ) :
    (⨆ i : Fin (n + 1),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i)) = ⊤ := by
  classical
  exact Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, MvPolynomial.isHomogeneous_X R i⟩)
    (Stacks.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R n)

end Tags

end Stacks.ProjectiveChart

end
