import Langlands.BaseChange.UnramifiedBaseChangeAdjoint
import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Langlands.TraceFormula.PureHeckeTraceWeights
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Comparing two trace sums on the character fibre of a lower index

`boundedCharacterTraceComparison` (module `Langlands.TraceFormula.BoundedCharacterTraceComparison`)
compares the sums of two character expansions on the fibre of an index of the first family.
This module proves the same comparison on the fibre of an index `j₀` of the second family, and
its form for products of characters of pure spherical arrays, as they occur in the spherical
trace expansions of `Langlands.TraceFormula.CyclicScalarSphericalInsertion`.

## Main declarations

* `BoundedCharacterLowerFibreComparisonStatement` and its proof
  `boundedCharacterLowerFibreComparison`: if two sums of products of bounded characters agree up
  to a fixed scalar `c` for all finite-place tests, then for every index `j₀` of the second
  family the sum of the first coefficients over the indices whose characters are those of `j₀`
  is `c` times the sum of the second coefficients over the same fibre.
* `ProductCharacterLowerFibreComparisonStatement` and its proof
  `productCharacterLowerFibreComparison`: the same comparison when each place carries a finite
  family of Hecke algebras and the characters are products over this family, compared on pure
  arrays of tests.
* `SphericalLowerFibreComparisonStatement` and its proof `sphericalLowerFibreComparison`: the
  comparison for the spherical trace expansions of cyclic base change, where the fibre of a
  lower index consists of the upper indices whose characters are the base changes of its
  characters and of the lower indices with the same base-changed characters.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.TraceFormula

universe uLeft uRight uPlace uHecke uX uQ uField

/-- If two sums of products of bounded characters agree up to a fixed scalar for all
finite-place tests, then on the character fibre of an index `j₀` of the second family the
coefficient sums of the two families agree up to the same scalar. The characters in both
families must admit simultaneous complex conjugation by a single test at each place. -/
def BoundedCharacterLowerFibreComparisonStatement : Prop :=
  ∀ (I : Type uLeft) (J : Type uRight) (W : Type uPlace) (H : W → Type uHecke)
    [∀ x, Semiring (H x)] [∀ x, Algebra ℂ (H x)]
    (χ : I ⊕ J → (x : W) → H x →ₐ[ℂ] ℂ)
    (a : I → ℂ) (b : J → ℂ) (c : ℂ),
    (∀ (x : W) (h : H x), ∃ C : ℝ, ∀ i, ‖χ i x h‖ ≤ C) →
    (∀ (x : W) (h : H x), ∃ h' : H x, ∀ i, χ i x h' = starRingEnd ℂ (χ i x h)) →
    (∀ (T : Finset W) (h : (x : W) → H x), ∃ A B : ℂ,
      HasSum (fun i => a i * ∏ x ∈ T, χ (.inl i) x (h x)) A ∧
      HasSum (fun j => b j * ∏ x ∈ T, χ (.inr j) x (h x)) B ∧ A = c * B) →
    ∀ j₀ : J,
      (∑' i : {i : I // ∀ x, χ (.inl i) x = χ (.inr j₀) x}, a i) =
        c * ∑' j : {j : J // ∀ x, χ (.inr j) x = χ (.inr j₀) x}, b j

/-- Bounded character separation on the disjoint union, applied at the index `.inr j₀`,
compares the sums on the two fibres. -/
theorem boundedCharacterLowerFibreComparison :
    BoundedCharacterLowerFibreComparisonStatement.{uLeft, uRight, uPlace, uHecke} := by
  classical
  intro I J W H _ _ χ a b c hbound hconj hcompare j₀
  let coeff : I ⊕ J → ℂ := Sum.elim a (fun j => -(c * b j))
  obtain ⟨A₀, B₀, ha, hb, _⟩ := hcompare ∅ fun _ => 1
  simp only [Finset.prod_empty, mul_one] at ha hb
  have hcoeff : Summable coeff :=
    .sum coeff ha.summable (hb.mul_left c).neg.summable
  have htest (T : Finset W) (h : (x : W) → H x) :
      HasSum (fun i => coeff i * ∏ x ∈ T, χ i x (h x)) 0 := by
    obtain ⟨A, B, hA, hB, hAB⟩ := hcompare T h
    let term (i : I ⊕ J) := coeff i * ∏ x ∈ T, χ i x (h x)
    have hB' : HasSum (term ∘ Sum.inr) (-(c * B)) := by
      change HasSum (fun j => coeff (.inr j) * ∏ x ∈ T, χ (.inr j) x (h x)) (-(c * B))
      simpa only [coeff, Sum.elim_inr, neg_mul, mul_assoc] using (hB.mul_left c).neg
    have hsum := HasSum.sum (f := term) hA hB'
    rwa [hAB, add_neg_cancel] at hsum
  let fibre : Set (I ⊕ J) := {i | ∀ x, χ i x = χ (.inr j₀) x}
  have hzero : (∑' i, fibre.indicator coeff i) = 0 := by
    rw [← tsum_subtype]
    have hsep := boundedCharacterSeparation (I ⊕ J) W H χ coeff hcoeff hbound hconj htest
      (.inr j₀)
    exact hsep.tsum_eq
  let left : Set I := {i | ∀ x, χ (.inl i) x = χ (.inr j₀) x}
  let right : Set J := {j | ∀ x, χ (.inr j) x = χ (.inr j₀) x}
  have hleft : fibre.indicator coeff ∘ Sum.inl = left.indicator a := by
    funext i
    rfl
  have hright : fibre.indicator coeff ∘ Sum.inr = right.indicator (fun j => -(c * b j)) := by
    funext j
    rfl
  have hsL : Summable (fibre.indicator coeff ∘ Sum.inl) := by
    rw [hleft]
    exact ha.summable.indicator left
  have hsR : Summable (fibre.indicator coeff ∘ Sum.inr) := by
    rw [hright]
    exact (hb.mul_left c).neg.summable.indicator right
  rw [Summable.tsum_sum (f := fibre.indicator coeff) hsL hsR] at hzero
  change (∑' i, (fibre.indicator coeff ∘ Sum.inl) i) +
    (∑' j, (fibre.indicator coeff ∘ Sum.inr) j) = 0 at hzero
  rw [hleft, hright, ← tsum_subtype, ← tsum_subtype, tsum_neg, tsum_mul_left] at hzero
  change (∑' i : left, a i) = c * ∑' j : right, b j
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hzero)

/-- Fibre comparison for products of characters on pure spherical arrays. At each place `p`
of `V` there is a finite family `Q p` of `ℂ`-algebras `U p q`, and each index `z` of `I ⊕ J`
carries characters `ν z p q` of them. Assume:

* the characters are bounded uniformly in `z` at every test;
* at every place and every test `h` there is a test `h'` at which all characters take the
  complex conjugate values;
* for every test parameter `x`, every finite set `S` of places and every array `h` of tests,
  the sums over `I` and over `J` of the coefficients `upper i x` and `lower j x` weighted by the
  products `∏ p ∈ S, ∏ q, ν z p q (h p q)` converge to values `A` and `B` with `A = c * B`.

Then for every `x` and every `j₀ : J`, the sum of `upper i x` over the indices `i` whose
characters are those of `j₀` is `c` times the sum of `lower j x` over the indices `j` whose
characters are those of `j₀`. -/
def ProductCharacterLowerFibreComparisonStatement : Prop :=
  ∀ (X : Type uX) (I : Type uLeft) (J : Type uRight) (V : Type uPlace) (Q : V → Type uQ)
    [∀ p, Fintype (Q p)] (U : (p : V) → Q p → Type uHecke)
    [∀ p q, Semiring (U p q)] [∀ p q, Algebra ℂ (U p q)]
    (ν : I ⊕ J → (p : V) → (q : Q p) → U p q →ₐ[ℂ] ℂ)
    (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
    (∀ (p : V) (q : Q p) (h : U p q), ∃ C : ℝ, ∀ z, ‖ν z p q h‖ ≤ C) →
    (∀ (p : V) (q : Q p) (h : U p q), ∃ h' : U p q,
      ∀ z, ν z p q h' = starRingEnd ℂ (ν z p q h)) →
    (∀ (x : X) (S : Finset V) (h : (p : V) → (q : Q p) → U p q), ∃ A B : ℂ,
      HasSum (fun i => upper i x * ∏ p ∈ S, ∏ q, ν (.inl i) p q (h p q)) A ∧
      HasSum (fun j => lower j x * ∏ p ∈ S, ∏ q, ν (.inr j) p q (h p q)) B ∧ A = c * B) →
    ∀ (x : X) (j₀ : J),
      (∑' i : {i : I // ∀ p q, ν (.inl i) p q = ν (.inr j₀) p q}, upper i x) =
        c * ∑' j : {j : J // ∀ p q, ν (.inr j) p q = ν (.inr j₀) p q}, lower j x

/-- The products of the characters are characters of the product monoid of pure arrays, and
their extensions to its monoid algebra (`pureHeckeCharacter`) are bounded and admit
simultaneous conjugation by `pureHeckeCharacterExtension`. The expansions extend to the
monoid algebras by `pureHeckeTraceWeights`. `boundedCharacterLowerFibreComparison` compares
the fibre sums, and two extended characters agree exactly when all their coordinate
characters agree, by `pureHeckeCharacterExtension` and `productSphericalCharacter_injective`. -/
theorem productCharacterLowerFibreComparison :
    ProductCharacterLowerFibreComparisonStatement.{uLeft, uRight, uPlace, uHecke, uX, uQ} := by
  classical
  intro X I J V Q _ U _ _ ν upper lower c hUBound hAdj hPure x j₀
  let M (p : V) := (q : Q p) → U p q
  let : ∀ p : V, Monoid (M p) := fun p => inferInstanceAs (Monoid ((q : Q p) → U p q))
  let χ (z : I ⊕ J) (p : V) : M p →* ℂ := productSphericalCharacter (ν z p)
  let ω (z : I ⊕ J) (p : V) : MonoidAlgebra ℂ (M p) →ₐ[ℂ] ℂ := pureHeckeCharacter (χ z p)
  have hBound (p : V) (h : M p) : ∃ C : ℝ, ∀ z, ‖χ z p h‖ ≤ C := by
    choose C hC using fun q => hUBound p q (h q)
    refine ⟨∏ q, max (C q) 0, fun z => ?_⟩
    change ‖∏ q, ν z p q (h q)‖ ≤ _
    rw [_root_.norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun q _ => (hC q z).trans (le_max_left _ _)
  have hAdjoint (p : V) (h : M p) : ∃ k : M p, ∀ z, χ z p k = starRingEnd ℂ (χ z p h) := by
    choose k hk using fun q => hAdj p q (h q)
    refine ⟨k, fun z => ?_⟩
    change (∏ q, ν z p q (k q)) = starRingEnd ℂ (∏ q, ν z p q (h q))
    rw [map_prod]
    exact Finset.prod_congr rfl fun q _ => hk q z
  have hExtension (p : V) := pureHeckeCharacterExtension (I ⊕ J) (M p) (fun z => χ z p)
    (hBound p) (hAdjoint p)
  have hSame (z z' : I ⊕ J) :
      (∀ p, ω z p = ω z' p) ↔ ∀ p q, ν z p q = ν z' p q := by
    constructor
    · intro hEq p q
      have hm := ((hExtension p).2.2 z z').mp (hEq p)
      exact congrFun (productSphericalCharacter_injective hm) q
    · intro hEq p
      have hν : ν z p = ν z' p := funext (hEq p)
      change pureHeckeCharacter (productSphericalCharacter (ν z p)) =
        pureHeckeCharacter (productSphericalCharacter (ν z' p))
      rw [hν]
  have hExpansion := pureHeckeTraceWeights X I J V M χ upper lower c hPure
  have hComp := boundedCharacterLowerFibreComparison I J V (fun p => MonoidAlgebra ℂ (M p)) ω
    (fun i => upper i x) (fun j => lower j x) c (fun p => (hExtension p).1)
    (fun p => (hExtension p).2.1) (hExpansion x) j₀
  have hI : (fun i : I => ∀ p, ω (.inl i) p = ω (.inr j₀) p) =
      fun i => ∀ p q, ν (.inl i) p q = ν (.inr j₀) p q :=
    funext fun i => propext (hSame (.inl i) (.inr j₀))
  have hJ : (fun j : J => ∀ p, ω (.inr j) p = ω (.inr j₀) p) =
      fun j => ∀ p q, ν (.inr j) p q = ν (.inr j₀) p q :=
    funext fun j => propext (hSame (.inr j) (.inr j₀))
  rw [hI, hJ] at hComp
  exact hComp

section Spherical

open MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension Langlands.HarmonicAnalysis
open Langlands.Unramified
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- Fibre comparison for the spherical trace expansions of cyclic base change. Away from a
finite set `B` of finite places of `F`, each upper index `i : I` carries characters `χU i p q`
of the spherical Hecke algebras at the places `q` of `E` above `p`, each lower index `j : J`
carries characters `χF j p` of the spherical Hecke algebra at `p`, and `b p q` are unramified
base change homomorphisms. Assume the characters are bounded by the `L¹` norms of the tests and
commute with the adjoint, and that for every `x`, every finite set `S` of places and every
array `h` of upper spherical tests the expansions
`∑ i, upper i x * ∏ p ∈ S, ∏ q, χU i p q (h p q)` and
`∑ j, lower j x * ∏ p ∈ S, ∏ q, χF j p (b p q (h p q))` converge to `A` and `B'` with
`A = c * B'`. Then for every `x` and every lower index `j₀`, the sum of `upper i x` over the
upper indices whose characters are the base changes `χF j₀ p ∘ b p q` of those of `j₀` is
`c` times the sum of `lower j x` over the lower indices whose base-changed characters are those
of `j₀`. -/
def SphericalLowerFibreComparisonStatement : Prop :=
  ∀ (F E : Type uField) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (r : ℕ) (B : Finset (FinitePlace F)) (X : Type uX) (I : Type uLeft) (J : Type uRight)
    (b : (p : {p : FinitePlace F // p ∉ B}) → (q : FinitePlacesAbove E p.1) →
      SphericalHeckeAlgebra (towerPadicField p.1 q.1) r →ₐ[ℂ]
        SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r)
    (χU : I → (p : {p : FinitePlace F // p ∉ B}) → (q : FinitePlacesAbove E p.1) →
      SphericalHeckeAlgebra (towerPadicField p.1 q.1) r →ₐ[ℂ] ℂ)
    (χF : J → (p : {p : FinitePlace F // p ∉ B}) →
      SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ)
    (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
    (∀ (p : {p : FinitePlace F // p ∉ B}) (q : FinitePlacesAbove E p.1),
      IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
        (q.1.asIdeal.inertiaDeg (𝓞 F)) r (b p q)) →
    (∀ (p : {p : FinitePlace F // p ∉ B}) (q : FinitePlacesAbove E p.1)
      (h : SphericalHeckeAlgebra (towerPadicField p.1 q.1) r) (i : I),
      ‖χU i p q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) →
    (∀ (p : {p : FinitePlace F // p ∉ B})
      (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) (j : J),
      ‖χF j p h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) →
    (∀ (i : I) (p : {p : FinitePlace F // p ∉ B}) (q : FinitePlacesAbove E p.1)
      (h : SphericalHeckeAlgebra (towerPadicField p.1 q.1) r),
      χU i p q (star h) = starRingEnd ℂ (χU i p q h)) →
    (∀ (j : J) (p : {p : FinitePlace F // p ∉ B})
      (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      χF j p (star h) = starRingEnd ℂ (χF j p h)) →
    (∀ (x : X) (S : Finset {p : FinitePlace F // p ∉ B})
      (h : (p : {p : FinitePlace F // p ∉ B}) → (q : FinitePlacesAbove E p.1) →
        SphericalHeckeAlgebra (towerPadicField p.1 q.1) r),
      ∃ A B' : ℂ,
        HasSum (fun i => upper i x * ∏ p ∈ S, ∏ q, χU i p q (h p q)) A ∧
        HasSum (fun j => lower j x * ∏ p ∈ S, ∏ q, χF j p (b p q (h p q))) B' ∧
        A = c * B') →
    ∀ (x : X) (j₀ : J),
      (∑' i : {i : I // ∀ p q, χU i p q = (χF j₀ p).comp (b p q)}, upper i x) =
        c * ∑' j : {j : J // ∀ p q, (χF j p).comp (b p q) = (χF j₀ p).comp (b p q)},
          lower j x

/-- The upper characters and the base changes of the lower characters form one family of
characters of the upper spherical Hecke algebras. The `L¹` norms of `h` and of `b p q h` bound
them, the adjoint `star h` conjugates them (for the lower characters by
`unramifiedBaseChangeAdjoint`), and `productCharacterLowerFibreComparison` compares the fibre
sums. -/
theorem sphericalLowerFibreComparison :
    SphericalLowerFibreComparisonStatement.{uLeft, uRight, uX, uField} := by
  classical
  intro F E _ _ _ _ _ r B X I J b χU χF upper lower c hBC hUBound hFBound hUAdjoint hFAdjoint
    hPure x j₀
  let V := {p : FinitePlace F // p ∉ B}
  let U (p : V) (q : FinitePlacesAbove E p.1) := SphericalHeckeAlgebra (towerPadicField p.1 q.1) r
  let : ∀ (p : V) (q : FinitePlacesAbove E p.1), Semiring (U p q) := fun p q =>
    inferInstanceAs (Semiring (SphericalHeckeAlgebra (towerPadicField p.1 q.1) r))
  let : ∀ (p : V) (q : FinitePlacesAbove E p.1), Algebra ℂ (U p q) := fun p q =>
    inferInstanceAs (Algebra ℂ (SphericalHeckeAlgebra (towerPadicField p.1 q.1) r))
  let ν (z : I ⊕ J) (p : V) (q : FinitePlacesAbove E p.1) : U p q →ₐ[ℂ] ℂ :=
    z.elim (fun i => χU i p q) (fun j => (χF j p).comp (b p q))
  have hBound (p : V) (q : FinitePlacesAbove E p.1) (h : U p q) :
      ∃ C : ℝ, ∀ z, ‖ν z p q h‖ ≤ C := by
    refine ⟨(∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) +
      ∫ g, ‖b p q h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r), fun z => ?_⟩
    have hqU : 0 ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r) :=
      integral_nonneg fun _ => norm_nonneg _
    have hqF : 0 ≤ ∫ g, ‖b p q h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r) :=
      integral_nonneg fun _ => norm_nonneg _
    cases z with
    | inl i => exact (hUBound p q h i).trans (le_add_of_nonneg_right hqF)
    | inr j => exact (hFBound p (b p q h) j).trans (le_add_of_nonneg_left hqU)
  have hAdjoint (p : V) (q : FinitePlacesAbove E p.1) (h : U p q) :
      ∃ h' : U p q, ∀ z, ν z p q h' = starRingEnd ℂ (ν z p q h) := by
    refine ⟨star h, fun z => ?_⟩
    cases z with
    | inl i => exact hUAdjoint i p q h
    | inr j =>
      change χF j p (b p q (star h)) = starRingEnd ℂ (χF j p (b p q h))
      rw [unramifiedBaseChangeAdjoint _ _ (b p q) (hBC p q), hFAdjoint]
  exact productCharacterLowerFibreComparison X I J V (fun p => FinitePlacesAbove E p.1) U ν
    upper lower c hBound hAdjoint hPure x j₀

end Spherical

end Langlands.TraceFormula
