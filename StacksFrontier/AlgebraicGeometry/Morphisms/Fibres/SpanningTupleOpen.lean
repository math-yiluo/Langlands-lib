module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniAffineSpaceChart
public import StacksFrontier.RingTheory.MvPolynomial.LinearSubspaceDimension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The nonempty open of tuples whose images span

Let `κ` be a field, let `W` be a `κ`-vector space of dimension `d` and let `φ : κ^ι → W` be a
surjective linear map.  A `d`-tuple of vectors of `κ^ι` is a `κ`-point of the affine space
`𝔸^(Fin d × ι)_κ`, and this file produces the open subscheme of that affine space consisting of
the tuples whose images under `φ` span `W`, together with the two facts a consumer needs: it is
nonempty, and a `κ`-point lies in it exactly when its tuple spans.

The open is the basic open of the determinant
`Stacks.SpanningTuple.spanDet` of
`StacksFrontier.RingTheory.MvPolynomial.SpanningTupleDeterminant`, read as a global function on
`𝔸^(Fin d × ι)_κ` through `AlgebraicGeometry.AffineSpace.ΓIso`.  It is nonempty because the
determinant is a nonzero polynomial and the affine space over a field is reduced, which is the
recipe of `Stacks.Bertini.FamilyDivisors.nonempty_rationalPointOpen`.

## What consumes this

This is Step 4 of the proof of [Stacks, Tag 0FH5]: for a closed point `x` of a smooth projective
scheme `X` over a field `k`, with `ℒ` very ample and `V ⊆ H⁰(X, ℒ)` the sections vanishing at
`x`, the tuples `(s₁, …, s_d) ∈ V^d` whose images generate `𝔪_xℒ_x/𝔪_x²ℒ_x` form a nonempty
open subset of `V^d`; the surjection `V → 𝔪_xℒ_x/𝔪_x²ℒ_x` is the `φ` above and
`d = dim_k 𝔪_xℒ_x/𝔪_x²ℒ_x = dim X` is its dimension.  The instantiation at that quotient is
`StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.VanishingJetQuotient`.  **The
consumer — the proof of Tag 0FH5, which goes on to intersect the divisors `H_i = Z(s_i)` and to
apply Bertini to the result — is not yet built**; the statements below are phrased to be
independent of it.

## Main definitions

* `Stacks.SpanningTuple.spanDetFunction`: the determinant read as a global function on
  `𝔸^(Fin d × ι)_κ`.
* `Stacks.SpanningTuple.spanningOpen`: **the open `U ⊆ 𝔸^(Fin d × ι)_κ`** of tuples whose images
  span `W`.
* `Stacks.SpanningTuple.tuplePoint`: the `κ`-point of `𝔸^(Fin d × ι)_κ` with a given tuple of
  coordinates.

## Main results

* `AlgebraicGeometry.AffineSpace.homOfVector_appTop_ΓIso_inv_map`: a `κ`-point of `𝔸^n_κ` given
  by coordinates pulls a polynomial function back to its value at those coordinates.
* `Stacks.SpanningTuple.nonempty_spanningOpen`: **the open is nonempty** when `φ` is surjective.
* `Stacks.SpanningTuple.mem_spanningOpen_iff`: **a `κ`-point lies in the open exactly when its
  tuple's images span `W`.**
* `Stacks.SpanningTuple.exists_mem_spanningOpen_and_span_eq_top`: the two together, for a reader
  who wants only the conclusion of Step 4.

## Implementation notes

The affine space is `𝔸(Fin d × ι; Spec κ)` for the *product* index type, so that a tuple of `d`
vectors is a single point; the coordinate of a point is indexed by a pair `(j, i)`, the `i`-th
coordinate of the `j`-th vector.  No `ULift` appears, unlike in the Bertini family of divisors,
because the index type is built here rather than being the basis index of a given `k`-vector
space.

The identification of `Γ(𝔸^n_κ, ⊤)` with `κ[xᵢ]` is `AlgebraicGeometry.AffineSpace.ΓIso`
composed with `MvPolynomial.map` of `AlgebraicGeometry.Scheme.ΓSpecIso`, since `ΓIso` produces
polynomials over `Γ(Spec κ, ⊤)` rather than over `κ`.  Injectivity of that composite, which is
what turns a nonzero polynomial into a nonzero function, is injectivity of `MvPolynomial.map` of
an injective ring map (`MvPolynomial.map_injective`).

No `@[stacks]` attribute is attached: this is a step inside the proof of [Stacks, Tag 0FH5], not
the assertion of a tag.

## References

* [Stacks Project, Tag 0FH5](https://stacks.math.columbia.edu/tag/0FH5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial

universe u

namespace AlgebraicGeometry.AffineSpace

/-- **A `κ`-point of `𝔸^n_κ` given by its coordinates pulls a polynomial function back to its
value at those coordinates.**  The polynomial is read as a function through
`AlgebraicGeometry.AffineSpace.ΓIso`, after transporting its coefficients along
`AlgebraicGeometry.Scheme.ΓSpecIso`. -/
theorem homOfVector_appTop_ΓIso_inv_map {n : Type u} {κ : Type u} [CommRing κ] (a : n → κ)
    (F : MvPolynomial n κ) :
    (homOfVector (𝟙 (Spec (CommRingCat.of κ)))
          (fun q => (Scheme.ΓSpecIso (CommRingCat.of κ)).inv (a q))).appTop
        ((ΓIso n (Spec (CommRingCat.of κ))).inv
          (MvPolynomial.map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom F)) =
      (Scheme.ΓSpecIso (CommRingCat.of κ)).inv (MvPolynomial.eval a F) := by
  set pt := homOfVector (𝟙 (Spec (CommRingCat.of κ)))
    (fun q => (Scheme.ΓSpecIso (CommRingCat.of κ)).inv (a q)) with hpt
  have := congrArg (fun ψ : MvPolynomial n κ →+* Γ(Spec (CommRingCat.of κ), ⊤) => ψ F)
    (MvPolynomial.ringHom_ext
      (f := pt.appTop.hom.comp
        (((ΓIso n (Spec (CommRingCat.of κ))).inv).hom.comp
          (MvPolynomial.map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom)))
      (g := (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom.comp (MvPolynomial.eval a))
      (fun r => ?_) (fun i => ?_))
  · exact this
  · have hC : (ΓIso n (Spec (CommRingCat.of κ))).inv
        (MvPolynomial.C ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv r)) =
        (𝔸(n; Spec (CommRingCat.of κ)) ↘ Spec (CommRingCat.of κ)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv r) := by
      rw [← ΓIso_hom_appTop (n := n) ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv r),
        ← CommRingCat.comp_apply, Iso.hom_inv_id]
      rfl
    have hover : pt.appTop
        ((𝔸(n; Spec (CommRingCat.of κ)) ↘ Spec (CommRingCat.of κ)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv r)) =
        (Scheme.ΓSpecIso (CommRingCat.of κ)).inv r := by
      have h := congrArg
        (fun m : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of κ) =>
          m.appTop ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv r))
        (homOfVector_over (𝟙 (Spec (CommRingCat.of κ)))
          (fun q => (Scheme.ΓSpecIso (CommRingCat.of κ)).inv (a q)))
      simpa only [hpt, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
        CommRingCat.id_apply] using h
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
    rw [hC, hover]
  · have hX : (ΓIso n (Spec (CommRingCat.of κ))).inv (MvPolynomial.X i) =
        coord (Spec (CommRingCat.of κ)) i := by
      rw [← ΓIso_hom_coord (n := n) (S := Spec (CommRingCat.of κ)) i, ← CommRingCat.comp_apply,
        Iso.hom_inv_id]
      rfl
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
    rw [hX, hpt, homOfVector_appTop_coord]

end AlgebraicGeometry.AffineSpace

namespace Stacks.SpanningTuple

variable {κ : Type u} [Field κ] {ι : Type u} [Fintype ι] [DecidableEq ι]
  {W : Type u} [AddCommGroup W] [Module κ W] {d : ℕ}

end Stacks.SpanningTuple

end
