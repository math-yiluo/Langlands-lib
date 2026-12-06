# Nonvanishing matched tests at a nonsplit place

`CyclicInductionNonsplitPlaceTestsStatement` concerns a Galois extension of
number fields `E/F` and a finite place `v` of `F` with a unique place `w` of `E`
above it. It also fixes a cuspidal operator realization `T` of `GL(m + 1)` over
`E` and a cuspidal spectral presentation `P` of `T`. Write `K` and `L` for the
completions at `v` and `w`. The statement assumes
`CyclicInductionGenericUnitaryNonvanishingLiftStatement`, the nonvanishing of
twisted traces of κ-lifts of generic unitary representations, as a premise. It
further assumes the following:

- `E/F` is cyclic of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`), and
  `θ` is the automorphism of `L` that `σ` induces at the unique place
  (`uniquePlaceCompletionAutEquiv`);
- `T` has a unitary central character;
- the local component of `P` at `w` is irreducible and admissible.

The caller supplies a continuous character `κ : Kˣ → Circle` whose kernel is the
norm group `N_{L/K}(Lˣ)` and a `K`-basis `b` of `L`. The caller also supplies a
nonzero `e₀ ∈ L` with `θ e₀ = (-1)^((m + 1)(l - 1)) e₀`. Then for every pair of
Haar measures on `GL((m + 1) l, K)` and `GL(m + 1, L)`, the statement gives
Schwartz–Bruhat tests `φ` on the lower group and `f` on the upper group, and a
complex number `a`, such that:

- `φ` is supported on regular semisimple elements, and on the support of `f`
  the restriction of scalars along `b` (`restrictionEmbedding b (m + 1)`) is
  regular semisimple in the lower group;
- `φ` and `f` are κ-matching for `b`, `κ`, `θ`, `e₀` and the two Haar measures
  (`AreKappaMatching`);
- `a ≠ 0`, and `a` is the trace of `f` on the local component of `P` at `w`;
- the same test `f` has the same trace `a` on the local component at `w` of
  every presentation `Q` of a realization `R` whose class is the arithmetic
  conjugate of the class of `T` by `(σ^j)⁻¹` for some `j < l`, provided that
  component is irreducible and admissible.

`cyclicInductionNonsplitPlaceTests` proves the statement. The unitary central
character gives a global unitary form (`isUnitarizable_of_hasUnitaryCentralCharacter`),
and its restriction to the embedded local component makes the local
representation unitarizable. The local Whittaker functional for the standard
additive character gives genericity. The nonvanishing lift premise then gives a
lower test `φ` of nonzero twisted trace for the supplied lower Haar measure.
Regular transfer supplies a matching upper test `f`, and the lift identity
writes the nonzero twisted trace as a constant multiple of the ordinary trace of
`f`, so that trace is nonzero.

For the conjugates, completion commutes with inverses and powers. Hence the
global conjugation parameter `(σ^j)⁻¹`, through its inverse pullback, becomes
the entrywise action of `θ^j` on the local group. Arithmetic transport gives an
equivalence of the local components under this action, and
`cyclicInductionGaloisTraceInvariance` gives the equality of traces. This is the
choice of tests at an auxiliary nonsplit place in the trace comparison of
Henniart–Herb (§3.8(i), §4.4 Remark 2, and §8.11).
