# Separation by Hecke eigenvalues and archimedean characters together

The module `Langlands.TraceFormula.HeckeArchimedeanFibreSeparation` proves the theorem
`Langlands.TraceFormula.heckeArchimedeanFibreSeparation`. It combines the two separation
principles used to isolate one automorphic representation in a trace identity: separation by
the Hecke eigenvalues at almost all places, and separation by the archimedean character.

## Statement proved

Let `F` be a number field, `n : ℕ`, and `μ` a Haar measure on `GL_n(F ⊗ ℝ)`
(`InfiniteAdelicGL F n`). Let `ι` be an index type and, for each `i : ι`:

* `χ i x : R x →ₐ[ℂ] ℂ` algebra characters of complex algebras `R x`, one for each `x` in a
  type `W` (in the application, `R x` is a spherical Hecke algebra at the finite place `x`
  and `χ i x` is the Hecke eigencharacter of the `i`-th automorphic summand);
* `σ i` an irreducible unitary representation of `GL_n(F ⊗ ℝ)` on a complex Hilbert space
  `H i` (`ArchimedeanUnitary.IsIrreducibleUnitaryRepresentation`), with integrated operators
  `A i f` for the smooth compactly supported test functions `f`
  (`ArchimedeanUnitary.IsIntegratedOperator`);
* a coefficient `c i : ℂ`.

Assume:

1. (uniform bound) for each `x` and `h : R x` the values `χ i x h` are bounded uniformly
   in `i`;
2. (conjugation) for each `x` and `h : R x` some `h' : R x` has `χ i x h' = conj (χ i x h)`
   for every `i`;
3. (vanishing) for every archimedean test function `f`, every finite set `T ⊆ W` and every
   family `h x : R x`, the family `c i · tr (A i f) · ∏_{x ∈ T} χ i x (h x)` has sum `0`
   (`HasSum`, unconditional summation).

Then for every `i₀ : ι`, the coefficients `c i` over the indices `i` with `χ i x = χ i₀ x` for
every `x` and `σ i` unitarily equivalent to `σ i₀` (`ArchimedeanUnitary.UnitarilyEquivalent`)
have sum `0`.

The theorem takes `ArchimedeanUnitaryCharacterSeparationStatement` (universe parameters
`uF, uι, uH, uH`) as a hypothesis `harch`. That statement, in the module
`Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationStatement`, is not proved in this
module. No other hypothesis beyond the listed data is used.

## Implemented proof

1. Fix an archimedean test function `f` and put `c_f i = c i · tr (A i f)`. Hypothesis 3 with
   `T = ∅` says that `c_f` has sum `0`; in particular `c_f` is summable.
2. Hypothesis 3 for arbitrary `T` and `h`, rewritten by associativity of multiplication, is the
   vanishing hypothesis of `BoundedCharacterSeparationStatement` for `c_f`. The proved theorem
   `boundedCharacterSeparation` (module `Langlands.TraceFormula.BoundedCharacterSeparationProof`)
   gives that `c_f` has sum `0` on the Hecke fibre `ιχ = {i // ∀ x, χ i x = χ i₀ x}`.
3. On `ιχ`, the family `c i · tr (A i f)` therefore has sum `0 · tr (A i₀ f)` for every `f`.
   Apply `harch` to the family `σ i`, `i ∈ ιχ`, with `π = σ i₀`, `B = A i₀` and `c₀ = 0`. Its
   first conclusion is that `c i` has sum `0` over `{i : ιχ // UnitarilyEquivalent (σ i) (σ i₀)}`.
4. The double subtype is equivalent to the subtype of `ι` in the conclusion, by an explicit
   `Equiv` that keeps the underlying index, and `Equiv.hasSum_iff` transports the sum.

## Use

In the comparison of the trace formulas of `GL_n` and of the unit group of a division algebra,
`ι` indexes the irreducible summands of both spectral decompositions together, and `c i` is the
signed product of the global constant and the local traces at a fixed finite set of places. The
vanishing hypothesis comes from the trace identity applied to test functions that are spherical
Hecke elements at the places of `W`. The conclusion leaves a sum over the summands with the
prescribed Hecke eigenvalues and archimedean component.

## `heckeArchimedeanFibreSeparation_two`

The form for two families. Let two families of data as above be given over the same Hecke
algebras `R x` and the same Haar measure, indexed by `I` and by `J` in the same universe:
characters `χ₁ i x`, `χ₂ j x`, irreducible unitary representations `σ₁ i`, `σ₂ j` with
integrated operators `A₁ i f`, `A₂ j f`, and coefficients `c₁ i`, `c₂ j`. Suppose that

* each family of Hecke characters is uniformly bounded at every Hecke element;
* for every `x` and `h ∈ R x` there is one `h' ∈ R x` with `χ(h') = conj χ(h)` for all
  characters of both families;
* for every archimedean test `f`, finite `T ⊆ W` and Hecke elements `h x`, the two families
  `c₁ i · tr (A₁ i f) · ∏_{x ∈ T} χ₁ i x (h x)` and
  `c₂ j · tr (A₂ j f) · ∏_{x ∈ T} χ₂ j x (h x)` have the same sum.

Then for every `i₀ : I` there is a complex number `s` which is the sum of `c₁ i` over the
`i : I` with `χ₁ i = χ₁ i₀` and `σ₁ i` unitarily equivalent to `σ₁ i₀`, and also the sum of
`c₂ j` over the `j : J` with `χ₂ j = χ₁ i₀` and `σ₂ j` unitarily equivalent to `σ₁ i₀`.

Proof. Apply `heckeArchimedeanFibreSeparation` to the family indexed by the disjoint union
`I ⊕ J`, with the Hilbert spaces, representations, operators and characters of the two
families and with the coefficients `c₁ i` on `I` and `−c₂ j` on `J`. The hypothesis on sums
holds because a family on a disjoint union whose two restrictions have sums `t` and `−t` has
sum `0`. The fibre of `i₀` in `I ⊕ J` is the disjoint union of the two fibres in the
statement. The coefficient family on it has sum `0`; a summable family of complex numbers
restricts to summable families on the two parts, with sums `s₁` and `s₂`, and
`s₁ + s₂ = 0`. Hence `s = s₁` is the sum of the `c₁ i` over the first fibre, and `−s₂ = s₁`
is the sum of the `c₂ j` over the second.
