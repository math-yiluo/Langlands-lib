# The spectral comparison for the cuspidal cyclic lift: reduction to positive rank (statement)

Module `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReductionStatement`,
namespace `Langlands.TraceFormula`. It is a statement module and contains no proof. It defines
two propositions, each with universe parameters `u uV uW`:

- `CuspidalCyclicLiftSpectralComparisonPositiveRankStatement`;
- `CuspidalCyclicLiftSpectralComparisonRankReductionStatement`.

## The statements

`CuspidalCyclicLiftSpectralComparisonPositiveRankStatement` is the Library statement
`CuspidalCyclicLiftSpectralComparisonStatement` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`) for `GL_{r+1}` with
`r ≠ 0`. Its Lean text is that of the full statement, binder for binder and in the same order,
except that the binder `∀ (r : ℕ)` is followed by the extra hypothesis `r ≠ 0 →`. In words: let
`L/K` be a cyclic extension of number fields of degree `l` with generator `σ`, with compact
adele quotients, in which every infinite place of `K` splits with cyclic shift action. Let
`r ≠ 0`, and let `S` be a cuspidal operator realization of `GL_{r+1}` over `K` with unitary
central character. Let `D` be a spectral presentation of `S` whose finite local components
`π_v` are irreducible and admissible, and supercuspidal at two distinct finite places `v₁`,
`v₂` that split with cyclic shift action. Then the conclusion of the full statement holds:
there are `k ≤ 1`, a list `T : Fin k → CuspidalOperatorRealization L r` of cuspidal
realizations of `GL_{r+1}` over `L` and spectral presentations `P j` of the `T j` such that

1. **Global properties.** For every `j`: `T j` has unitary central character;
   `(P j).spectralSystem` is an arithmetic weak base change of `D.spectralSystem`; for every
   finite place `v` of `K` outside `D.spectralSystem.exceptional` at which every place `w` of
   `L` above `v` has ramification index one, every such `w` is outside
   `(P j).spectralSystem.exceptional` and the Satake parameters of `P j` at `w` are those of
   `D` at `v` raised to the residue degree of `w`; and every finite local component of `P j` is
   irreducible and admissible.
2. **Split places.** For every finite place `v` that splits with cyclic shift action and every
   `w` above `v`, write `Π_{j,w}` for the local component of `P j` at `w` pulled back to
   `GL_{r+1}(K_v)` along `K_v ≅ L_w`. There are admissibility proofs for `π_v` and for each
   `Π_{j,w}`, each `Π_{j,w}` is irreducible, and there are constants `b : Fin k → ℂ` and
   `a ≠ 0`, chosen for this pair `(v, w)`, such that for every Haar measure `μ` on
   `GL_{r+1}(K_v)` (with its Borel σ-algebra) and every Schwartz–Bruhat function `f` on
   `GL_{r+1}(K_v)`: `Σ_j b_j · tr Π_{j,w}(f) = a · tr π_v(f)`.
3. **Places with one place above.** For every finite place `v` with a single place `w` above
   it, write `Π_{j,w}` for the local component of `P j` at `w` transported to
   `GL_{r+1}(K_v ⊗_K L)`, and `σv` for the action of `σ` on the second factor. There are
   admissibility proofs for `π_v` and for each `Π_{j,w}`, `σv`-intertwiners `A_j` of the
   `Π_{j,w}`, and constants `b : Fin k → ℂ` and `a ≠ 0`, chosen for this pair `(v, w)`, such
   that for all Haar measures `μF` on `GL_{r+1}(K_v)` and `μE` on `GL_{r+1}(K_v ⊗_K L)` (with
   their Borel σ-algebras) and all concordant pairs `(φ, f)` of Schwartz–Bruhat functions with
   `φ` supported in the `σ`-regular set, `f` in the regular semisimple set, and `det g` a norm
   from `(K_v ⊗_K L)^×` wherever `f g ≠ 0`:
   `Σ_j b_j · tr (Π_{j,w}(φ) ∘ A_j) = a · tr π_v(f)`.

In clauses 2 and 3 the constants come after the place pair `(v, w)` and the admissibility data
and before the Haar measures and the test functions. The notation and the local objects are
those of the full statement; `CuspidalCyclicLiftSpectralComparisonStatement.md` describes each
of them and each clause.

`CuspidalCyclicLiftSpectralComparisonRankReductionStatement` is the implication

`CuspidalCyclicLiftSpectralComparisonPositiveRankStatement.{u, uV, uW} →
  CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW}`.

Assuming the positive-rank proposition, the full comparison follows once the case `r = 0`
(`GL_1`) is established under the original hypotheses. Write `A` for the positive-rank
proposition and `B` for the full statement restricted to `r = 0`. The full statement is
equivalent to `A ∧ B`, so the implication is equivalent to `A → B`. A proof of `B` alone proves
the implication; using the implication to obtain the full statement still requires `A`.

## Instances

The module declares no instances. It makes the five `AddCommGroup` instances declared in
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`
(`liftComparisonRationalAddCommGroup`, `liftComparisonContinuousAddCommGroup`,
`liftComparisonSmoothAddCommGroup`, `liftComparisonFormsAddCommGroup` and
`liftComparisonLocalSpaceAddCommGroup`, all `Submodule.addCommGroup _`) local instances with
`attribute [local instance]`, so that the positive-rank statement is elaborated with the same
instance terms as the full statement.

## Provenance

The full proposition `CuspidalCyclicLiftSpectralComparisonStatement` is derived from the
comparison in Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1, §6.3, particularly (6.2)–(6.3). There the comparison starts
from a particular globalization (Lemma 6.5); the Library statement adapts it to the hypotheses
above, and its Markdown, `CuspidalCyclicLiftSpectralComparisonStatement.md`, describes that
adaptation and its other sources. The splitting by rank is internal to this Library and is not a
theorem of the literature. It separates the case `r = 0`, where the argument through the trace
formula is not needed, from the case `r ≠ 0`.

The intended argument for `r = 0` is as follows. A cuspidal realization of `GL_1` over `K` with
unitary central character `χ` is the rank-one realization of the Hecke character `χ`. Its lift
is the rank-one realization of the norm pullback `χ ∘ N_{L/K}`, a unitary Hecke character of
`L`, with the presentation whose exceptional places are the places where `χ ∘ N_{L/K}` is
ramified; take the list to have one member and `b = 1`. At a place `w` of `L` above `v`, the
local component of `χ ∘ N_{L/K}` at `w` is the composition of the local component `χ_v` with
the local norm. At a split place this is `χ_v` itself, so clause 2 holds with `a = 1`. At a
place with a single place above it, the character `χ_v ∘ N` is a `σ`-lift of `χ_v` (the base
change of a character of `GL_1` is its composition with the norm), which gives clause 3 with the
constant of that lift.
