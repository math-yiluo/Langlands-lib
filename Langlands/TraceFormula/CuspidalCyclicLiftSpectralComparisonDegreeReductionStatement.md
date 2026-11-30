# The spectral comparison for the cuspidal cyclic lift: reduction to degree at least two (statement)

Module `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`,
namespace `Langlands.TraceFormula`. It is a statement module and contains no proof. It defines
two propositions, each with universe parameters `u uV uW`:

- `CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement`;
- `CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`.

## The statements

`CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement` is the Library statement
`CuspidalCyclicLiftSpectralComparisonPositiveRankStatement` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReductionStatement`) for cyclic
extensions of degree `l ≠ 1`. Its Lean text is that of the positive-rank statement, binder for
binder and in the same order, except that the hypothesis `IsCyclicAlgebra σ l →` is followed by
the extra hypothesis `l ≠ 1 →`. So it is `CuspidalCyclicLiftSpectralComparisonStatement` with
the two extra hypotheses `l ≠ 1` and `r ≠ 0`. In words: let `L/K` be a cyclic extension of
number fields of degree `l ≠ 1` with generator `σ`, with compact adele quotients, in which every
infinite place of `K` splits with cyclic shift action. Let `r ≠ 0`, let `S` be a cuspidal
operator realization of `GL_{r+1}` over `K` with unitary central character, and let `D` be a
spectral presentation of `S`. Assume the finite local components of `D` are irreducible and
admissible, and supercuspidal at two distinct finite places `v₁`, `v₂` that split with cyclic
shift action. Then the conclusion of `CuspidalCyclicLiftSpectralComparisonStatement` holds:
there are `k ≤ 1`, cuspidal realizations `T j` over `L` and presentations `P j` with the global
clause; at each split pair `(v, w)`, constants `b` and `a ≠ 0` chosen for that pair, before the
Haar measure and the test, give the ordinary trace identity; and at each place `v` with a
single place `w` above it, constants chosen for that pair give the twisted trace identity on
regularly supported concordant pairs.
`CuspidalCyclicLiftSpectralComparisonStatement.md` describes the notation, the local objects and
each clause.

`CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement` is the implication

`TwistedCharacterLocalIntegrabilityStatement.{u, u, u} →
  CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement.{u, uV, uW} →
    CuspidalCyclicLiftSpectralComparisonPositiveRankStatement.{u, uV, uW}`.

`TwistedCharacterLocalIntegrabilityStatement` (module
`Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement`) concerns a nonarchimedean
local field `F` of characteristic zero, a cyclic `F`-algebra `E` with its module topology and
generator `σ`, an irreducible admissible representation of `GL_n(E)` and a σ-intertwiner `A`.
It says that the twisted character distribution of the representation with `A` is given by a
function, and that this function is locally constant near every σ-regular element. Here it is
used with the field, the algebra and the carrier in `Type u`. For `E = F` and `σ = 1` it is the
local integrability of ordinary characters, `CharacterLocalIntegrabilityStatement`. Local
components of spectral presentations over a number field in `Type u` have carriers in
`Type u`.

Assuming local integrability and the higher-degree proposition, the positive-rank statement
follows once its case `l = 1` is established under the original hypotheses. Write `I` for local
integrability, `A` for the higher-degree proposition and `B` for the positive-rank statement
restricted to `l = 1`. The positive-rank statement is equivalent to `A ∧ B`, so the implication
is equivalent to `I → A → B`. A proof of `I → B` proves the implication; using the implication
to obtain the positive-rank statement still requires `I` and `A`.

## Instances

The module declares no instances. Like
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReductionStatement`, it makes the
five `AddCommGroup` instances of
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`
(`liftComparisonRationalAddCommGroup`, `liftComparisonContinuousAddCommGroup`,
`liftComparisonSmoothAddCommGroup`, `liftComparisonFormsAddCommGroup` and
`liftComparisonLocalSpaceAddCommGroup`) local instances. The higher-degree statement is
therefore elaborated with the same instance terms as the full statement.

## Provenance

The full proposition `CuspidalCyclicLiftSpectralComparisonStatement` is derived from the
comparison in Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §6.3, particularly (6.2)–(6.3). There the comparison starts from a
particular globalization (Lemma 6.5); the Library statement adapts it, and its Markdown,
`CuspidalCyclicLiftSpectralComparisonStatement.md`, describes that adaptation. The splitting
by degree is internal to this Library and is not a theorem of the literature. It separates the
case `l = 1`, where the trace formula is not needed, from the case `l ≠ 1`.
`TwistedCharacterLocalIntegrabilityStatement` is Clozel's theorem on the local integrability of
characters of non-connected reductive groups (Clozel
1987, Theorem 1), as described in `TwistedCharacterLocalIntegrabilityStatement.md`. For the
trivial extension it is Harish-Chandra's theorem on ordinary characters.

The intended argument for `l = 1` is as follows. Then `L/K` has degree one, so the structure
map `K → L` is a ring isomorphism. The lift is the arithmetic transport of `S` along its
inverse (`CuspidalOperatorRealization.arithmeticComap`). Its presentation is the transport of
`D` (`CuspidalSpectralPresentation.arithmeticComap`), with the local factors moved to the
carrier universe `uW` through equivalent small models, as in
`CuspidalSpectralPresentation.exists_small`. The list has one member and `b = 1`. Every
residue degree and every ramification index is one, so the Satake parameters agree with
those of `D` at corresponding places. At each place the local component of the transport is
`π_v` read through the isomorphism of completions. This gives clause 2 with `a = 1`. Every
finite place has a single place above it. There `σ` is the identity and concordance compares
ordinary orbital integrals. By local integrability, the trace of `π_v` at a test is the
integral of its character against the test, and this integral is determined by the orbital
integrals on the regular set. So clause 3 holds with the identity intertwiner and `a = 1`. The
ordinary local integrability used here is the case `E = F`, `σ = 1` of the twisted statement.
