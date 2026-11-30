# Proof of the reduction of the spectral comparison to positive rank

Module `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReduction`, namespace
`Langlands.TraceFormula`. The theorem `cuspidalCyclicLiftSpectralComparisonRankReduction`
proves `CuspidalCyclicLiftSpectralComparisonRankReductionStatement.{u, uV, uW}` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReductionStatement`): the
positive-rank statement `CuspidalCyclicLiftSpectralComparisonPositiveRankStatement` implies
`CuspidalCyclicLiftSpectralComparisonStatement`. Like the statement module, this module makes
the five `AddCommGroup` instances of
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement` local instances.

## The case split

The proof introduces the positive-rank hypothesis and all hypotheses of the full statement,
then splits on `r = 0`. If `r ≠ 0`, the positive-rank hypothesis applied to the same data and
to `r ≠ 0` is the goal. If `r = 0`, the proof builds the lift directly. The rest of this page
describes that case. It uses no hypothesis beyond those of the full statement.

## The rank-one lift

The unitary central character hypothesis gives a Hecke character `χ` of `K` with `‖χ x‖ = 1`
for every idele class `x`, such that `S` has central character `χ`. Let
`χL = HeckeCharacter.normComp χ` be its pullback along the idele-class norm of `L/K`. The list
has one member (`k = 1`). Its realization is
`RankOneHecke.cuspidal χL`, the rank-one cuspidal realization of `χL`. Its presentation is
`RankOneHecke.unramifiedPresentation χL` (module
`Langlands.Automorphic.RankOneHeckeUnramifiedPresentation`), whose exceptional places are the
finite places where `χL` is ramified.

The global clause is proved as follows:

- unitary central character: `RankOneHecke.cuspidal χL` has central character `χL`
  (`RankOneHecke.cuspidal_hasCentralCharacter`), and `χL` is unitary because its value at an
  idele class `x` is the value of `χ` at the norm of `x`;
- arithmetic weak base change of `D.spectralSystem`:
  `RankOneHecke.unramifiedPresentation_normComp_isArithmeticWeakBaseChangeOf`;
- Satake parameters at places outside the exceptional set of `D` whose places above have
  ramification index one: `RankOneHecke.unramifiedPresentation_normComp_satake`;
- irreducible admissible local components at every finite place of `L`:
  `RankOneHecke.unramifiedPresentation_localComponent_isIrreducible_admissible`.

## The local clauses

The local clauses come from `cuspidalCyclicLiftRankOneLocalComparison` (module
`Langlands.TraceFormula.CuspidalCyclicLiftRankOne`), which proves
`CuspidalCyclicLiftRankOneLocalComparisonStatement`. It is applied to `S`, `D`,
`RankOneHecke.cuspidal χL` and its presentation, with the hypotheses that the local components
on both sides are irreducible and admissible and that the two central characters are `χ` and
`χL`. It gives two facts:

- at a finite place `v` split with cyclic shift action and every `w | v`, an equivalence of the
  pulled-back upper component `completionPlaceAboveRepresentation v w Π_w` with `π_v`;
- at a finite place `v` with a single place `w` above it, `IsLiftAtDistinguishedTensor`: the
  upper component, transported to `GL_1(K_v ⊗_K L)`, is a `σ`-lift of `π_v` (`IsSigmaLift`,
  with an intertwiner and a constant `c ≠ 0`, on every concordant pair).

Two private lemmas turn these facts into clauses 2 and 3 of the full statement.

`split_of_equiv` takes an equivalence `e` of the pulled-back upper component with an
irreducible admissible lower component. Admissibility transfers along `e.symm` by
`isAdmissible_of_equiv`. Irreducibility transfers by `Clifford.isIrreducible_of_equiv`. The two
character distributions agree for every Haar measure and every Schwartz–Bruhat test by
`Character.distribution_eq_of_equiv`. Clause 2 then holds with `b = 1` and `a = 1`, after
`Fin.sum_univ_one` and `one_mul` reduce the one-term sum.

`unique_of_isLiftAtDistinguishedTensor` unpacks `IsLiftAtDistinguishedTensor`. It gives the
admissibility of both sides, the intertwiner, the constant `c ≠ 0` and the twisted trace
identity on every concordant pair. The identity holds in particular on the pairs that clause 3
allows: `σ`-regularly supported `φ`, regularly supported `f`, and norm determinants on the
support of `f`. These three support hypotheses are not used. Clause 3 then holds with `b = 1`,
`a = c` and `A` the intertwiner, after the same reduction of the one-term sum.

## Implementation notes

The main `refine` gives the list as constant families `fun _ => …` over `Fin 1`. It leaves
beta-redexes of these families in the remaining goals, and `all_goals beta_reduce` removes them
before the goals are closed. The rank split uses `by_cases` and `subst`.
