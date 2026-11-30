# Higher-degree spectral comparison for the cuspidal cyclic lift: reduction to the weak lift

Module `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement`,
namespace `Langlands.TraceFormula`. It is a statement module and contains no proof. It defines one
proposition, with universe parameters `u uV uW`:

- `CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement`.

## The statement

`CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement` is the implication

`CuspidalCyclicStableWeakLiftStatement.{u, uV, uW} →
  CyclicStableCuspidalDescentTraceIdentityStatement.{u, u, uV, uW} →
    Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement.{u, u, uV, uW} →
      CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement.{u, uV, uW}`.

The conclusion, `CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`), is
`CuspidalCyclicLiftSpectralComparisonStatement` with the two additional hypotheses `l ≠ 1` and
`r ≠ 0`: the spectral comparison for the cuspidal cyclic lift of `GL_{r+1}` in rank `r ≠ 0` and
cyclic degree `l ≠ 1`. The three hypotheses are the following Library propositions.

1. `CuspidalCyclicStableWeakLiftStatement` (module
   `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement`). Under the hypotheses of the
   higher-degree comparison there are a cuspidal realization `T` over `L` and a presentation `P`.
   They have the global properties of clause 1 of the comparison and isomorphic components at the
   split places, the class of `T` is `σ`-stable, and the components of `P` above `v₁` and `v₂`
   are supercuspidal.
2. `CyclicStableCuspidalDescentTraceIdentityStatement` (module
   `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement`), used with both
   field universes equal to `u`. A σ-stable cusp `T` with unitary central character,
   supercuspidal above two split places and with irreducible admissible component at a place `w`
   alone above `v` is a weak base change of a cuspidal `S'`. Its twisted trace at `w` is a
   nonzero multiple of the trace of `π'_v` on regularly supported concordant pairs with
   determinants in the norm group.
3. `WeakBaseChangeFiberNormTraceStatement` (module
   `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement`), used with both field
   universes equal to `u`. Two cuspidal realizations over `K` with the same weak base change have
   equal traces at `v`, at irreducible admissible components, on Schwartz–Bruhat functions
   supported on elements whose determinant is a norm from `(K_v ⊗_K L)^×`.

Assuming the three propositions, the higher-degree comparison follows. This is an implication
between Library propositions; it does not by itself establish any of them.

## Provenance

The splitting is internal to this Library. The higher-degree comparison is a case of
`CuspidalCyclicLiftSpectralComparisonStatement`, which is derived from the comparison in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3, particularly (6.2)–(6.3), as described in its Markdown. The route of
this reduction is as follows. The weak lift gives the global clause and, at the split places, the
ordinary trace identity with both constants equal to one. At a place with one place above, the
twisted identity comes from weak descent with a trace identity, as in Arthur–Clozel's (6.5)
(printed p. 57), where the lower representations are twists of one another and their local
characters coincide on the image of the norm. The fibre trace equality is that coincidence.
