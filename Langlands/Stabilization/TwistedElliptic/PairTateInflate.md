# Changing the splitting field of a Tate pair

Let \(E\subseteq L\) be finite Galois splitting levels inside the
algebraic closure of a number field \(F\). Assume that the inclusions
form scalar towers and that the source and target of \(f:S\to T\)
are split tori at both levels. Write \(j\) for cocharacter extension
and \(m=[L:E]\). For \(s\) invariant and \(f_*s=\nu_E x\), the new
pair is

\[
       (m\,j(s),j(x)).
\]

`AtLevel.total_inflate` proves equality of the two adelic classes
for arbitrary representatives of the respective arithmetic fundamental
classes. The statement is on representatives of lattice pairs and
includes the proof that the displayed upper pair is admissible.

## Derivation

This extends the change of level for the single-torus isomorphism
`GlobalTateNakayama.levelDuality_change` to the cochains of the
shifted pair. The arithmetic inputs are the inflation property in
`GlobalTateNakayama.arithmetic_spec` and the subgroup vanishing in
`GlobalTateNakayama.arithmetic_isTateClass`. The extra degree on the
source is forced by the norm calculation in `norm_lat`. Indeed,
restriction on Galois groups is surjective with kernel of order \(m\),
and the orbit of the extended target cocharacter factors through
restriction. Extension commutes with \(f_*\) by passage to the
algebraic closure, where `TorusShaLattice.towerExtension_comp` applies.

## Boundary calculation

Let \(p\) denote restriction, \(a\) the upper cocycle, and \(e\) the
lower cocycle with coefficients included in the upper idèle classes.
`inflation_cochain` negates the cochain from the arithmetic inflation
law to obtain \(m a=p^*e+\delta b\). For the degree-two entry the
boundary witness is the inflated evaluation of \(b\otimes j(s)\),
by invariance of \(j(s)\) and compatibility of evaluation with
inclusion. For the other entry `inflation_tensor` applies
`Tower.cochain_change` to the orbit of \(j(x)\). Its lower norm is
\(j(\nu_E x)=f_*j(s)\), so the term involving \(b\) is the image
of the first witness. Evaluating the remaining zero-cochain gives
the second witness in `one_inflate`. These two calculations exhibit
the ratio of the total cocycles as a boundary in `(pair f).H0`.
