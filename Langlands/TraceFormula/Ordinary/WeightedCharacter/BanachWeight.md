# Smooth extension of a Banach-valued chamber sum

This is a local Banach-space version of Arthur, *An introduction to the
trace formula* (2005), §17, Lemma 17.1. The operator limit before
(2.3) in *Canonical normalization of weighted characters and a transfer
conjecture* (1998), §2, p. 4, motivates taking values in a space of
operators. The topology in this statement is that of a Banach space.

For a root set \(R\) and Levi space \(a\) use the chambers and the
polynomials \(\theta_S\) of `GMFamilies`. Suppose the functions
\(c_S:a^*\to F\) take values in a complex Banach space and satisfy
`BanachWeight.SmoothGerm`. This means that on a common neighborhood
of zero they are smooth in real coordinates and that adjacent functions
agree on their common wall. On `regular`, the set where all chamber
polynomials are nonzero, `weightedSum` is
\[
 W(\Lambda)=\sum_{S\in\mathcal P(M)}\theta_S(\Lambda)^{-1}c_S(\Lambda).
\]

`BanachWeightStatement` asserts that there is a smooth function \(f\)
on the full parameter space agreeing with \(W\) on the regular set
near zero. In particular \(W\) tends in norm to \(f(0)\) through that
set. Every continuous complex linear functional \(L\) takes this
limit to the scalar weighted limit of the chamber functions \(L\circ c_S\).

The assertion applies to operator-norm smooth families, including ones
obtained by inserting bounded operators on the left and right. No
smoothness assertion about specific intertwiners is included.
