# Approach to the identity off the root walls

`Langlands.TraceFormula.Local.ArthurApproachStatement` says that Arthur's limit
\(a\to1\) in Mœglin–Waldspurger II.1.2(2) is taken along a nontrivial filter.
Without this, `limUnder` along the filter carries no information.

## Setting

Let \(F\) be a nonarchimedean local field, \(R\) a finite set of vectors of a
Euclidean space \(E\), \(a\subseteq E\) a subspace, and \(T\) a finite type.
`Torus F T` is the split torus \((F^\times)^T\) with its product topology.
Let \(\chi\) assign to every \(\alpha\in a\) an integral character
\(\chi_\alpha\in\mathbb Z^T\), with value
\(\chi_\alpha(t)=\prod_i t_i^{\chi_\alpha(i)}\) (`LogGerm.eval`).

`offRootWalls R a F χ` (module `CorrectionLimit`) is the set of \(t\) with
\[
 |\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F\neq0
\]
for every nonzero restricted root \(\alpha\) (`restrictedRoots a R` without
\(0\)). This means \(\chi_\alpha(t)\neq\pm1\).

## Statement

If \(\chi_\alpha\neq0\) for every nonzero restricted root \(\alpha\), then the
filter of neighbourhoods of \(1\) within `offRootWalls R a F χ` is not
trivial (`Filter.NeBot`). Equivalently, \(1\) lies in the closure of
`offRootWalls R a F χ`.

In `ArthurData` (module `ArthurWeighted`), \(\chi_\alpha\) reads the
restricted root \(\alpha\) on the split torus through `ArthurData.cen`. In the
source this torus is the split component \(A_{\tilde M}\) and the hypothesis
holds, since a nonzero root is a nontrivial character of \(A_{\tilde M}\). The
abstract data do not impose it. With \(T\) empty, for instance, every
\(\chi_\alpha\) vanishes, and when \(R\) has a nonzero restricted root the set
`offRootWalls R a F χ` is empty.

## Mathematical origin

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, printed p. 186 (`moeglin-waldspurger-2016-twisted-stabilization-1`),
take \(a\in A_{\tilde M}(F)\) in general position and let \(a\) tend to \(1\).
The statement is the elementary fact behind this limit, an internal
consequence. Choose \(\mu\in\mathbb Z^T\) with
\(k_\alpha=\langle\chi_\alpha,\mu\rangle\neq0\) for all \(\alpha\). This avoids
finitely many proper sublattices. For \(x\in F^\times\), the point
\(t=(x^{\mu_i})_i\) has \(\chi_\alpha(t)=x^{k_\alpha}\). Elements \(x\) of
infinite order exist arbitrarily close to \(1\): for large \(n\), every
\(x\neq1\) in \(1+\mathfrak p^n\) has infinite order. Their images \(t\) tend
to \(1\) and lie off every wall.

This file states the result and does not prove it.
