# Constant terms on a central extension

The theorem `auxiliaryStatement` proves the three clauses of
[`AuxiliaryStatement`](Auxiliary.md) for the normalization of Mœglin–Waldspurger,
vol. 1, §I.3.1, pp. 56–57, with the formula of Waldspurger, §5.4, p. 125.
For an auxiliary chart `A` write

\[
  x(y,u,k)=A.\mathrm{act}(k)\bigl(j(y)\sigma(u)\bigr),\qquad
  F(y,u,k)=\omega(k) f\bigl(x(y,u,k)\bigr).
\]

The constant term at \(y\in Y_1\) is the integral of \(F(y,\cdot,\cdot)\)
on \(U\times K\) against `P.radicalMeasure dg dm`, multiplied by
\(\sqrt{\delta_P(\pi_Y y)}\).

## Lifted conjugation and the central character

If \(g\) and \(s\) lift the same element, then \(g^{-1}s=i(c(a))\) for
some \(a\in Z\). Since this kernel element acts trivially by twisted
conjugation, `AuxiliaryChart.act_lift` identifies the action with conjugation
by any lift. The map \(\pi\times\mathrm{id}_{X_1}\) is an open quotient.
After composition with it the action is continuous twisted conjugation,
which proves joint continuity in `continuous_act` without a continuous
choice of lifts.

By `act_center`, central translation commutes with lifted conjugation. It
also commutes with the right action of \(\sigma(u)\). Thus replacing \(y\)
by \(c(a)y\) replaces \(x(y,u,k)\) by \(i(c(a))x(y,u,k)\) and multiplies
\(F\) by \(\chi(a)^{-1}\) under the character hypothesis. The projection
\(\pi_Y y\) stays fixed by `fiberY`. The theorem `auxiliaryCentral` now
follows from `integral_const_mul`, which for complex scalars needs no
integrability hypothesis.

## Absolute convergence, continuity and support

Suppose the nonzero locus of \(f\) projects into a compact set \(S\subset X\).
By `project_argument`, a nonzero value of \(F\) implies

\[
  k^{-1} P.j(\pi_Y y) u k = \pi_X(x(y,u,k)) \in S.
\]

The estimate [`LeviChart.compact_bounds`](CompactProof.md) gives compact
sets \(T\subset Y\) and \(U_0\subset U\) containing \(\pi_Y y\) and \(u\)
respectively for all such triples. It uses the closed embedding
\((t,u)\mapsto P.j(t)u\) and compactness of \(K\) to undo the conjugation.

In `auxiliaryCompact`, [`iwasawaMeasure`](IwasawaProof.md) writes the measure
as a product of Haar measures. The integrand is jointly continuous by
`continuous_argument` and continuity of \(f\) and \(\omega\). Its support
in the integration variables lies in the same compact \(U_0\times K\) for
every \(y\). This gives integrability at each point and continuity of the
integral by `continuousOn_integral_of_compact_support`. An orbit chart
identifies \(Y\) with the locally compact group \(M\), so
[`modulusStatement`](ModulusProof.md) gives continuity of the modulus.
Taking the square root and composing with \(\pi_Y\) gives the continuous
normalizing factor.

Outside \(\pi_Y^{-1}(T)\) the entire integrand vanishes. To obtain a single
compact set \(\Omega\subset Y_1\) meeting all fibers over \(T\), `compact_lifts`
covers \(T\) by the open images under \(\pi_Y\) of interiors of compact
neighborhoods upstairs. Take a finite subcover and let \(\Omega\) be the
union of the corresponding compact neighborhoods. At each point where the
constant term is nonzero, `fiberY` gives an \(a\in Z\) with \(c(a)y\in\Omega\).

## Comparison for trivial ambient character

In the compatible nonarchimedean coordinates, `auxiliaryComparison` uses
uniqueness in `iwasawaMeasure` to identify the radical measure with the
specified `du.prod dk`. Every element has a lift, so `act_lift` and
`S.action.lifted` identify the two actions using the equality of the
projections. The domain of `L.radical` depends on the downstairs chart.
The proof first allows an arbitrary map from that chart's radical to the
upstairs group satisfying the given pointwise agreement with \(\sigma\).
After substituting `P.parabolicChart h du dk` for the chart, this agreement
gives equality of functions. The Levi inclusion and projection agree by
hypothesis, the root is the same square root by definition, and \(\omega=1\)
removes the weight. This gives pointwise equality with
[`AuxiliaryLevi.constant`](../../../Endoscopy/SimultaneousTransfer/AuxiliaryLevi.md).
