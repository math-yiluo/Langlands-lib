# Three quotient measures in Arthur's descent

In *The local behaviour of weighted orbital integrals* (1988), §6, p. 250,
Arthur rewrites the integral following (6.1) as a triple integral. The
groups in order are the connected centralizer of the original element
in the Levi, the connected centralizers of its semisimple part in the
Levi and ambient group, and the ambient group itself. This page isolates
the measure identity used in that passage.

`ArthurTowerStatement` uses closed subgroups \(Z\le H\le K\le G\) of a
locally compact second countable Hausdorff group. Fix Haar measure on
\(G\) and an `OrbitMeasure` for \(Z\backslash G\), which also gives the
closedness of \(Z\), its two-sided Haar measure and Weil compatibility.
Choose any two-sided Haar measures on \(H\) and \(K\).

There are compatible measures on \(Z\backslash H\), \(H\backslash K\)
and \(K\backslash G\), each s-finite. The Haar measures on the copies of
\(Z\) inside \(H\) and of \(H\) inside \(K\) transport to the original
ones under the natural subgroup equivalences. All three projections have
Borel sections. For **every** choice of such sections \(a,b,c\) in that
order, the product measure on

\[
 ((K\backslash G)\times(H\backslash K))\times(Z\backslash H)
\]

pushes forward under \(((y,x),v)\mapsto Z\,a(v)b(x)c(y)\) to the given
measure on \(Z\backslash G\). This formulation allows an integrand to
depend on all three variables, including a character on the inner group.
It asserts an identity of measures. Applying it to a particular orbital
integral also requires identifying the subgroups and the integrand.
