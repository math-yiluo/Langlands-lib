# Integration over the middle quotient with a compact density

For a single place and \(Q=G\), Arthur, *The local behaviour of weighted
orbital integrals*, §6, p. 251, rewrites the middle integral of (6.2)
using a unipotent radical and a compact factor. `ArthurMiddleMeasureStatement`
is a measure-theoretic variant for use in the twisted perturbation formula
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(2), pp. 185–186. The intended \(K\) is the ambient neutral
semisimple centralizer on rational points and \(H\) is its Levi subgroup
from the original Levi centralizer.

Let \(K\) be a locally compact second countable Hausdorff group with its
Borel measurable structure. Let \(H,N,P\) be closed subgroups such that
\(H\) normalizes \(N\), multiplication \(H\times N\to P\) is a
homeomorphism and \(P\backslash K\) is compact. Fix left Haar measures
\(dk,dn\), and `OrbitMeasure` data consisting of closedness of \(H\),
two-sided Haar measure \(dh\), and a compatible measure \(d\nu\) on
\(H\backslash K\).

There exists a nonnegative continuous compactly supported function \(b\)
on \(K\) such that \(d\delta=b\,dk\) is finite, concentrated on the
topological support of \(b\), and
\[
 (h,n,k\mapsto h(nk))_*(dh\otimes dn\otimes d\delta)=dk,
 \qquad
 (n,k\mapsto Hnk)_*(dn\otimes d\delta)=d\nu.
\]
The compact factor here is a density on the group. Its construction uses
compactness of the parabolic quotient and normalization by right Haar
measure on \(P\). No unimodularity of \(P\) or compact subgroup giving
an Iwasawa decomposition is assumed.
