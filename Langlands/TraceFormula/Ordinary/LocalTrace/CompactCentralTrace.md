# The local kernel for a torus with compact central quotient

Let \(G\) be a locally compact abelian topological group, \(Z\) a closed
subgroup, and \(\zeta:Z\to\mathbb T\) a continuous homomorphism. Suppose
\(Q=G/Z\) is compact. Give \(Q\) its Borel space and a weakly regular left
invariant probability measure \(\mu\). Give the outer kernel quotient
\(G/C\) a probability measure \(\nu\). In the local formula \(C=A_G(F)Z(F)\).
The kernel calculation uses only the total mass of this last measure.

`CompactTorus.Test` consists of continuous functions satisfying
\(f(zx)=\zeta(z)^{-1}f(x)\). `Test.ofHecke` and `Test.ofSchwartz` give
the underlying functions for `NonarchimedeanHecke` and `CentralSchwartz`
respectively. For the latter, in a topological group admitting a compact
open subgroup, the union of the compact open levels gives local constancy.
Thus both spaces enter the same calculation without a limiting argument.

The following equality specializes the two-copy kernel of Arthur,
*A local trace formula* (1991), (2.1) and (3.3), and the two expansions in
*A stable trace formula III*, §6, (6.3) and (6.4), to the one-Levi abelian
case with the central convention of §6.

\[
\begin{aligned}
 \widetilde J(f\otimes\bar g)
  &=\int_Q f(x)\overline{g(x)}\,d\mu(xZ)\\
  &=\sum_{\substack{\tau\in\widehat G\\ \tau|_Z=\zeta}}
       \tau(f)\overline{\tau(g)},\qquad
 \tau(f)=\int_Q f(x)\tau(x)\,d\mu(xZ).
\end{aligned}
\]

The first equality is `distribution_eq` for `localDistribution` and the
second is `hasSum_spectral` with the sides reversed. The sum is the
integral for counting measure by `integral_spectral`, using any measurable
space on the parameter set with measurable singletons. The series is
absolutely summable. The torus interpretation has trivial conjugation and
discriminant one. The diagonal orbital term is consequently the value of
the product of the two tests. There is no proper Levi correction.
These equalities are for character parameters. They do not assert a
classification of representations.

## Kernel calculation

`orbital` descends \(f\bar g\), whose two central factors cancel.
`diagonal_integrand` identifies the kernel integrand at \((x,x)\) with
the translate of `orbital` by \(xZ\), using commutativity. Translation
invariance gives `kernel_eq`. In a zero dimensional truncation space,
with \(M_0=G\) and a nonempty Weyl set, the hull contains the unique
height. Taking both compact factors to be the identity gives
`truncation_one`. The outer integrand is constant, so integrating it
against \(\nu\) and using the rank zero branch of `localDistribution`
gives the first equality. The lattice, roots and regularity parameter
are immaterial in that branch. `integrable_orbital`, `integrable_kernel`
and `integrable_truncation` justify the three integrals by compactness
or constancy.

## Spectral calculation

For each extension \(\tau\), `untwist` gives the continuous function
\(xZ\mapsto f(x)\tau(x)\). Central invariance makes the values independent
of representatives, and `integrable_untwist` gives integrability. Choose
one extension \(\omega\) by `exists_extension` from `CompactCentralDual`.
Reindex all parameters by \(\tau(x)=\omega(x)\chi(xZ)\). Then `character`
at \(\tau\) is `trace` of the untwisted test at \(\chi\).
`untwist_mul_conj` cancels the two factors of \(\omega\) in the orbital
term. Applying `hasSum_diagonal` from `CompactTorusFourier` to the two
untwisted tests and using the parameter bijection proves `hasSum_spectral`.
`integrable_spectral` uses absolute summability, and integration against
the sum of the point masses gives the last integral formula.
