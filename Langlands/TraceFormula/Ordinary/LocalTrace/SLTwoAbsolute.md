# From orbital estimates to the geometric expansion on SL₂

`geometricExpansion_of_weyl` proves `SLTwoGeometricExpansionStatement`
conditionally on three inputs.

* `UniqueConstantTermStatement` gives uniqueness for the rank-one lattice.
* `SLTwoConvergenceStatement` provides the orbital convergence estimates.
* The ordinary one-function formula `IsWeylIntegral` is assumed for the
  normalized Haar data of the geometric statement with a σ-finite Weil quotient.

The result uses the central quotient measures and the range $0<\delta\le2$
of `SLTwoGeometricExpansionStatement`. It concerns the preliminary geometric
side with the lattice weight. The finite unfolding and constant-term comparison
are those of `geometricSide_of_weyl` in `SLTwoUnfolding`. The point of this
reduction is that the hypotheses about iterated orbital integrals suffice for
the absolute integrals on product spaces used there.

## Taking absolute values before integrating

For locally constant, compactly supported, centrally equivariant tests $f_i$,
`normTest` gives $g_i(x)=|f_i(x)|$ as a complex number. These tests still
have compact support and local constancy, and `IsEquivariant.norm_apply`
gives equivariance with the trivial character. `integrable_densities_of_convergence`
applies the convergence statement to this pair. It recovers σ-finiteness of
$dq$ and integrability of all three densities in `geometricSide_of_weyl`.

The auxiliary product criterion uses `integrable_prod_iff`. For a jointly
measurable complex function it suffices that almost every fiber of its
absolute value be integrable and that the resulting fiber integral be an
integrable function of the first variable. The proof passes between real
norms and their complex embeddings inside the integrals.

* For the elliptic term, the absolute value is
  $g_1(x)\overline{g_2(y^{-1}xy)}$. The elliptic set is measurable because
  its complement is the projection of the closed incidence set
  $c^2-\operatorname{tr}(x)c+1=0$. This set is σ-compact, so its projection
  is a countable union of compact sets. Thus estimates at every elliptic $x$
  apply almost everywhere for the restricted measure.
* In the split term, both $|D(\gamma)|_F$ and the volume weight $v$ are
  nonnegative. For weights $1$ and $v$, taking the absolute value therefore
  replaces the tests by $g_i$ and leaves the factors unchanged. The module
  `SLTwoSplitMeasurable` gives joint measurability. At regular $\gamma$,
  Fubini identifies the integral over $(G/M)^2$ with the iterated integral
  in `orbitalProduct` or `volumeOrbital`, after inserting the discriminant.
  At singular $\gamma$ the discriminant factor vanishes, so the product
  criterion needs no estimate of the unscaled orbital integral there.

Finally `nonempty_uniformizer` supplies a positive generator for the height
lattice, `uniqueConstantTerm_lattice` specializes uniqueness, and the
homeomorphism of the diagonal subgroup with $F^\times$ gives the topological
conditions for σ-finiteness of its Haar measure.
