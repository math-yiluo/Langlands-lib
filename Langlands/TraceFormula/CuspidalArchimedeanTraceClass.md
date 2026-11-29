# Trace class on realized cuspidal archimedean factors

## The cuspidal carrier

Let \(F\) be a number field and \(G\) an affine connected reductive group scheme of finite type over \(F\). Fix a commutative group scheme \(T\) with a central homomorphism \(i\colon T\to G\), an isomorphism of \(T\) with a split torus on a finite index set, and assume that restriction of characters along \(i\) is injective with image of finite index. The space of cusp forms is `fullAEL2CuspidalSubmodule`: the closed cuspidal subspace of the square-integrable functions on the positive rational quotient of the adelic points \(G(\mathbb A_F)\) attached to this split central torus and character restriction data. The adelic group acts on it by right translation through `fullAEL2CuspidalBoundedRightAction`, which is norm preserving and strongly continuous, and integrable functions act through `fullAEL2CuspidalIntegratedAction` for the Haar measure `Measure.haar` on \(G(\mathbb A_F)\). The Haar measure of the norm-one subgroup is assumed right invariant.

Let \(L\) be a number field in the same universe and \(d\colon G(\mathbb A_F)\simeq \mathrm{GL}_n(\mathbb A_L)\) an isomorphism of topological groups. It gives the adelic matrix coordinates in which smooth tensor tests are written: a smooth compactly supported kernel \(a\) on \(\mathrm{GL}_n(L_\infty)\) and a compact finite test \(b\) define the function \(x\mapsto (a\otimes b)(d(x))\).

## Statements

`HasSmoothKernelTraceClass` says, for a Haar measure \(m_\infty\) on \(\mathrm{GL}_n(L_\infty)\) and a norm-preserving action \(\sigma\) of that group on a complex Hilbert space with almost everywhere strongly measurable orbits, that the integrated operator \(\sigma(a)\) is trace class for every smooth compactly supported kernel \(a\).

`HasCuspidalArchimedeanTraceClass` asserts this property for every Haar measure \(m_\infty\) and every topologically irreducible such \(\sigma\) that admits a linear isometry \(j\) into the cuspidal space with \(j\sigma(g)=\pi(d^{-1}(g_\infty))j\), where \(g_\infty\) is the adele with infinite component \(g\) and trivial finite component.

`CuspidalArchimedeanTraceClassStatement` is the implication: if every tensor test \(x\mapsto(a\otimes b)(d(x))\) that is integrable for the Haar measure acts on the cuspidal space by a Hilbert–Schmidt operator, then `HasCuspidalArchimedeanTraceClass` holds. The theorem `cuspidalArchimedeanTraceClass` proves it.

`EmbeddedArchimedeanTraceClassStatement` is the same implication for an arbitrary second-countable topological group \(A\) with an isomorphism to \(\mathrm{GL}_n(\mathbb A_L)\), a Haar measure on \(A\), a strongly continuous norm-preserving action on a Hilbert space, and a nonzero bounded intertwiner in place of the isometry. The theorem `embeddedArchimedeanTraceClass` proves it.

## Proof

The adelic matrix group is the product of its infinite and finite factors. The helper `exists_second_factor_haar` decomposes the Haar measure on \(A\) into the prescribed infinite Haar measure and a finite Haar measure. For a compact open subgroup \(K\) of the finite factor, the product of a smooth kernel \(a\) with the indicator of \(K\) is a tensor test, so its integrated operator is Hilbert–Schmidt by hypothesis. `integratedFactorHilbertSchmidt` then makes \(\sigma(a)\) Hilbert–Schmidt for each smooth compactly supported kernel \(a\).

The Dixmier–Malliavin decomposition writes a smooth compactly supported kernel as a finite sum of convolutions of two smooth compactly supported kernels. The integrated operator of a convolution is the product of the two integrated operators, a product of two Hilbert–Schmidt operators is trace class, and the trace-class ideal is closed under finite sums. In the cuspidal case the isometry \(j\) is nonzero because a topologically irreducible representation acts on a nonzero space.

## Applications

`generalLinearCuspidalArchimedeanTraceClass` takes \(G=\mathrm{GL}_{r+1}\) over a number field \(K\), with \(L=K\) and \(d\) the standard identification `GeneralLinearGroupPoints.adelicHomeomorph`. The Hilbert–Schmidt premise is `generalLinearTensorCuspidalHilbertSchmidt_of_pos`.

`weilGeneralLinearCuspidalArchimedeanTraceClass` takes \(G\) the Weil restriction of \(\mathrm{GL}_{r+1}\) from a finite extension \(L\) of \(K\), assumed affine and of finite type, with \(d\) the comparison `cyclicWeilAdelicHomeomorph` with \(\mathrm{GL}_{r+1}(\mathbb A_L)\). The Hilbert–Schmidt premise is `weilGeneralLinearTensorHilbertSchmidt`. Here the smooth kernels live on the infinite adelic matrix group of the upper field.

Both applications assume the parabolic dynamic statement `ParabolicDynamicStatement` and connected reductivity of the group as explicit premises, together with the central torus data above.
