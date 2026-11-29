# Archimedean trace transport in the matrix coordinates

## Change of coordinates

Let \(F\) and \(L\) be number fields in one universe, \(G\) a group scheme over \(F\), and \(d_\infty\colon G(F_\infty)\simeq\mathrm{GL}_n(L_\infty)\) an isomorphism of topological groups from the infinite adelic points of \(G\) to the infinite adelic matrix group of \(L\). For a measure \(m\) on the matrix group, let \(\nu=(d_\infty^{-1})_*m\) be its pushforward to \(G(F_\infty)\). Then \(d_\infty\) carries \(\nu\) to \(m\) (`measurePreserving_schemeArchimedeanCoordinates`).

Let \(\tau\) be a norm-preserving action of \(G(F_\infty)\) on a complex Hilbert space, with orbit maps almost everywhere strongly measurable for \(\nu\), and let \(\sigma=\tau\circ d_\infty^{-1}\) be the transported action of the matrix group. For a function \(a\) on the matrix group that is integrable for \(m\), `schemeArchimedeanIntegratedAction_eq` gives

\[
\int_{G(F_\infty)} a(d_\infty g)\,\tau(g)\,d\nu(g)=\int_{\mathrm{GL}_n(L_\infty)} a(x)\,\sigma(x)\,dm(x).
\]

It is proved on every vector by change of variables along the measure-preserving map \(d_\infty\).

## Trace class for an embedded factor

Assume moreover that \(G\) is affine, of finite type and connected reductive, that the parabolic dynamic statement `ParabolicDynamicStatement` holds, and that the split central torus and character restriction data are given; these define the full cuspidal space `fullAEL2CuspidalSubmodule`. Assume that the canonical Haar measure of the norm-one subgroup `normOneSubgroup F G` is right invariant; this defines the right translation action \(\pi\) on the cuspidal space. Assume that \(m\) is a Haar measure. Let \(d\colon G(\mathbb A_F)\simeq\mathrm{GL}_n(\mathbb A_L)\) be an isomorphism of topological groups. `SchemeArchimedeanTraceTransportStatement` has the following premises.

- \(d\) is compatible with the infinite inclusions: \(d(g_\infty)=(d_\infty g)_\infty\) for every infinite point \(g\).
- `HasCuspidalArchimedeanTraceClass` holds for \(d\): smooth compactly supported kernels act by trace-class operators on every topologically irreducible norm-preserving representation of \(\mathrm{GL}_n(L_\infty)\) realized isometrically and equivariantly in the cuspidal space through \(d\).
- \(\tau\) is topologically irreducible.
- There is a linear isometry \(j\) into the cuspidal space with \(j\tau(g)=\pi(g_\infty)j\).

The conclusion is that for every smooth compactly supported kernel \(a\) on \(\mathrm{GL}_n(L_\infty)\) the integrated operator of \(a\circ d_\infty\) on \(\tau\), for the measure \(\nu\), is trace class. The theorem `schemeArchimedeanTraceTransport` proves it. Compatibility of \(d\) with the infinite inclusions turns \(j\) into an embedding of \(\sigma\) that is equivariant in the matrix coordinates. Topological irreducibility passes from \(\tau\) to \(\sigma\) because \(d_\infty\) is surjective. The trace-class premise applies to \(\sigma\), and the integrated-operator equality transports the result.

## The matched test on the Weil group

`exists_matchedWeilArchimedeanTraceDetection` specializes to the Weil restriction \(W\) of \(\mathrm{GL}_{r+1}\) from \(L\) to \(K\), with \(d\) the comparison `cyclicWeilAdelicHomeomorph` and \(d_\infty\) its infinite factor `cyclicWeilInfiniteHomeomorph`. Its hypotheses are:

- \(L/K\) is a cyclic extension of number fields of degree \(l\ge 2\) with generator \(\sigma_0\), unramified at the infinite places;
- \(W\) is affine, of finite type and connected reductive, with the central torus data, the parabolic dynamic statement `ParabolicDynamicStatement` holds, and the canonical Haar measure of the norm-one subgroup `normOneSubgroup K W` is right invariant;
- Haar measures \(m_K\) and \(m_L\) are given on the general linear groups of every infinite completion of \(K\) and of \(L\). The upper measures \(m_L\) normalize the local convolutions of the upper tests and the integration: \(m\) is the product Haar measure on \(\mathrm{GL}_{r+1}(L_\infty)\) built from \(m_L\), and \(\nu=(d_\infty^{-1})_*m\). The lower measures \(m_K\) normalize the local convolutions of the lower tests;
- \(\tau\) is a jointly continuous, norm-preserving, topologically irreducible representation of \(W(K_\infty)\) realized isometrically and equivariantly in the cuspidal space of \(W\);
- \(A\) is a supplied surjective bounded linear endomorphism of the space of \(\tau\). In the trace formula application \(A\) is the intertwiner of \(\tau\) with its twist by \(\sigma_0\), but no intertwining property is assumed here.

The conclusion is a matched adelic archimedean convolution datum \(M\) for \(m_K\) and \(m_L\) such that the upper test \(f=\mathrm{value}(M.\mathrm{upper})\circ d_\infty\) is integrable for \(\nu\), its integrated operator \(R\) on \(\tau\) is trace class, and \(\operatorname{tr}(R\circ A)\ne 0\). The datum \(M\) carries its own family `M.mWeil` of Haar measures on the general linear groups over the local base change algebras `LocalBaseChangeAlgebra` of \(L/K\) at the infinite places of \(K\); the local concordance equations of \(M\) between upper and lower values are taken for \(m_K\) and `M.mWeil`. That family is separate from \(m_L\) and does not enter the integrated operator \(R\).

The proof transports \(\tau\) to the matrix coordinates. The Weil case of the cuspidal archimedean trace-class theorem, `weilGeneralLinearCuspidalArchimedeanTraceClass`, gives trace class of all smooth kernels there. `archimedeanTensorTraceDetection` chooses, at every infinite place of \(L\), a convolution of two smooth compactly supported functions whose product over the places has nonzero trace against \(A\). Split matching at the infinite places of \(K\), `matchedAdelicArchimedeanConvolution`, keeps these upper tests and supplies their lower convolutions. The integrated-operator equality carries trace class and the nonzero trace back to the scheme coordinates with the pulled-back product Haar measure.
