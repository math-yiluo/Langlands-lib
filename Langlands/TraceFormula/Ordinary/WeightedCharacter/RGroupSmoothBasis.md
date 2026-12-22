# Self-intertwining operators under Hilbert completion

The smooth representation used in nonarchimedean induction is algebraic,
whereas `RGroup.IntertwiningBasis` refers to continuous operators on a
Hilbert space. `RGroup.SmoothBasisStatement` relates these two descriptions
by applying admissible smooth-vector recovery to the completion defined
by an invariant positive form.

Let \(G\) be a topological group in which every open subgroup contains a
compact open subgroup. Let \((V,\rho)\) be an admissible smooth complex
representation with invariant positive form \(b\). Write \(j:V\to H\)
for its canonical map into `b.HilbertCompletion`. For every open subgroup
\(K\) we have \(j(V^K)=H^K\), and this space has finite complex dimension.

`SmoothBasis` concerns a group \(E\) with central subgroup \(Z\) and a
character \(\chi:Z\to\mathbb C^\times\). It assumes a representation
\(R\) of \(E\) on \(V\) preserving \(b\), commuting with \(\rho\), and
acting on \(Z\) by \(\chi^{-1}\). The \(R(r)\) must span the algebra of
all \(G\)-endomorphisms of \(V\), and the identity must lie outside the
span of \(R(r)\) for \(r\notin Z\).

Under these hypotheses the action extends to a homomorphism \(T\) into
the continuous linear endomorphisms of \(H\), preserving norms and satisfying
\(T(r)j(v)=j(R(r)v)\). The completed action satisfies `IntertwiningBasis`,
including the spanning assertion for the bounded commutant and the same
independence condition. This reduction leaves the two algebraic span
conditions to be established for the smooth inducing model.
