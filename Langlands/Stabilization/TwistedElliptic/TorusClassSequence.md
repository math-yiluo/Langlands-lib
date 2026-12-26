# Adelic classes of a two-term complex

For a homomorphism \(f:S\to T\) over a number field the three kernel
identities `edge_ker`, `project_ker` and `singleMap_ker` establish
exactness at the interior terms of

\[
 H^1(S)\longrightarrow H^1(T)
 \xrightarrow{\mathrm{edge}}\mathbb H^1[S\xrightarrow f T]
 \xrightarrow{\mathrm{project}}H^2(S)\longrightarrow H^2(T).
\]

Here \(S,T\) denote the adelic-class coefficients
\(U(\overline F\otimes_F\mathbb A_F)/U(\overline F)\) of the respective
groups. The complex has \(T\) in degree zero. The Lean constructions
`pair` and `single` shift it and the one-term complex so that the
displayed groups are computed by `CoeffComplex.H0`. First cohomology
of one group is `Elliptic.TorusAdeleH1`. The lemma `smul_eq` identifies
its Galois action with `Adelic.classAction` by reduction. All cochains
are locally constant with discrete coefficients.

This is the cochain calculation for the shifted pairs used in the
degree-one comparison for Labesse, *Stable twisted trace formula,
elliptic terms*, IV.1, p. 511. The proof uses the differentials of
`TotalZero` and applies to commutative group schemes without a torus
hypothesis.

## Proof

The map `edge` sends a cocycle \(z\) to the class of \((1,z,1)\).
Changing \(z\) by a coboundary with parameter \(c\) changes this triple
by the total boundary of \((1,c)\). If the triple is a boundary of
\((u,c)\), then \(u\) is a cocycle and \(z\) represents the image
of its class under \(f\). Conversely \((u,1)\) supplies a boundary
for the image of any cocycle \(u\).

The projection retains the two-cocycle \(a\) of a triple \((a,b,1)\).
If \(a=\partial u\), then \(b/f(u)\) is a one-cocycle. Its image under
`edge` differs from the triple by a boundary. Conversely the projection
of every edge class is trivial.

Finally, a two-cocycle \(a\) lifts to a triple precisely when
\(f(a)=\partial b\) for some locally constant \(b\), which is the
vanishing test in \(H^2(T)\). `edge_natural` and `project_natural`
compute the induced maps on the corresponding coordinates of a
morphism of pairs.
