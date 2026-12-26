# The comparison square on adelic classes

This is a conditional reduction of the comparison between the degree-one
index in Labesse, *Stable twisted trace formula, elliptic terms*, IV.1,
p. 511, and the image on components following (6.4.13) of
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4, pp. 99–100.

Write \(T_\Gamma(M)\) for the torsion subgroup of the coinvariants of
the character group \(M\) of the ambient dual centre. Let \(N\subset M\)
be the characters trivial on the intersection with the endoscopic dual
group. The homomorphism \(d:T_\Gamma(M)\to T_\Gamma(N)\) is induced by
the difference of pullback and the identity, as in `RelativeCentre`.

`DegreeOneSquare` asks for the vertical maps in a commutative diagram
with adelic-class coefficients in the top row

\[
\begin{array}{ccc}
\mathbb H^1[T_{\rm sc}\to T] &\xrightarrow{(1,v)}&
  \mathbb H^1[T_{\rm sc}\to V]\\
\downarrow\scriptstyle{\simeq} && \downarrow\\
T_\Gamma(M) & \xrightarrow{d} & T_\Gamma(N).
\end{array}
\]

On the image of the top arrow, the right map must vanish exactly on
the classes coming from \(H^2(S_{\rm sc})\). No surjectivity of that
vertical map is required. The construction of these arithmetic maps
is an input to this reduction.

## Proof

`DegreeOneSquare.stable_iff` uses `degreeOneMap_ker` to test membership
in the image from the shifted stable complex by vanishing in the pair
quotient. The preceding exactness and commutativity convert that test
into vanishing under \(d\) after the left isomorphism. Restrict the
codomain of this composite to the image of \(d\). The composite is now
surjective, so the first isomorphism theorem gives `cokernelEquiv`.
The formula `cokernelEquiv_mk` records its value on representatives.

`degreeOneComparison` combines this isomorphism with `projectionImage`
to obtain the required bijection. The latter uses a choice of finite
self-duality. `restrictionIndices` inserts the bijection into the
period calculation `restrictionIndicesOfPeriods` under the same
geometric and measure hypotheses as that calculation.
