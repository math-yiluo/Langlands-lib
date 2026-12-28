# Local comparison of the neutral centralizers of adelic endpoints

`adelicEndpointLocal` proves `AdelicEndpointLocalStatement`. Fix a connected
reductive group \(G\) over a number field \(F\), an automorphism \(\theta\)
and a rational point \(p\) with \(p\theta\) quasi-semisimple. Write \(I\)
for the stable centralizer. An adelic left coset of \(I\) has an fppf local
representative \(y\), and its endpoint \(\delta\) satisfies
\(\delta=y^{-1}p\theta(y)\) on that cover.

Two comparisons follow from earlier results. `orbitalEndpointQuasiSemisimple`
gives local quasi-semisimplicity at the diagonal point and at every endpoint.
`orbitalNeutralComparison` gives compatibility of the diagonal neutral group
with completion, as well as the comparison between endpoints of translates.
Both apply at every finite and real place.

The remaining assertion is that the neutral twisted centralizers of \(\delta_v\)
and \(p_v\) are isomorphic over \(F_v\) for almost every finite \(v\). The proof
of `OrbitalSign.cofinite_neutral_iso` works for any \(p\) with the stated
endpoint data. It uses a central enlargement to deal with the possible
disconnectedness of \(I\).

## Mapping into a connected stabilizer

Use `CentralTorusQuotient.nonempty` from `CentralEnlargement` to embed \(G\)
by \(j\) into a connected reductive group \(H\) generated fppf locally by
\(j(G)\) and a central torus \(Z\). Its twist \(\varphi\) extends \(\theta\)
and fixes \(Z\). Let \(A\) be the identity component of the fixed group of
\(\operatorname{Int}(j(p))\circ\varphi\).

`stable_le_enlarged_neutral` shows that \(j(I)\) lies in \(A\). The preimage
of \(A\) is closed, so `Centralizer.range_stableι_le` reduces this to the
two generators of \(I\). The twisted centre maps into \(Z\), which is
connected and fixed by the enlarged twisted adjoint. The original neutral
centralizer is connected and maps into the same fixed group because \(j\)
intertwines the two twisted adjoints. Both maps thus factor through \(A\).

## Finding local representatives

Choose the smooth quotient \(q:H\to H/A\) using
`smoothSubgroupQuotientExistence`. Its fibres are geometrically connected.
Indeed, pulling it back along itself gives the projection \(H\times A\to H\)
by `QuotientCell.multiplication_isPullback`, and geometric connectedness
descends through the surjection \(q\).

The map \(g\mapsto q(j(g)^{-1})\) is constant on left \(I\)-cosets. Inversion
here converts left cosets to the right cosets in the quotient theorem.
`descend_quotient` uses the overlap condition on \(y\) to descend
\(q(j(y)^{-1})\) to an adelic point \(d\) of \(H/A\).

`lift_cofinite` uses the open image argument of `GeometricAdeleLifting`.
After choosing separated models, `adelicSpreadSmoothOpen` makes the image
of \(q\) on adelic points open. It contains the image of the identity.
By `exists_eventually_eq_of_open` this open set contains a point agreeing
with \(d\) outside finitely many places. Inverting an adelic lift gives
\(x\in H(\mathbb A_F)\) with \(x_v j(y)^{-1}\in A\) on the pulled-back cover
at each such finite place.

## Returning to the original group

Since \(A\) fixes \(j(p)\varphi\), left multiplication by this difference
preserves the twisted conjugate. Using the endpoint equation and cancelling
the cover gives
\[
j(\delta_v)=x_v^{-1}j(p_v)\varphi_v(x_v).
\]
`enlarged_endpoint` proves the equation on test schemes. `projected_map` and
`projected_conjugate` express it on rational points over \(F_v\).

The subgroup \(j(G)\) is normal because fppf locally conjugation by a point
of \(H\) is conjugation by its \(j(G)\) factor. This property persists after
base change. Thus conjugation by \(x_v\) restricts to an automorphism of
\(G_{F_v}\). By `adjointAt_conj` and compatibility with \(j\), this
automorphism intertwines the twisted adjoints at \(\delta_v\) and \(p_v\).
`neutral_of_normal_conj` identifies their represented fixed subgroups and
then applies `IdentityComponent.mapIso`. This proves the comparison over
the completion without requiring a representative in \(G(F_v)\).
