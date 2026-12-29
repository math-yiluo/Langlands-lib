# The three-term torus resolution

Let \(I\) be the stable centralizer of the rational quasi-semisimple point
\(p\theta\) in the connected reductive group \(G\) over a field of
characteristic zero. The construction follows Labesse, *Stable twisted
trace formula, elliptic terms* (2004), IV.1, pp. 509–510.

The proof applies `torusResolution_of_steps`. The comparison over \(G\)
in `Centralizer.exists_stableIdentityIso` identifies \(I^\circ\) with
the identity component of the full fixed group. Thus
`stableIdentityReductive` transfers connected reductivity
to \(I^\circ\). This gives access to the simply connected covers of
the derived groups of both \(I^\circ\) and \(G\). The theorem
`derivedCoverLift` lifts the map \(I^\circ\to G\) to these covers.

Choose a maximal torus \(S_{\mathrm{sc}}\) upstairs on the \(I^\circ\)
side. Let \(S\) be the centralizer of its image in \(I\). The theorem
`stableToralCentralizer` supplies closed representability of \(S\) and a
maximal torus \(T=C_G(S)\) containing \(S\) and preserved by
\(\operatorname{Int}(p)\circ\theta\). By `derivedCoverMaximalTorusComap`,
the inverse image of \(T\) upstairs on the \(G\) side is a maximal
torus \(T_{\mathrm{sc}}\). The lifted map carries \(S_{\mathrm{sc}}\)
into this inverse image because its image downstairs lies in \(S\).

Applying `torusClosedQuotient` to the pullback of \(S\) along \(T\to G\)
gives the quotient torus \(V=T/S\). The resulting maps
\[
S_{\mathrm{sc}}\longrightarrow T_{\mathrm{sc}}
  \longrightarrow V
\]
form a complex on every test scheme. Indeed, the second map factors
through \(T\) and the first torus maps into the kernel of \(T\to V\).

For **every** resolution, `TorusResolution.geometricExact` applies to
its fppf quotient \(T\to V\). Surjectivity and local finite presentation
give lifts of points over each algebraically closed extension \(K/F\).
The kernel identity says that \(x\in T(K)\) maps to \(1\) precisely when
its image in \(G(K)\) belongs to \(S(K)\). Thus
\(1\to S(K)\to T(K)\to V(K)\to 1\) is exact.
