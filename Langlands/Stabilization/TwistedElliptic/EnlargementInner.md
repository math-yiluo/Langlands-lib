# Existence of the inner model of a connected enlargement

This module states the first assertion of `SpecialTransportStatement`
(module `Langlands.Stabilization.TwistedElliptic.SpecialTransport`) as a
result of its own.

## Setting

Labesse, *Stable twisted trace formula*, §IV.2, pp. 513–514, enlarges the
quasi-split group \(G^*\) to a connected pair \(I_1^*\subset G_1^*\) by
adjoining a central torus. In the Library this is the structure
`Enlargement M R`: a connected reductive group `P.H` (written \(G_1^*\)),
a homomorphism `P.j : L.group ⟶ P.H` from the quasi-split group, a central
torus `P.Z` with `P.z : P.Z ⟶ P.H`, and the fppf surjectivity of the
multiplication \(Z\times G^*\to G_1^*\), \((a,g)\mapsto z(a)\,j(g)\).

A twisted inner form `D : TwistedInnerForm θ L` (Labesse §III.2) carries a
locally constant cochain \(u:\mathrm{Gal}(\overline F/F)\to G^*(\overline F)\)
whose coboundary
\(u_\sigma\,\sigma(u_\tau)\,u_{\sigma\tau}^{-1}\) is central.

`Enlargement.Inner P D` (module `SpecialTransport`) is the inner model of
\(G_1^*\) defined by the cochain \(j\circ u\): a connected reductive group
\(B\) over \(F\) with an isomorphism \(\psi_1:B_{\overline F}\to
G^*_{1,\overline F}\) such that, on geometric points,
\[
  \psi_1(\sigma(g)) = j(u_\sigma)\,\sigma(\psi_1(g))\,j(u_\sigma)^{-1}
  \qquad(\sigma\in\mathrm{Gal}(\overline F/F),\ g\in B(\overline F)).
\]
The module `SpecialTransport` uses this inner model to specify the
transport of measures to stabilizers of adelic endpoints (Labesse §V.3,
p. 526).

## Statement

`EnlargementInnerStatement` asserts that for every number field \(F\),
every twisted inner form `D` of a quasi-split chart `L` over \(F\), every
stable model `M` with torus resolution `R`, and every connected
enlargement `P : Enlargement M R`, the type `P.Inner D` is nonempty.

No hypothesis on the group \(G\) of the twisted inner form enters: the
statement concerns only \(G_1^*\), the homomorphism \(j\) and the cochain
\(u\).

## Mathematical justification

Since \(j\) maps the centre of \(G^*\) into the centralizer of \(j(G^*)\),
and \(z(Z)\) is central, the image \(j(\partial u)\) of the central
coboundary commutes with every geometric point of \(G_1^*\), which is a
product \(z(a)\,j(g)\) over the algebraically closed field. Hence
\(j\circ u\) is a cochain with central coboundary in the connected
reductive group \(G_1^*\), and Serre's twisting construction (*Galois
cohomology*, I.5.3 and III.1.3) gives the inner form \(B\). Over
\(\overline F\) the group \(B\) is isomorphic to \(G_1^*\), so it is
connected reductive.
