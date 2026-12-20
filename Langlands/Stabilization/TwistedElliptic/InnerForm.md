# The quasi-split inner form of a twisted space

This module states the rational-chart case of Labesse, *Stable twisted
trace formula: elliptic terms* (2004), §III.2, pp. 498–499, Lemmas III.2.1
and III.2.2. It uses the twisted actions from §I.3, pp. 479–481.

Let \(G\) be connected reductive over a field \(F\) of characteristic zero.
A rational origin in the twisted space gives the chart \(G\theta\).
Write \(\Gamma=\operatorname{Gal}(\bar F/F)\). `overClosure` takes the
scheme base change, and `geomEquiv` identifies its rational points over
\(\bar F\) with the coefficient points on which \(\Gamma\) acts.
`geomChart` uses `TwistedSpace.ofAut` with left multiplication and right
action \(p\cdot g=p\theta(g)\).

`QuasiSplitChart` describes \(L^*=G^*\rtimes\theta^*\), the twisted
coset with its two actions. Here `IsQuasiSplit` requires a connected
reductive group with a geometric Borel defined over \(F\).
`GaloisCompatiblePinningData` specifies a descended torus, the action
on the simple roots and compatible pinning vectors and root maps over
\(\bar F\). The base change of \(\theta^*\) must underlie an isomorphism
of this pinning to itself. This permits a permutation of the simple roots.

`TwistedInnerForm` includes an isomorphism of geometric group schemes
\(\psi:G_{\bar F}\to G^*_{\bar F}\) and \(r\in G^*(\bar F)\), the
coordinate of the image of the chosen origin. The compatibility equation
is

\[
  \psi\circ\theta=\operatorname{Int}(r)\circ\theta^*\circ\psi .
\]

Thus the twisted-space isomorphism has coordinate \(\phi(p)=\psi(p)r\).
The cochains \(u:\Gamma\to G^*(\bar F)\) and
\(z:\Gamma\to Z(G^*)(\bar F)\) are locally constant. For
\(\partial u_{\sigma,\tau}=u_\sigma\sigma(u_\tau)u_{\sigma\tau}^{-1}\)
the equations require \(\xi=\partial u\) to be central and
\(\partial z=\xi\theta^*(\xi)^{-1}\). Centrality here is tested in the
scheme centre. In twisted-space notation, descent reads

\[
\begin{aligned}
\psi(\sigma g)&=u_\sigma\sigma(\psi(g))u_\sigma^{-1},\\
\phi(\sigma\delta)&=z_\sigma^{-1}u_\sigma\sigma(\phi(\delta))u_\sigma^{-1}.
\end{aligned}
\]

The last multiplication in the second line is the twisted right action.
These equations use the \(G^*\)-valued lift of the inner cochain from
III.2.1. They do not require it to be a cocycle in \(G^*\).

`TwistedInnerFormStatement` asserts existence of such a quasi-split chart
and inner form. It also asserts that every such \(\phi\) is bijective on
geometric points and intertwines both actions via \(\psi\). Finally, for
any geometric \(\delta\) and \(x\in G^*(\bar F)\), set
\(\delta^*=x\phi(\delta)x^{-1}\) and \(a_\sigma=xu_\sigma\sigma(x)^{-1}\).
The coordinate of \(\delta\) comes from \(G(F)\) if and only if

\[
  \sigma(\delta^*)=z_\sigma a_\sigma^{-1}\delta^*a_\sigma
  \qquad(\sigma\in\Gamma).
\]

This is `Descent` applied to `translate` and `translatedCochain`. The
order of the two factors around \(\delta^*\) follows the right
conjugation convention of `TwistedSpace.conj`.
