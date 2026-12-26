# Identity components of the stable and full twisted centralizers

Let \(G\) be a connected reductive group over a field \(F\) of characteristic
zero, \(\theta\) an automorphism of \(G\), and \(p\in G(F)\). Write \(C\)
for the fixed group of \(\operatorname{Int}(p)\circ\theta\) and \(I\) for
`Centralizer.stable hG θ p`, the schematic image of multiplication
\((C\cap Z(G))\times C^\circ\to C\).

`StableIdentityIsoStatement` asserts the existence of an isomorphism
\(e:I^\circ\xrightarrow{\sim} C^\circ\) whose composite with the inclusion
of \(C^\circ\) in \(G\) is the inclusion of \(I^\circ\) in \(G\).
This compatibility lets one compare subgroups of the two components inside
the same ambient group, for example when taking centralizers of tori.

This is a consequence of the inclusions \(C^\circ\subseteq I\subseteq C\)
in `StableCentralizerStatement` and the universal property of the identity
component. It uses the schematic image construction for all \(p\), without
a quasi-semisimplicity assumption.
