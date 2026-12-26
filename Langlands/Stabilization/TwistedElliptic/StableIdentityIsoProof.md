# Comparing the two neutral components

Write \(C\) for the full twisted centralizer, \(I\) for the stable
centralizer, and \(G\) for the ambient group. The proof of
`Centralizer.exists_stableIdentityIso` constructs both directions of
\(I^\circ \simeq C^\circ\) over \(G\).

The schematic image defining \(I\) has a canonical inclusion into \(C\).
Applying `IdentityComponent.map` gives \(a:I^\circ\to C^\circ\).
Its composite into \(G\) is the inclusion of \(I^\circ\) by the definition
of `stableι`.

For the other direction, `stableCentralizer` gives the closed immersion
\(I\to G\), which therefore represents its range. By
`Centralizer.neutral_le_stable`, the image of \(C^\circ\to G\) lies in
that range. `liftOfLE` gives a map \(C^\circ\to I\) over \(G\).
Connectedness of \(C^\circ\) lets `IdentityComponent.factor` factor this
map through \(I^\circ\), giving \(b:C^\circ\to I^\circ\).

Both composites agree with the respective identities after inclusion
into \(G\). Cancelling the monomorphisms into \(G\) and then the
identity-component inclusions proves that \(a\) and \(b\) are inverse.

Finally, `stableIdentityReductive_of_neutral` takes
`NeutralReductiveStatement` as a hypothesis. For quasi-semisimple
\(p\theta\) this supplies connected reductivity of \(C^\circ\), and
`IsConnectedReductive.of_iso` transports it along the isomorphism to
\(I^\circ\).
