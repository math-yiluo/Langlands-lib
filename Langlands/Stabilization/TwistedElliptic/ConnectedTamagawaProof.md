# The cohomological covolume of a connected reductive group

`connectedTamagawa` proves `ConnectedTamagawaStatement` for a connected
reductive group \(G\) over a number field \(F\) in any universe. It gives
the connected case of the characterization in J.-P. Labesse, *Nombres de
Tamagawa des groupes réductifs quasi-connexes* (2001), Corollary 3.6,
p. 425, with the covolume normalization of §1.2, pp. 409–411.

The proof applies `connectedTamagawaReduction` to three results.

1. `connectedShaFiniteness` proves finiteness of `ShaOne G`, the localization
   kernel \(\ker^1(F,G)\). It embeds this set in the Hasse kernel and obtains
   finiteness of the latter by lifting through a central extension whose
   source has simply connected derived group.
2. `identityResolution` gives a torus resolution \(R\) of the identity of
   \(G\). It uses the same derived cover on both sides, transported along
   the identification of \(G\) with its identity component.
3. `ambientClassOrder` gives finiteness of `R.AmbientClassH1` and equality
   of its order for any two such resolutions. It specializes ambient
   finiteness to the identity and compares the two class groups using
   the identity isomorphism of \(G\).

Consequently the real number
\[
  t = \frac{\#H^1_{\mathrm{ab}}(\mathbb A_F/F,G)}
           {\#\ker^1(F,G)}
\]
is independent of \(R\), where the numerator is computed by `R.AmbientClassH1`.
The group identity and the neutral cocycle make both finite cardinalities
positive. The reduction uses `connected_existsUnique_isCovolume` to obtain
a unique Haar measure with normalized covolume \(t\). Any other witness to
`IsConnectedTamagawa` may use a different resolution, but the order equality
forces its covolume to be \(t\) as well. Thus the same uniqueness applies.
