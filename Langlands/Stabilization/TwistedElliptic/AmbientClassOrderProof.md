# Order of the ambient abelianized class group

`ambientClassOrder` proves `AmbientClassOrderStatement`, the ambient class
order input to the connected Tamagawa characterization in
`ConnectedTamagawaSteps`. For a connected reductive group $G$ over a number
field $F$, let $R$ resolve the identity of $G$. The group in question is
$H^1_{\mathrm{ab}}(\mathbb A_F/F,G)$ in the model given by degree zero of
`R.shiftedAmbient`.

Connected reductivity supplies smoothness and affineness for the source of
the identity. Apply `ambientClassFinite` with this map to get finiteness for
$R$. For any other resolution $S$ of the identity, use
`TorusResolution.ambientClass_card_of_iso` with the identity isomorphism of
$G$. That comparison uses an isomorphism on cohomology obtained from
geometric torus isomorphisms and a locally constant Galois homotopy, so it
requires no agreement between the maximal tori chosen by $R$ and $S$.
