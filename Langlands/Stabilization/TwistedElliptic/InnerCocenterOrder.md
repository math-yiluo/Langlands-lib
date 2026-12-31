# The Hasse kernel order for connected reductive groups

`shaOrder_of_connectedReductive` proves `HasShaOrder` for every connected
reductive group $G$ over a number field $F$. In the notation of `ShaOrder`,
this is the equality of the cardinality of `ShaOne G`, the locally trivial
Galois cohomology classes of $G$, with the cardinality of
`Singular.DualCentreSha hG`, the localization kernel for the dual centre.
When the derived group is simply connected, `cocenterHasseEquiv` also
identifies the Hasse kernel of $G$ with that of its cocenter. Its forward
map is induced by the supplied projection.

## Passage to the quasi-split model

For the case of simply connected derived group, take a cocenter projection
$q:G\to C$ and a quasi-split inner form $H$ given by
`quasiSplitInnerFormExistence`. `simplyConnectedDerived_model` compares the
derived subgroups over the extension in the inner form data and reflects
simple connectedness back to $F$.

`nonempty_innerCocenterTransport` gives $r:H\to C$ agreeing with $q$ under
the local isomorphism. `isQuotient_model` proves that this is a cocenter
projection. Smoothness of $q$ follows from smoothness of the derived
subgroup. Smoothness and surjectivity of $r$ follow by faithfully flat
descent. To identify the kernel, first regard $r$ as the fppf quotient by
its own kernel. Over the extension, the kernel is the inverse image of the
derived subgroup under the local isomorphism. Formation of the derived
subgroup commutes with the field extension and with isomorphisms.
Equality of these represented subgroup functors descends along the cover.

## Lifting and the order equality

Take an everywhere locally trivial cocycle of $C$. By
`nonempty_realCentralLift` it lifts, up to cohomology, along a central map
$Z\to H$ to a cocycle of $Z$ trivial at all real places. Apply
`InnerCocenterTransport.exists_compatible` to obtain a map $Z\to G$ with
the same composite to $C$. The image cocycle in $G$ is still trivial at
all real places. This proves the lifting condition of
`shaOrder_iff_real_cocenter_lift`, giving the order equality in the case of
simply connected derived group.

For general $G$ choose a z-extension and apply `shaOrder_iff_zExtension`.
Finally `hasse_injective_cocenter` and `shaOrder_iff_surjective_cocenter`
give the asserted equivalence for simply connected derived group. The
order equality concerns cardinalities and supplies no canonical duality
pairing with the dual centre kernel.
