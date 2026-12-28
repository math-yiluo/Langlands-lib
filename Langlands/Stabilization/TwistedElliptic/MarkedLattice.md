# Comparing fixed cocharacter lattices

The frame in `MarkedFrame` acts on the full tori and their coinvariants.
Here it induces a linear equivalence between cocharacters of the two fixed
tori in the simply connected covers.

For a geometric root datum of the full torus, the image on cocharacters
of the covering map $r$ equals the integral span of the coroots. The proof
uses `corootImage_eq_corootSpan` for the choice defined by the resolution
and the comparison `scIsoC` with its covering torus. Thus the image under
$j$ followed by $r$ of any fixed cocharacter belongs to this span.

`push_injective` applies the pairing formula of `MarkedReflection` to a
cocharacter in the kernel. Each period is positive, so each root pairs to
zero with its image under $r j$. The coroot form on that image is therefore
zero by its sum formula. The zero criterion on the root span of the flipped
root datum shows that the image vanishes. Injectivity of `toTorusX` gives
the result. This argument only uses orbit periods on roots.

A frame carries the integral coroot span into the corresponding span, by
induction from the transport of pairs. The image of $r j z$ therefore lifts
to the second covering torus. This lift is fixed by the covering twist,
since the full map intertwines the twists and the covering map is injective
on cocharacters. Factoring through the fixed torus defines `Frame.move`.
The norm square gives `move_push`, saying that projecting after this move
is the same as applying the quotient isomorphism after projection. By
injectivity of the projection the reverse frame gives an inverse, and
addition and integral scalar multiplication are preserved. `Frame.linear`
packages the resulting equivalence.
