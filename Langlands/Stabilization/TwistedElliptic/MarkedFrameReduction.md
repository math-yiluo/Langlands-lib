# Constructing the index of a geometric marking

`markedFrameReduction` proves `MarkedFrameReductionStatement`. Given
`MarkedFrameStatement`, it establishes `MarkedIndexStatement` with its
assumptions on endoscopic pairs and transport. This is the step from a
geometric marking to a comparison with the prescribed character on fixed
cocharacters in the marked-torus assertion of Labesse IV.3.2.

For a fixed embedding `markedIndexOfFrame` uses the geometric clause of
`EndoscopicPairStatement`, transport, and a witness of `A.HasMarkedFrame i`.
Choose the frame, the rational identification with the prescribed torus,
and the conjugating point in the original group. `MarkedDescent` puts the
Galois discrepancy in the original endoscopic Weyl group, proves that the
new fixed torus is anisotropic, and constructs the dual point by pullback
along `Frame.move`. Apply `preTorus_properties` using `endoscopicRoots` and
`preTorus` to obtain the pre-endoscopic torus. This gives a good index by
the geometric assertion in `EndoscopicPairStatement` and the orbit and
system properties of `endoscopicRoots`. `Frame.endoPairs` identifies the
endoscopic pairs. Together with the ambient conjugation and the discrepancy
this gives `PreIndex.Related`. The same identification, combined with the
pair comparison in the frame assertion and the original realization,
identifies the pairs of the new marking.

It remains to compare the cocharacters using an actual lift. The transport
hypothesis provides a canonical transport and hence a lift. For any such
lift the map on full tori intertwines twists by the ambient conjugation
condition and injectivity of the original torus embedding. It commutes with
the covering maps and induces the frame's quotient map, as can be checked
on geometric points. The image of a fixed cocharacter in the old covering
torus is therefore fixed, by injectivity of the covering map on
cocharacters. It factors through the old fixed torus. Projecting to the
quotient shows that this factor is `Frame.move` of the given cocharacter,
by `push_injective`. This proves `MatchesFixed`, and the pullback formula
gives equality of the two character values.
