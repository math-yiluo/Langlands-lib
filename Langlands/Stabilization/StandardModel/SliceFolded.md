# Regularity after restriction

`RegularSlice.toFixed` maps each index in the slice enumeration to the connected Weyl group of the ambient group. The image commutes with the twist, since conjugating the representative of the component changes it by a torus element. The condition `Lifts` asks for realization of each such commuting Weyl element in the normalizer in the neutral centralizer.

Restriction intertwines the two character actions, as evaluation on conjugated points shows. Thus a nonzero invariant character fixed by the ambient element gives a nonzero fixed slice character. Conversely the cyclic norm lift from `SliceRank` of a fixed slice character is invariant, and it is fixed by the ambient element by injectivity of restriction on invariant characters. Restricting back gives a positive multiple of the original character. This proves equivalence with the determinant test on the slice.

Under `Lifts`, left translation by a lift permutes the indices above the corresponding left translation on the commuting Weyl group. Double counting pairs of an index and a Weyl element therefore gives the same regular proportion. A lift of the image of an index acts on the slice by its matrix. Applying the connected sign computation in the neutral centralizer, with `SliceNormalizer.centralBase` as chart, gives the sign prescribed by the slice rank.
