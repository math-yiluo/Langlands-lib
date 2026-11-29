# Local matrix inclusions under adelic Weil restriction

The adelic Weil equivalence takes an element inserted at a finite base place to an upper adelic matrix with the given finite coordinates above that place and identity at all other places. When the inserted element has only one nonidentity upper coordinate, the image equals the usual adelic inclusion of that actual local matrix.

`weilFiniteLocalInclusion` checks the identity by projection. Each infinite projection is one because the original point comes from a finite place. A finite projection above the base place is the specified coordinate of `finiteTensorGLCoordinates`. At all other base places the original local point is one, so every coordinate is one as well.

`cyclicWeilAdelicHomeomorph_ofPlace_unique` specializes this result to a unique extension place. `weilFiniteCoordinateInclusion` inserts any one upper completion into a multiple-place finite factor and `cyclicWeilAdelicHomeomorph_ofPlace_coordinate` gives its inclusion formula. These exact formulas transport the local actions of cuspidal presentations to the Weil-restricted adelic model.
