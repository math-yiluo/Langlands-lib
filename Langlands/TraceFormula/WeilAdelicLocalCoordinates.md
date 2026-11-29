# Completion coordinates of adelic points under Weil restriction

For a finite extension of number fields, the canonical comparison from the adelic points of the Weil restriction of `GL_n` to the upper adelic matrix group commutes with projection to each completed field. The finite and infinite projections use `finiteWeilCoefficient` and `infiniteWeilCoefficient`. Each evaluates the published completed tensor map at the given upper place.

The coefficient square follows from the pure tensor formulas for the adelic and local tensor maps and tensor product induction. The equality of the completed embeddings at the given lower place follows from the place lying above it. On group points, `AffineWeil.pointsEquiv_naturality` and naturality of affine base change commute with the coefficient projection. The matrix entries after the general linear base-change isomorphism are the corresponding regular-function values, so the coefficient square gives the two projection equalities.

At a finite place, `cyclicWeilAdelicMap_mem_localIntegral_iff` specializes the finite coordinate equality to the integral matrix subgroup. The integral tensor comparison tests both the matrix and its inverse in every upper valuation ring. This gives the same membership criterion as the product of the standard integral subgroups at the actual upper places.
