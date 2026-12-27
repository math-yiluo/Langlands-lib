# Adelic factorization in a connected enlargement

`enlargementAdelicFactorization_of_centralProduct` derives the two factorizations
in `EnlargementAdelicFactorizationStatement` from `WideCentralProductCoverTorusStatement`.
These are the ambient and stable factorizations used in the transporter construction
of Labesse, *Stable twisted trace formula: elliptic terms*, IV.2.

The stable model contains the twisted centre. To prove the reverse inclusion for its
intersection with the ordinary centre, `StableModel.center_inf_range` uses a closed
representative of the twisted centre and checks the inclusion after faithfully flat
base change to the algebraic closure. There the defining equality for the geometric
stable model identifies its intersection with the centre by `Centralizer.center_inf_stable`.

This identifies the two descriptions of the overlap in `Enlargement` and `AdelicPair`.
The map `Enlargement.toAdelicPair` keeps the groups, inclusions and torus data unchanged.
The proof then applies `AdelicPair.ambient_decomposition` to the ambient point and
`AdelicPair.stable_decomposition` to the image of the stable point. The latter uses
`AdelicPair.stable_torus_maximal` for the intersection torus.

Finally `enlargementAdelicFactorization` supplies the central product theorem
`wideCentralProductCoverTorus`, obtaining both decompositions unconditionally.
