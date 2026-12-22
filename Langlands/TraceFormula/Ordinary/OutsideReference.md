# Transport of the Satake coefficient between chambers

The calculation of the partial normalizing factors in Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45, uses pairs of opposite weights. `Satake.reorient` transports a collection of matrix tests indexed by a reference chamber to any other reference chamber. For a root whose sign changes it takes the inverse character. `Weight.reverse` keeps the original scale because the coordinate now uses the opposite root.

Under `Satake.StarCompatible` and `Satake.Unitary`, `Products.inverse` gives the reflected products. The characterization `hasL_iff` separates the Euler polynomial from the scale. It therefore gives `HasL.reverse` with the new coordinate, and `Products.reorient` transports the whole family. The proofs establish star compatibility and finite order for the new collection from the corresponding initial assumptions.

`r_reorient` applies uniqueness for any choice of continuations in the new chamber and then the reindexing identity `Chamber.coefficient_reorient`. `change_reorient` applies the splitting formula with this new collection both outside the enlarged set of omitted places and on the finite difference of the two sets. The initial meromorphic products of finite order and the two matrix hypotheses are inputs.
