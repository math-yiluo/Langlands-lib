# Neutralization at almost all finite places

`good_solution` constructs a locally constant cochain in the geometric adelic torus for a locally constant toral two-cocycle. Its neutralization identity holds at all conjugate projections over a cofinite set of finite places.

Use `Approximation.cochain_level` to descend both variables and values of the cocycle to a finite Galois level chosen large enough to split the torus. The enlargement uses the field range of an embedding of a splitting extension, as in `AdelicTorusDescent`. Evaluation at the identity and the action formula give the two-cocycle identity relating different projections of the descended values.

By finiteness there is a common cofinite set on which the level is unramified and every projected value is integral. On this set `unramified_two` supplies a primitive with the required sign on the local Galois group. `extendNeutralization` with trivial automorphisms supplies all conjugate projections, preserving integrality and giving equivariance. Use identity values elsewhere and interpolate each cochain value by `proj_glue`. Inflating the result gives local constancy and the asserted equalities at the absolute level.
