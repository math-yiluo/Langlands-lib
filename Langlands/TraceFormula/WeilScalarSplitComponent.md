# The scalar split component of the Weil restriction of `GL_n`

`WeilScalarSplitComponentStatement` concerns the actual Weil restriction
`W = Res_{L/K}(GL_{r+1,L})` for a finite separable field extension `L/K` and
`r : ℕ`. The torus `weilScalarTorus` sends `𝔾_m` over `K` into `W` by the scalar
matrix morphism followed by the unit of affine Weil restriction. The statement
gives connected reductivity of `W`, identifies this scalar torus as a split
component, and gives injectivity and finite-index image of restriction on
rational characters. Every `K`-automorphism of `L` fixes the torus morphism.

The proof uses the counit on coefficient points `L ⊗[K] B → B` over each
`L`-algebra `B`. Starting with a ground-field homomorphism into `W`, this
produces a homomorphism after scalar extension. The multiplication map
recovers the original tensor-valued points on the test `L ⊗[K] A` for each
`K`-algebra `A`. This proves injectivity of the construction on morphisms.
Applying it to a homomorphism followed by the Weil unit gives the base change
of that homomorphism.

For any central split torus in `W`, the resulting upper-field homomorphism is
central by surjectivity on points along `L ⊗[K] B → B`. Over `L` it factors
through the scalar torus of `GL_{r+1}`. The character of a split torus descends
by invariance of its character lattice under extension of the field. The
counit identities give the factorization through the original ground-field
scalar torus. The latter is closed by the scalar embedding and the closed
Weil unit, and its centrality follows on tensor-valued points. Cancellation
of monomorphisms then proves the split-component property.

The remaining assertions use connected reductivity under field extension and
Weil restriction, and the injectivity and finite-index theorems for character
restriction to a split component. Coefficient conjugation fixes scalar
extension on each affine test. The construction supplies the central torus
used with the adelic base-change trace comparison.
