# Comparison for a pair of tori at a splitting level

Let \(f:S\to T\) be a morphism of tori over a number field \(F\). Fix a
finite Galois extension \(E/F\) splitting both tori and a representative
of the arithmetic fundamental class. Write \(N\) for the finite group
norm and \([x]\) for the class of a cocharacter in coinvariants.

* `compare_injective` proves injectivity of `AtLevel.compare` on the
  quotient of pairs \((s,x)\) with \(s\) invariant and \(f_*s=Nx\).
* `mem_range_of_project` shows that an adelic pair class comes from this
  quotient whenever its projection to degree two of \(S\) comes from an
  invariant cocharacter at this level.
* By `compare_exhaust`, each adelic pair class is in the image for
  every sufficiently large splitting level and every representative of
  the arithmetic class there. The level bound can vary with the class.

## Proof

The argument compares the exact sequence in `TorusClassSequence` with
the norm and augmentation relations of `PairTateRelations`.
`normZeroClass` applies the torus Tate isomorphism to the transport of
\([x]\) for \(Nx=0\). It represents every degree-one torus class at the
chosen level by `levelDuality_witness` and bijectivity of transport and
`tate`. Equality of its values implies equality in coinvariants.
Naturality follows from `tate_natural` and compatibility of cocharacter
extension with postcomposition.

If the class of \((s,x)\) vanishes, its projection vanishes. By
`twoClass_eq_one_iff` we have \(s=Nu\). Subtract the norm pair
\((Nu,f_*u)\). The remaining class is the edge of the norm-zero class
of \(x-f_*u\) by `total_zero_left`. By `edge_ker` and the preceding
naturality, there exists \(y\) of norm zero with
\([x-f_*u]=[f_*y]\). Thus \(y+u\) witnesses the defining relation.

Conversely, let the projection of an adelic class \(z\) be represented
by \(s\). Its image in degree two of \(T\) vanishes by `singleMap_ker`.
Using `singleMap_twoClass` and `twoClass_eq_one_iff` gives \(f_*s=Nx\).
Dividing \(z\) by the class of \((s,x)\) leaves an element of the edge
image by `project_ker`. Every edge class comes from a pair with first
coordinate zero. Applying `twoClass_exhaust` to the projection now gives
the asserted exhaustion.
