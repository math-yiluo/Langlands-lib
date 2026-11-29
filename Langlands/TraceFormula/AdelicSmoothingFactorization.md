# Local factors of an adelic smoothing weight

`adelicSmoothingFactorization` proves `AdelicSmoothingFactorizationStatement`.
Start with an affine group scheme locally of finite type over a number
field. Coordinates at every archimedean place identify its local points
with a locally compact second-countable Hausdorff topological group with
its Borel structure. The product of the local Haar measures is the
pushforward of the chosen infinite adelic Haar measure. The tensor of
continuous compactly supported local functions is continuous and compactly
supported on the infinite adelic group.

The statement uses a finite set of places containing all archimedean places.
It assumes the finite test is a tensor over the finite places in this set,
extended by subgroup indicators at the other finite places. The resulting
adelic smoothing weight has `IsAdelicFactorization` with the local convolution
powers at the archimedean places and the original factors and indicators at the
finite places.

The proof combines `InfiniteAdelicGroupPoints.completions` with the local
coordinate isomorphisms. The support of the archimedean tensor lies in the
product of its compact coordinate supports. `finiteProductSmoothingPowers`
computes the infinite convolution power in those coordinates. Splitting the
product over the chosen places into its infinite and finite parts then gives
the factorization. Since all infinite places belong to this set, the outside
subgroup condition reduces to the given finite one.

This calculation retains the local factors in the tensor tests of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula*, Chapter 1, §4, printed pp. 43–44.
