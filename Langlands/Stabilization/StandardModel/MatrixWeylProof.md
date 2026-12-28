# The Weyl group on the character lattice of a matrix torus

`matrixWeyl` proves `MatrixWeylStatement`. Its two premises are the
closed matrix realization and the comparison of Lie roots with matrix
tangent roots. For the torus of a `BasedTorus`, connectedness lets us
apply maximality inside the whole matrix group. In the realization the
torus is therefore split maximal. We apply `rootDatumExistenceIndependent`
and `Langlands.GroupScheme.weylGroup` to it. These provide a reduced datum,
the image of the normalizer on its character lattice and the kernel of
that action.

The file `MatrixWeylTransport` transfers this datum to the chart and
identifies its pairing with the dot product. The root comparison identifies
the transported roots with `IsRoot`. The chamber argument of `positive`
then chooses a base for precisely the prescribed positive roots.

The action on matrix normalizer elements is obtained as follows.

* `normalizer_equiv` inverts the representation on normalizer points.
  The range hypothesis and the equivalence of the normalizer tests give
  surjectivity, and closed immersion gives injectivity.
* `action_eval` evaluates a transformed character. If the matrix element
  is $g$ and $g c(z')=c(z)g$, its inverse conjugation takes $c(z)$ to
  $c(z')$. The equation `IsNormalizingPoint.conj_comp` proves this on
  scheme points after composing with the torus inclusion. We cancel the
  representation and the inclusion, then apply compatibility of evaluation
  with character restriction. This fixes the inverse in the action.
* Conjugation of the lattice action by the coordinate change is injective.
  Its kernel on the normalizer therefore corresponds to the centralizer.
  By `maximalTorusCentralizer` this is the torus itself. `mem_torus` checks
  the identification on points using surjectivity of both coordinate maps.
* The normalizer equivalence is onto, so the image is the transported
  Weyl image. `map_weyl` identifies it with the full reflection group.
