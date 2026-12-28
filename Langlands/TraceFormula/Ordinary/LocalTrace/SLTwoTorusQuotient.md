# Continuity of weights on pairs of orbital classes

Let $G=\mathrm{SL}_2(F)$ over an ultrametric normed field, $M$ its diagonal
torus and $K$ the integral subgroup. The convention in `SLTwoVolumeWeight`
is to integrate over two copies of $G/M$, inverting representatives to
obtain elements of $M\backslash G$. Here `orbitalWeight w` evaluates a real
weight $w$ at those two inverses.

`continuous_orbitalWeight` assumes invariance of $w$ under independent
left multiplications by $M$ and independent right multiplications by $K$.
On $G^2$ the latter make $w$ locally constant because $K$ is open, by
`truncationSet_zero` and `isClopen_truncationSet`. The product of the two
quotient maps is an open quotient map. Pulling `orbitalWeight w` back by
it gives $w(x^{-1},y^{-1})$ by left invariance, hence a continuous function.
This argument is independent of any continuity or measurability of the
representative selection.

The applications concern the comparison in `SLTwoTorusError`.

* For the volume weight with height measure $\ell^{-1}\,ds$, $\ell>0$,
  `height_difference_diagonal` proves left invariance of each difference
  of heights. The two row norms scale by reciprocal factors. Right invariance
  follows from `rowNorm_mul`.
* For the real mass of `torusWindow` at any real cutoff parameter, assume
  a left invariant measure on the Borel diagonal torus. Replacing $x,y$ by
  $ax,by$ with $a,b\in M$ replaces the window by its preimage under
  $t\mapsto a^{-1}bt$ because $M$ is abelian. Right multiplication by
  integral matrices preserves the window itself by the invariance of
  `cartanRadius` on both sides.
* `continuous_orbitalError` combines the two continuous weights by the
  affine formula for the error at each lattice parameter.
