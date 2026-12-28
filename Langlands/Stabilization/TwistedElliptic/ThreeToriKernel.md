# A cochain presentation of the degree-one kernel

For a number field $F$ and a complex $D=[A\to B\to C]$ of tori in degrees
$-2,-1,0$, `ThreeToriKernelFinitenessStatement` asserts that `D.KerOne` is
finite. The statement uses the cochain model below for the kernel of the map
from global degree-one hypercohomology to adelic hypercohomology. Its source is
J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*
(2001), Lemme 2.5, p. 415, specialized to degree one and three tori. This
module proves the comparison with the adelic cokernel used on p. 527 of
Labesse, *Stable twisted trace formula: elliptic terms* (2004). The arithmetic
finiteness assertion is a separate premise.

## The connecting map

Use the adelic and adelic-class coefficient systems of `AdelicCohomology`.
For $\Gamma=\operatorname{Gal}(\bar F/F)$ a degree-zero cochain consists of
locally constant functions $d$ on $\Gamma^2$ and $w$ on $\Gamma$, and a
point $v$ of the last coefficient group. `CoeffComplex.differential` forms
three functions by dividing the left sides of the cycle equations of
`TotalZero` by the right sides. In particular the middle component is
$\sigma(w_\tau)w_\sigma/(f(d_{\sigma,\tau})w_{\sigma\tau})$.
`mem_cycles_iff` checks all three signs against the cycle predicate.

`D.lifts` consists of adelic cochains whose projections are cycles.
Equivalently their differential is diagonal, since the coefficient
projection commutes with the action and both arrows of the complex.
`D.diagonalCochains` is the subgroup of cochains projecting to one.
The map `D.connecting` takes the differential modulo differentials of
these diagonal cochains. `D.KerOne` is its image. This presents the
locally trivial classes by their adelic primitives. In the usual complex,
a global degree-one cocycle killed by the adelic map has such a primitive
by the definition of a boundary. Conversely, a diagonal differential is
a global cocycle by the complex identity, and changing it by a diagonal
boundary preserves its class. The ambient group of degree-one functions
in Lean need not impose cocycle or continuity conditions on arbitrary
functions, since only the image of the indicated cochains enters the
statement.

## The cokernel computation

`cokernelMap` sends a lift to the class of its projection modulo the image
of adelic cohomology. It is onto. Choose a cycle representing a given class,
then lift each of the first two components with a set-theoretic section of
the corresponding coefficient projection. Postcomposition preserves local
constancy. The last component needs just one preimage.

The two homomorphisms on `D.lifts` have the same kernel. If the connecting
class vanishes, divide the lift by a diagonal cochain with the same
differential. This gives an adelic cycle with exactly the required
projection. Conversely, whenever there is such a cycle, dividing the lift
by it gives the diagonal correction. This is `connecting_eq_one_iff`.
To pass from equality of projected classes to equality of projected
cycles, lift the degree-minus-one cochain giving their boundary difference
and multiply the adelic cycle by its boundary (`lift_boundary`). The
first isomorphism theorem now gives `D.cokernelEquivKerOne`.

In particular two lifts with identical differential give classes whose
ratio comes from adelic cohomology. For a resolution `R`, composing the
cokernel equivalence with `separation_iff_finite` from `SpecialSeparation`
gives `R.separation_iff_finite_kerOne`. This identifies the remaining
finiteness premise for the character argument in V.3.1.
