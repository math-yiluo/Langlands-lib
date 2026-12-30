# Lifting geometric conjugation of ambient tori

`ambientPairLift` proves `AmbientPairLiftStatement`.

For two resolutions with the same ambient group $G$, suppose the
isomorphism $b:T\to T'$ over the algebraic closure is conjugation by
$g\in G(\bar F)$ after including the tori in $G$. `AmbientPair.exists_lift`
constructs a `PairLift` for the differentials $r:T_{sc}\to T$ and
$r':T'_{sc}\to T'$ with second map $b$. This provides the ambient
comparison in the argument for Labesse IV.1.3.

## Covering torus

The lemma `commutator` applies the normalized commutator lift of
`GeometricCommutatorLift` to a constant element of $G$ and a torus map
into $G$, both over $\bar F$. Multiply the result by an existing morphism
from the source torus to the covering group. If the projection is a given
torus morphism into $T'$, the product factors through $T'_{sc}$ by the
preimage condition of the resolution. In `lift_pointed`, the unit
identity and rigidity of pointed morphisms of tori make this factor a
group homomorphism. The equality of the projected maps is checked on
geometric points using reducedness of the source torus.

To lift $br$, first identify the two simply connected covers over $G$ and
use this identification on the source covering torus. Multiplying the
result by the lifted commutator of $g$ with $r(x)$ gives the desired
projection. The lift of the inverse conjugation supplies an inverse. Each
composite agrees with the identity after projection, so equality follows
from divisibility of geometric points and bounded exponent of the kernel.

## Correction

The conjugate ${}^\sigma b$ acts by conjugation by $\sigma g$. Thus
${}^\sigma b(y)/b(y)$ becomes the commutator of $(\sigma g)g^{-1}$ with
$b(y)$ in $G$. Apply the same commutator construction with trivial
additional morphism to obtain $Z_\sigma$. Substitution of $y=\sigma x$
gives the Galois defect identity of `PairLift`. The lift is unique by the
same divisibility argument, so it is constant where $\sigma g$ is constant.
This proves the required local constancy.
