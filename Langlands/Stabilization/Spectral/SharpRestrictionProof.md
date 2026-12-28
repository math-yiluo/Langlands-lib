# Transporting the average of the compact unit

`sharpRestriction` proves `SharpRestrictionStatement`. It gives the
restriction of scalars step in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, X.6.2(ii), p. 1223, for the presentations
described in III.6.2, pp. 379–382.

Two sharp points give the same quotient element just when their ratio
comes from a rational point. The two point isomorphisms preserve this
condition in both directions. Taking representatives therefore gives a
bijection on the finite quotients. Transport of the characteristic
function follows by evaluating on the corresponding rational points.
To intertwine the actions, take a test representing the invariant class
and compare the two pullbacks pointwise. The existence of the conjugate
from `sharpPoints`, compatibility with conjugation and injectivity of
the test realization identify these pullbacks.

Now transport the representatives along the bijection, reindex the
sum and use equality of the two cardinalities to preserve normalization.
Independence of representatives in `sharpProjection` gives the formula
for any representatives on the split side.

Finally choose a root of the split group. The root datum supplies a
normalizing element acting by the root reflection. In a torus inner
automorphisms are trivial, so uniqueness of the normalizer action
would make the reflection trivial. Applying the coroot to the root and
its reflection would then give \(2=-2\) in the integers. Thus the split
group is nontoral. The transported projected unit has zero elliptic
coordinates by `sharpTwisted`, which kills every linear form in the
stated factorization.
