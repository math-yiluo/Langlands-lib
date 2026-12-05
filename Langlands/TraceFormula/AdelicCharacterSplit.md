# A character on a finite adelic decomposition

`map_finiteSetDecompositionFin` evaluates an adelic character as the product
of its values on the place inclusions and on the component in the away kernel.
This follows by writing the inverse of the finite-place projection using the
commuting place inclusions.

`weightedOrbitalIntegral_eq_split` applies this formula to a factorizable
test function. When the away component of the conjugate lies in the integral
subgroup, the integral coset condition writes the away conjugator as a
centralizer element times an integral element. Both factors have character
one by the given triviality assumptions. The weighted orbital integral is
therefore the ordinary orbital integral of the split function whose explicit
local factors are modified by `orbitWeight`. Scalar multipliers can be
inserted into these factors if their product is one.

The commutativity and measurability lemmas for the split centralizer supply
the hypotheses of the adelic orbital product formula. This decomposition
implements the use of unweighted unit factors at almost all places in the
term comparison of Henniart–Herb, §7.7.
