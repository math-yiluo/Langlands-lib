# Comparing the values at zero

`compare_zero` starts with a finite exponential sum for the twists on the
radical of the second parabolic. Its parameter map from the source space to
the target space is the inverse of restriction along the parabolic
isomorphism.

For each term of the sum, the regular expansion gives a bound beyond which
it agrees with the standard operator. Intertwining integrability gives a
second bound beyond which its integral converges absolutely. The identity on
the common Levi is a Weyl conjugation here by compatibility. For each kind of
bound, the sum of the positive parts dominates all the individual bounds,
including for a family of length zero. Take the maximum of the two bounds,
pull it back by `regular`, and enlarge it further to include the bound for
the source expansion. On that region `integral` proves the required identity
of integrals. `expansion_zero_of_integral_sum` then evaluates the continued
identity at zero.

`sum_zero` uses the same argument with identity maps and zero linear
functionals. A pointwise finite sum, up to a constant scalar, gives the
required twist identity by multiplying by the common height power. This
allows an arbitrary regular expansion of the whole sum to be compared with
separately chosen expansions of its terms.
