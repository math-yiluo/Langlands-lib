# Lifting orbit weights through an incident flag

For any regular twisted class and incident rational flag of type $I$,
`flagShift` lifts each vector of orbit weights outside $I$ to the
norm-one twisted centralizer. The lift carries addition to multiplication.
`flagLinear_log_shift` shows that its normalized logarithm is a right
inverse to the linear map on centralizer parameters for the chosen flag.
In particular `flagLinear_surjective` holds in arbitrary twisted rank.

This internal construction combines the fixed translations on relative
split components with the rational transport to a standard Levi. If $t$
is the flag representative and $a$ the positive fixed translation, the
lift is $t^{-1} a t$. The relative positive subgroup imposes the ambient
norm-one condition, and $t$ is rational. The transported class element
lies in the rational Levi and commutes with $a$. Since the twist fixes
$a$, the lift belongs to the twisted centralizer.

The projected height translation identity for this flag and the height
formula for the fixed translation compute the same change of height.
Cancelling the common height gives the prescribed orbit weights. Applying
`flagLinear_log` yields the right inverse identity on parameters.
