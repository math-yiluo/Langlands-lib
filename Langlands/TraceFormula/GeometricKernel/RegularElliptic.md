# Ellipticity of a regular class and its full orbital integral

Let $s$ be a strongly regular twisted rational point. Fix truncation data
and a based action which fixes the pair and transports the root data.
Ellipticity here means that the regular class is disjoint from every
proper standard twisted parabolic. The criteria and integral below follow
internally from regular Levi conjugation, flag translation and the two
orbital formulas on the norm-one and full adelic groups.

## The criterion

`regular_elliptic_iff_no_wall` characterizes ellipticity by the absence of
Levi walls. A wall supplies a class representative in a proper Levi and
therefore in the corresponding parabolic. Conversely, if a regular class
meets a proper parabolic, `existsUnique_regularLeviConjugator` supplies a
rational radical conjugation into its Levi. Twisted conjugation preserves
the class, and any simple root orbit outside the Levi gives a wall.

By `nonempty_leviWall_iff`, this is equivalent to the relative logarithm
space of the centralizer being zero, for any centralizer model. When the
simple relative roots have a single orbit, it is also equivalent to the
absence of rational minimal Levi classes above the regular class.

## The unweighted integral

Write $d$ for the adelic image of $s$ and $B$ for its twisted centralizer
in the full adelic group $A$. The function `regularOrbitFunction` is zero
if the character $\omega$ is nontrivial on $B$. Otherwise its value on
$Bx$ is
$$
\omega(x) f_{\rm fix}(x^{-1}d\theta(x)),
$$
where `fixedAverage` averages over the fixed positive centre. The proof
of `regularOrbitFunction_mk` shows independence of the representative.
`regularOrbitIntegral` integrates this function against the compatible
`fullOrbitMeasure` on $B\backslash A$ and multiplies by `jacobian θ`.

Assume `SplitRegular θ` and take a continuous circle character trivial on
the rational subgroup and on the canonical positive centre. For an
elliptic regular class, `integrated_regularElliptic` proves absolute
convergence for every test in `tests F G` and identifies the integrated
class at every truncation parameter with this integral multiplied by the
volume of the rational quotient of the norm-one centralizer.

Indeed, the alternating flag sum equals one at every parameter and every
argument. The proper types have no classes, while the full type has one
class with cutoff one. Integrating the trivial-character weight first
over the rational quotient gives its total volume. By the decomposition
`centralizerFlagWeight_eq`, the same volume is the product of the kernel
covolume and the height weight. It is finite by `regular_elliptic_term`
and positive by measure compatibility. Thus absolute convergence of the
weighted full integral at one deep parameter implies absolute convergence
of the unweighted integral. The norm-one elliptic formula gives constancy
in the truncation parameter, extending the equality to all parameters.
