# The elliptic equation for a constant term

For a smooth adelic function, `sliceEllipticAction` applies the enveloping
algebra element $1-\sum_j Y_j^2$ on each archimedean slice. This formulation
also works for parabolic quotients. For a smooth rational function,
`sliceEllipticAction_evaluate` identifies it with evaluation of the actual
adelic action, by projecting the adelic point to its two components and
using compatibility of the action with the finite slice.

Suppose $Q\subseteq P$ are standard parabolics. If a smooth function on the
$P$ quotient has eigenvalue $s$ for this operator and its $Q$ constant term
is smooth, `sliceEllipticAction_constantTerm` gives the same eigenvalue on
that constant term. In the commutation theorem
`StandardParabolicFamily.constantTerm_envelopingAction`, the auxiliary
function representing the action is pointwise $s\varphi$. Pulling $s$
out of the unipotent integral gives the smooth slices needed to evaluate
the commutation identity at each point.

`RepresentsEigenrow.constantTerm_elliptic` takes $P=G$, $Q$ minimal and the
directions projected to the norm-one tangent space. Smoothness of the
constant term follows from its automorphy. This is the equation on the
whole minimal parabolic quotient, before restricting to a fixed height.
It is the input from the ambient eigenvalue in the radial equation of
`RankOneHeightCriterion`.
