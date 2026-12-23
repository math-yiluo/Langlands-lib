# Central projection of an inducing series at fixed radius

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 46–47, averages the unrestricted expansion over
$Z(F)\backslash Z(\mathbb A)^1$ to obtain (3.14). This module proves the
selection step separately for each inducing Levi.

`DiscreteComponent.unrestricted` is the support of the discrete trace
family at radius $t$ before imposing the central character.
`CentralRestriction` supplies a continuous surjection from the ambient
central kernel to that of the inducing group. It must carry rational
points to principal points and pull back the required character to the
ambient one. The central character `characterOf` of each unrestricted
label pulls back along the same map. It is continuous and trivial on
the rational subgroup by the central action on the discrete family.
Surjectivity lets `characterOf_eq_iff` test the prescribed character on
the whole inducing kernel. Thus `selected` identifies the matching labels
with the support of the given central discrete component.

`CentralInduction` takes a family of weighted operators on norm-one
Hecke tests with the inverse-character law for central translation of
the action. Its `contribution` is the integral of the weighted trace
multiplied by the discrete coefficient over a supplied parameter space.
Here the coefficient is constant along the parameter as in the
unramified unitary twisting convention. The trace of a scalar multiple
of a trace-class operator and the constant multiple rule for integrals
give the same translation law for the contribution.

Given summability of these integrated contributions, `project` applies
`CentralProjection.average_eq_tsum` to the translated series. It gives
integrability on the central quotient with its invariant probability
measure and a `HasSum` over the selected support with value the central
average. The proof reindexes the summable subseries by `selected`.
It requires neither an interchange of the parameter integral with the
central integral nor a pointwise summability assumption on the operator
traces. It leaves the construction of the inducing action, the kernel
map and the estimates for summability to applications.
