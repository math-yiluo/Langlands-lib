# Differentials of chart transitions

`Chart.Transition c a L` means that a map \(\varphi\) between the
parameter spaces sends zero to zero, has strict derivative \(L\) there,
and satisfies \(c(x)=a(\varphi(x))\) locally. Here the chart letters
in formulas stand for their parametrizations. The two charts are on
the same subgroup. Their matrix maps \(M,N\) and their parameter
dimensions may differ.

`exists_transition` assumes a complete ground field, two nonsingular
trace Gram matrices and strict differentiability at zero of the two
crossed matrix parametrizations \(N(c(x))\) and \(M(a(y))\). It gives
a continuous linear equivalence of parameter spaces realizing a
transition in each direction, with inverse differentials. For the same
matrix map `exists_transition_same` gets the differentiability hypotheses
directly from the charts.

To go from \(c\) to \(a\), compose \(N(c(x))\) with the local recovery
function for \(a\) from `TraceDensityDifferential`. This composition is
strictly differentiable at zero. It gives the required coordinate change
because the image under \(a\) of the recovery neighborhood is itself a
neighborhood of the identity and \(c\) is continuous at zero. Construct
the reverse transition in the same way. Each composite agrees with the
identity near zero by local injectivity, so uniqueness of derivatives
shows that the two differentials are inverse.

`Transition.strict` computes the strict derivative of \(N(c(x))\)
as \(D_a L\) by the chain rule. For a common matrix map this gives
\(D_c=D_a L\), the change of tangent coordinates used to compare
trace pairings.
