# Unitary change of parabolic at zero

`standardAtZero` proves `StandardAtZeroStatement`. The source \(X\) and
target \(Y\) present the same embedded Levi. In the application to the
proper terms of Mœglin–Waldspurger X.5.1 these are \(u.P\) and \(P\).
The normalization and source references are given in `StandardAtZero`.
The argument here derives the result from the global imaginary-axis
theorems on square-integrable inducing forms, including residual forms.

## Parameter and measure comparison

Equality of the embeddings gives `IsWeylConjugation` for the identity
on \(M\) and the rational point \(1\). In real coordinates the parameter
map is
\[
 f_{XY}(x)= e_Y^{-1}\bigl(\mathrm{realWeylParameter}
                 (\ell_X,1,\pi_Y)(e_X x)\bigr).
\]
Because \(\ell_Y\) is a section of \(\pi_Y\), composing with \(f_{YZ}\)
gives \(f_{XZ}\) by `realWeylParameter_comp_of_retraction`.
`realWeylParameter_id` gives \(f_{XX}=1\). Thus \(f_{YX}\) preserves
volume by pushing forward the identity \((f_{XY})_*\mathrm{vol}
=\mathrm{vol}\) along the measurable linear map \(f_{YX}\). Composition
also preserves volume. This proves `Compatible.symm` and `Compatible.trans`.

## Continuation and the completed space

`MainTermFamily.intertwiningSquareIntegrableExpansion` supplies the
finite regular expansion of each inducing form. Its coefficient domain
contains the imaginary axis, hence zero. `imaginaryIntertwiningExistence`
gives a bounded family for the two Iwasawa-compatible measures, charts
and normalized cutoffs. At coordinate zero its agreement with every
expansion is exactly `IsStandardAtZero`, since the chart and the imaginary
parameter map are linear.

`ext_on_forms` uses the definition of the Hilbert space as the closed
span of the represented forms. Two standard maps have equal values there
on the spanning set by using the same expansion and equality almost
everywhere in the target \(L^2\). Continuity yields uniqueness.
On the diagonal, `intertwiningOperator_one_self` applies by invariance
under the unipotent radical. The one-term expansion with constant
coefficient \(1\) then gives the identity on the completed space.

## Composition and inverse

`map_comp_of_isImaginaryIntertwiningOperator` gives the cocycle on
represented forms. All three Levi maps are identities, and the
intermediate coordinate is zero. Density extends the equality to the
completions, and uniqueness transfers it to any two standard maps.
Applying it in both orders to the forward and reverse families gives
two inverse laws by the diagonal result.

Finally `inner_map_map_of_isImaginaryIntertwiningOperator` applies with
the two specified Iwasawa measures and the chart comparison. Its equality
of inner products gives norm preservation. `LinearIsometryEquiv.ofLinearIsometry`
uses the reverse operator as inverse, so `LinearIsometryEquiv.adjoint_eq_symm`
identifies the Hilbert adjoint with that operator.
