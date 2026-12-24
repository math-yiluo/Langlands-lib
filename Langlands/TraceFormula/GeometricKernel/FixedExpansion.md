# Expansions for fixed geometric data

Fix `Ordinary.Truncation.Data`, an automorphism fixing the minimal pair,
a based action transporting parabolic data and a continuous character
trivial on the rational points and canonical split subgroup.
`hasExpansion` proves `HasExpansion` with degree bound the number of
simple-root orbits. `ordinaryExpansion` gives the specialization to the
identity action and trivial character with degree bound the number of
simple roots. Both use the same geometric data. Existence of these data,
including a point satisfying the Weyl equations, is a separate question.

## Derivation

For the given Iwasawa compact take the Siegel covering and relative
partition from the reduction theorems. Apply `fixedConvergence` with
these choices and a prescribed compact support bound. It gives a common
threshold and a finite set of classes, together with descent, convergence,
linearity and the finite sum on the corresponding deep chamber. For the
polynomial in `HasExpansion` take the actual integral, using
`integrated_polynomial` for the degree bound and central invariance.
For the identity action the permutation of the simple roots is trivial,
so its orbit map is a bijection. The transport assertion follows from
`TwistedParabolic.based`.

## The linear functional

`integralFunctional` evaluates the polynomial continuation at an arbitrary
parameter. By uniqueness of continuation and polynomiality everywhere,
`continued_eq_integrated` identifies the two functions. Consequently
`integralFunctional_apply` evaluates to the actual quotient integral.
`integrated_class_sum` transfers `HasExpansion.class_sum` through this
identification. Thus, uniformly for tests supported in the given compact
set, the integral vanishes identically outside one finite set of coarse
classes, and the sum on this set equals the total integral as a function
of the parameter.
