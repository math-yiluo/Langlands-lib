# Dimensions of constant term orbits and strict decay

`ConstantTermDimensionBound fam b φ` asks that, at each proper standard
parabolic, the positive split translates of the constant term of $φ$ span a
finite-dimensional complex space of dimension at most $b$. The bound concerns
one function at a time. It allows different functions to have different
exponents.

`strictOrbitBound_of_dimension` deduces `StrictOrbitBound` with both numerical
bounds equal to $b$ for a square-integrable induced form at the full group.
It assumes a maximal compact in Iwasawa position for the minimal parabolic
and a closed matrix realization. The result works with every choice of the
torus steps in `LocalFinitenessGroupDatum`.

The argument refines the square-integrable constant term expansion in
`Langlands.Global.AdelicSquareIntegrableConstantTermOrbits`. Apply normalized
exponent decomposition to the automorphic constant term. By
`SplitOrbitBound.components`, at most $b$ components are nonzero and the
polynomial orbits satisfy the degree bound $b$. For each nonzero component,
square integrability gives strictly negative relative coefficients for its
normalized exponent. The logarithm of a step for an omitted simple root is
positive on that root and zero on all the others. Its pairing with the real
part of the normalized exponent is thus strictly negative. Exponentiating
and adding the half-modulus parameter back gives the required strict
inequality against the half-modulus, for every lift of the step.

Embed the nonzero components into `Fin b` and fill unused indices with
zero functions. Give these indices the parameter from `exists_strictStepLabel`
so the strict inequality holds at every index, including those with zero
coefficient.
