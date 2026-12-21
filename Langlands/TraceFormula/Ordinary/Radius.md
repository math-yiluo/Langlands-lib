# Imaginary radius of an archimedean infinitesimal character

In *A stable trace formula I. General expansions*, §3, pp. 39–40,
Arthur indexes the discrete expansion (3.5) by the norm of the imaginary
part of the archimedean infinitesimal character. The labels of
`TwistedDiscrete.NormalizedDiscrete` carry an algebra homomorphism on the
centre of the complex universal enveloping algebra. `infinitesimalRadius`
computes this norm directly from that homomorphism, with a choice of
Cartan coordinates.

## Choices and formula

For a complex Lie algebra $L$, `CartanFrame L` chooses a split Cartan
$H$ and a complex basis $(b_i)$ of $H$. The real span of this basis
specifies the real form in which to take imaginary parts. All adjoint
weights are required to take real values on it. The basis is declared
orthonormal in this real span, and the sum of squared imaginary coordinates
of a dual parameter is required to be invariant under the absolute Weyl
group. In an application one takes the real form and invariant metric of
the chosen Cartan datum. The condition on roots alone leaves the central
directions unspecified. Compatibility of these directions with a given
algebraic real form, and the construction of a frame, are outside this
calculation.

For $L$ finite dimensional, `CartanFrame.parameter` uses
`RealReductive.harishChandraParameterExistence` to choose a parameter
$\Lambda$ of the character $\nu$, in the convention of
`RealReductive.IsHarishChandraParameter`. The formula is

$$
 r(\nu) = \sqrt{\sum_i \operatorname{Im}(\Lambda(b_i))^2}.
$$

`CartanFrame.radius_eq` proves the same formula for **every** such parameter.
The proof obtains finiteness of the Weyl group from the split Cartan,
applies `RealReductive.harishChandraParameter_orbits` with the
Harish-Chandra isomorphism and separation by invariant polynomials, and
uses Weyl invariance of the squared norm. `parameterRadius_eq_zero_iff`
identifies radius zero by reality of every coordinate.

`ArchCartanFrame F G hsmooth` specializes this construction to the
complexified Lie algebra of the infinite adelic points with the same smooth
structure as `TwistedDiscrete.CanonicalInfinitesimalCharacter`. Hence
`infinitesimalRadius F G hsmooth C` accepts that label directly. Its
nonnegativity follows from the square root formula.
