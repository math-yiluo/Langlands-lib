# Tangent vectors under a finite central quotient

This module supplies a differential argument for the root comparison
in the setting of Arthur, *Unipotent Automorphic Representations:
Global Motivation*, §8, Lemma 8.2. For eligible groups and a regular
central quotient $q:A\to B$, `Matches q V W` relates tangent vectors
by the equality
$$q(\exp(tV))=\exp(tW)\quad(t\in\mathbb C).$$
`forward`, `backward`, `Matches.single` and `Matches.injective` give
existence and uniqueness in both directions.

`Push` tests the derivative of each regular entry in the matrix and
inverse matrix coordinates. At the identity the velocities in these
coordinates are $V$ and $-V$. Polynomial differentiation computes the
same first coefficient whether the parameter is real or complex. For
the forward direction differentiate the image of the complex
exponential to get the entries of $W$. For the reverse direction
`ExponentialLift.lift_deriv` provides a real curve with velocity $V$
whose image has prescribed velocity $W$.

The lemma `deriv_entries` assembles the entry derivatives into a matrix
derivative. To pass from these identities to `Matches`, `unique` differentiates
the product of the image curve with $\exp(-tW)$. Translation by the
group law and the product rule give zero derivative everywhere.
The product equals the identity at zero and hence everywhere. Equality
of exponential curves determines their derivatives at zero. Two lifts
through the identity agree by connectedness and finiteness of the kernel.

Conjugation and complex reparametrization preserve the relation.
Uniqueness therefore gives `Matches.zero_iff` and `Matches.weight`,
the equivalence of $aV=cVa$ with $q(a)W=cWq(a)$ for every $a\in A$
and complex scalar $c$.
