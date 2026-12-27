# Changing torus coordinates

This module supplies the integral change of basis underlying the
determinant in Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8, (8.1), p. 54, and *The Endoscopic Classification of
Representations*, §4.1, (4.1.5), pp. 166–167.

`character_inj` distinguishes exponents one coordinate at a time
by substituting the positive real number $2$. The linear span of the
characters is closed under multiplication (`laurent_mul`), since products add exponents.
Each coordinate and its inverse belong to this span by `coord_mem`.
Polynomial evaluation on this span stays in the span. In particular it
contains all entries of a torus matrix and its inverse, using the Laurent
formulas of `TorusChart`.

Suppose conjugation by $b$ carries one torus to another. Each coordinate
of the resulting map of parameter spaces is multiplicative. It lies in
the character span by the regularity of the inverse chart and the
polynomial translation formula `matrixCoords_translate`. Distinct
multiplicative homomorphisms are linearly independent, so this coordinate
is itself a character. Taking products of integral powers now pulls back
every character. Applying the same argument to the inverse gives a
linear equivalence over $\mathbf Z$.

`Change` uses the forward map of torus points and the inverse pullback
of characters, preserving the pairing. Two Weyl representatives related
by conjugation and right multiplication by a torus point therefore act
by intertwined matrices. The torus factor disappears by commutativity.
`det_equal` conjugates the endomorphism obtained by subtracting the
identity and uses invariance of the linear determinant.
