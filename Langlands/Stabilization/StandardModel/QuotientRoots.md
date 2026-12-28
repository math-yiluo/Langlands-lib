# Roots and signs for a pair of tori related by a quotient

Let $q:A\to B$ be a regular central quotient of eligible groups, and
suppose the torus of $P$ maps onto that of $Q$. `QuotientRoots.isogeny`
constructs the corresponding `TorusIsogeny`. Regularity expresses the
target coordinates as Laurent polynomials in the source coordinates.
Since they are multiplicative, linear independence of characters makes
each one a monomial. Pullback on all characters follows by taking
integer linear combinations.

`roots` identifies the roots upstairs with the pullbacks of the roots
downstairs. In the downward direction use `ExponentialQuotient.forward`
on a nonzero root vector. Its image is nonzero, and the weight equation
holds for each torus point. On the kernel this forces the character to
be trivial. `TorusIsogeny.descend` produces its integral character
downstairs, and surjectivity gives the weight equation everywhere.
The converse uses `ExponentialQuotient.backward` and injectivity on
characters.

`orient` chooses positives downstairs by taking the inverse image of
the positive set upstairs under character pullback. The transpose of
the integral pullback transports the chamber functional. For actions
intertwined by pullback, `signs` uses the resulting bijection of
positive roots sent to negative roots to identify the two signs.
These are ingredients for the Weyl weight comparison in Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8,
Lemma 8.2.
