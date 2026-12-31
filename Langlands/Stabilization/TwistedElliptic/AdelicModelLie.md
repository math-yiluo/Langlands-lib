# Tangents to descended stabilizer models

The model in `AdelicStabilizerModel` embeds a group $J$ over $K$ into the
base change of an ambient group $H$ over $F$. The map `modelLie` differentiates
this embedding and identifies the result with a subspace of the tangent space
of $H$ with the same coefficients. It is injective for a closed immersion and
commutes with coefficient extension from $K$.

The key test `mem_modelLie_untwist` uses an extension algebra $E$ in which the
model is identified with a conjugate of the original subgroup $A$. First,
membership in the image of a closed subgroup differential is equivalent to
membership of the corresponding dual-number point in the subgroup. Indeed,
injectivity on reduced points forces any preimage to reduce to the identity.
The injection from the dual numbers over $K$ into those over $E$ therefore
allows the closed-subscheme test `mem_after_map` to be applied to tangent
vectors.

Over $E$, the isomorphism with the base change of $A$ induces the linear
isomorphism `modelUntwist`. Evaluating the conjugacy square on dual-number
points shows that the two successive base change identifications carry the
constant conjugator to the inverse constant point of the given representative.
Conjugating back gives `modelLie_untwist`. Surjectivity of the isomorphism and
invertibility of conjugation now give the membership test on $A$.
