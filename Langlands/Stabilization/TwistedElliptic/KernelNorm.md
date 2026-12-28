# Norms and continuity on the field subgroup

`TorusClass.AtLevel.normValue` takes a cocharacter $x$ at a finite
splitting level $E/F$ and maps an idèle class $a\in C_E$ into the
geometric adelic quotient of the torus. It evaluates the bar in the
relative extension with idèle component $a$ and trivial Galois component.

## The norm formula

The product rule for bars makes the map multiplicative because the
Galois component is trivial. The cocycle is normalized, so each term
in the transfer sum has zero factor-set correction. `normValue_formula`
expresses the result as the evaluation of

$$
\sum_{g\in\operatorname{Gal}(E/F)}g(a\otimes x).
$$

In particular the value is independent of the normalized cocycle used
to define the extension. `normValue_fixed` also proves Galois invariance
directly by canceling the identical Tate cochains in the action formula.
For an idèle representative of $a$, `normValue_mk` evaluates this norm
as the product of the conjugates of `adelicEvaluation`, using any lifts
of the elements of the finite Galois group. The proof uses equivariance
of `evalTensor` and its value on a pure tensor.

## The continuity test

For an elliptic resolution use the fixed edge on the last torus $V$
to obtain `normEdge`. Take the absolute Weil group for a Weil map system
over the algebraic closure, and take the chosen class representative and
projection at $E$. For $w$ fixing $E$, `transfer_fieldBar` shows that
the transfer of $[w,x]$ is `normEdge` at `fieldClass` of $w$. The vertex
is trivial, and the first coordinate of the level projection is the
specified idèle class. If the pairing of a dual class is the transferred
character, `ideleCharacter_eq_norm` therefore identifies its character
from `KernelCharacter` with the original character evaluated on `normEdge`.

`regularBars_iff_norm` says that the pullback of a character of the
degree-zero adelic class group satisfies `RegularBars` exactly when its
restriction along `normEdge` is continuous for every $x$. In one direction
`WeilCharacters` constructs the dual class, whose idèle-class characters
are continuous. In the other direction compose the continuous restrictions
with the first coordinate of the level projection. On the open subgroup
fixing $E$ these functions compute the character on the bars, which is
enough near the identity. The criterion itself requires no assertion
of continuity of `normEdge` for a chosen topology on the class group.
