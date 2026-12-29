# Regular parameters with an algebraic tangent space

Let $G$ be a smooth affine group scheme locally of finite type over a
field $F$. Let $K$ be a complete nontrivially normed field with an
$F$-algebra structure. `exists_regularParameters` gives parameters
on $G(K)$ at the identity that restrict to an open embedding of a
positive-radius ball in $K^d$ for some $d$. It also gives a $K$-linear
equivalence of $K^d$ with the kernel of reduction from the dual-number
points to the ordinary points, in additive notation.

`RegularParameters.strict` says that each regular function evaluated on
the parameters is strictly differentiable at zero. In each direction its
derivative is the coefficient of $\varepsilon$ obtained by evaluating
the same function on the corresponding kernel point. This describes the
differential simultaneously for all regular functions, including the
matrix entries of algebraic representations.

The proof extracts the tangent identification used in
`Global.LocalModularCharacter.chart_derivatives`. Start with
`exists_regularChart` on the affine coordinate algebra and transfer the
chart by `affinePointsAlgebraHomeomorph`. Restrict its inverse to a ball
inside the target. The forward chart is given locally by applying a
strictly differentiable function to finitely many coordinates. The
differential of that function composed with `kernelCoordinateMap` is
injective by the separation property for derivations in the regular
chart theorem. The dual-number point `familyTangent` of the inverse
chart in direction $v$ lies in the kernel. By the chain rule applied to
the chart after its inverse, the injective linear map takes this point
to $v$. This proves surjectivity and identifies the inverse map on
every vector. The formula for evaluation on `familyTangent` now gives
the claimed derivative.
