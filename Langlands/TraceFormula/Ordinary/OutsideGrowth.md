# Outside coefficients from partial functions of finite order

`Langlands.TraceFormula.Ordinary.OutsideGrowth` gives a sufficient growth condition for the outside estimates and splitting in James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8) and Lemma 3.2, pp. 42–45. It uses a zero counting argument for the rank-one functions.

## Growth input

For a meromorphic partial function $F$, `PartialL.FiniteOrder` requires two entire functions $P,Q$ of finite order, with $Q$ nonzero somewhere, such that $P=FQ$ where $F$ is analytic. This permits common zeros and places no constraint on assigned values at poles.

The class of entire functions of finite order is preserved by affine substitution and the reflection $P(z)\mapsto\overline{P(\bar z)}$. For $s=0,1$, the twist $t\mapsto s+ikt$ extends to an invertible complex affine map since $k\ne 0$. Substitution gives a finite-order representation on the real regular domain for both shifted functions. Cross multiplication gives one for their ratio $r$ and then for $\bar r/r$. Nontriviality of each new denominator follows from nonvanishing on punctured neighborhoods intersected with the regular domain. The same local argument identifies these quotients with meromorphic functions on the real line.

## Coefficients

`partialCoefficient` evaluates the root polynomial using half the logarithmic derivative of the analytic representative of $\bar r/r$ for each root. By `extends_partial` it is real analytic with the weighted integral estimate on every Levi parameter space, and equals the derivative expression on regular parameters. This follows by applying `extends_finiteOrder` to the unitary quotients above. `partial_limit` gives the corresponding off-wall limit of the half-shift family at those parameters.

`change_finiteOrder` supplies both extensions to `change_product`. Thus two finite-order partial functions with matching twists and Euler products differing by finitely many places have the stated splitting relation for their coefficients. The growth condition, the Euler products and the identification of opposite factors with complex conjugates remain assumptions in an automorphic application.
