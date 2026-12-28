# Splitting outside coefficients on selected Satake families

Fix an outside Hecke spectrum and finite exceptional sets $V\subseteq T$.
Suppose that the discrete representation class $\pi$ has labels at both
levels, realized by families $p$ outside $V$ and $q$ outside $T$ in the
sense of `Satake.Selected`. The results specialize the determinant formulas
in `OutsideClassProducts` to these families. They give a form of Arthur's
change of places and estimate in *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10) and Lemma 3.2.

For the root geometry $R,a,P$ take positive root scalings $k$ and weight
data on the distinct scaled projections of $P$. Assume injectivity of the
signed vectors, twist maps with `UnitaryTwists` (each central matrix is
unitary at every imaginary parameter), and radical pairs for the relevant
Levi spaces. `orbitValue` and `finiteOrbitValue` evaluate the outside and
finite determinant coefficients on the translated family of Frobenius
classes. The two `_eq` lemmas identify these values with the coefficients
on the orthogonal projections of the parameter onto each Levi quotient.
Under finite order, star compatibility and unitarity, `orbitValue_congr`
shows independence of the chosen twists and radical pairs. On each Levi
both constructions agree with `distinct` by `determinants_eq`. Elsewhere
both vanish.

Assume `HermitianTransform` for the spectrum, star compatibility for the
weights, polynomial Hecke expansion bounds on the Euler coefficients and
continuations as quotients of entire functions of finite order for the
outside products at $p$. By `Selected.unitary` and `Selected.finiteOrder`
these suffice for `classValue_estimate`. Thus `Selected.estimate` gives
real analyticity on $a\cap L^\perp$ and integrability of the norm divided by
$(1+\|x\|)^N$ for some natural $N$, with respect to additive Haar measure.

`Selected.split` expresses the coefficient at $L$ as the convolution for
the root subsystem of $L$ of the outside coefficients at $q$ and the
finite coefficients on $T\setminus V$ at $p$, all at the same parameter.
Indeed `Selected.restrict_eq` identifies $q$ with the restriction of $p$.
The twists and radical pairs at $q$ can then be replaced by the restricted
data using `orbitValue_congr`, giving `classValue_split`. No separate
continuation hypothesis at $q$ is used.

`Selected.estimate_splitting_term` gives the same analytic estimate for
each summand including its measure factor. The two projected coefficients
satisfy the respective estimates by `distinct_estimate` on the restricted
family and `finiteDeterminants_estimate`. When the measure factor is
nonzero the projections together give a linear equivalence, so
`estimate_summand` applies. A zero measure factor gives the zero function.
These results concern a fixed representation and assume the indicated
local data and analytic inputs. They give no uniform bound over the
discrete spectrum.
