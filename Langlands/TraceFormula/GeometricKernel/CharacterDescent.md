# Integration with a centralizer character

Let $L\le C\le G$ with $L$ discrete and $C$ closed in a second-countable
locally compact Hausdorff group. Suppose $u:G\to\mathbb C$ is continuous,
left $L$-invariant, integrable modulo $L$, and
$u(cx)=\chi(c)u(x)$ for a function $\chi:C\to\mathbb C$. This includes
the case of a character restricted from $G$. The definition
`characterDescent` gives the function on $C\backslash G$ induced by $u$
when $\chi$ is identically one, and the zero function otherwise.

Assume compatible measures on the three quotients, with counting measure
on $L$ and finite volume of $L\backslash C$. Then
`integral_characterDescent` proves integrability on $C\backslash G$ and
\[
 \int_{L\backslash G}u(x)\,dx =
 \operatorname{vol}(L\backslash C)
 \int_{C\backslash G}\operatorname{characterDescent}(C,\chi,u)(p)\,dp.
\]
The subgroup of $C$ representing $L$ may be given by a separate description
with the same membership condition.

For the trivial multiplier the result follows from the integrability and
integral formulas of `QuotientInStages`. Otherwise choose $a\in C$ with
$\chi(a)\ne 1$. Right translation by $a$ on each intermediate quotient
preserves the measure and multiplies $u(cx)$ by $\chi(a)$, by applying
equivariance to $c(ax)$ and $cx$. The fibre integral is therefore zero.
The identification of the two copies of $L$ preserves counting measure,
so `IsCompatible.integral_in_stages` gives the stated vanishing on the
total quotient.
