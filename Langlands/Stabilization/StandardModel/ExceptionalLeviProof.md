# Projecting the exceptional packet to the Levi sign

`exceptionalLevi` proves `ExceptionalLeviStatement`. Three private lemmas
come first. `sign_square` says that the square of an integer unit is one
in $\mathbb C$. `value_mul` is the multiplicativity of `value` in the
component. `double_shift` combines the two to remove a doubled shift by
$s_\psi$.

The first conclusion is `projection`, a case of orthogonality of
characters of the finite group $C.S$. For matching characters,
$\chi_i=\varepsilon_{\psi_M}$, each product
$\varepsilon^G_\psi(x)\chi_i(x_M)$ in the finite sum is the square of an
integer unit, hence one. The component isomorphism identifies the
cardinalities of $C.S$ and $S_M$, so the right side is $m$. For distinct
characters, choose a component where the values disagree. Left
multiplication by its preimage in $C.S$ permutes the summands and
multiplies the sum by a factor different from one, so the sum is zero.
`normalize` substitutes `projection` for the multiplicity in `scale` and
cancels the positive packet factor $m$ and the nonzero group order
$|S_M|$. This rewrites each summand of `contribution` as $c$ times a
signed sum over $C.S$.

The second conclusion, nonnegativity of `scale`, follows from $c>0$ by
`positivity`.

For the third, fix a family $Y$ and choose a finite set $U$ outside which
the induced operator vanishes. Both traces vanish outside $U$, so each
`tsum` of the two expansions is the finite sum over $U$. In the
endoscopic term, the shift in the packet expansion and the shift in the
signed sum cancel by `double_shift`. Distribute the subtraction,
interchange the sums over $C.S$ and $U$, and use `normalize` for each
member. This writes `correction` as the sum of `contribution` over $U$.
Since every contribution outside $U$ is zero, the finite sum gives
`HasSum` on the original index set.
