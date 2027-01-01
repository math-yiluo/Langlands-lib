# Absolute centralizer weights for regular classes

Write $H=G(\mathbb A)^1$, let $C$ be the twisted centralizer in $H$ of
a regular rational point $s$, and put $\Delta=C\cap G(F)$. Fix the
truncation data and a twist fixing the pair with a transporting based
action. Let $W_p$ denote the signed sum `flagWeight` at $s$.
`regularFlagMajorant` is the integral
$$
  A_p(x)=\int_{\Delta\backslash C}|W_p(cx)|\,dc
$$
in the rational normalization of `OrbitalMeasures`. The norm removes any
unitary factor $\omega(c)$, as expressed by `regularFlagMajorant_eq`.

For **each** parameter $p$ and compact $X\subset H$,
`regularFlagDensity_bound` gives a common compact support set in
$\Delta\backslash C$ and a common pointwise bound for the densities with
$x\in X$. For continuous characters trivial on rational points the
densities are measurable. Hence they are absolutely integrable and
`regularFlagMajorant_bound` gives
$$
  |\mathrm{centralizerFlagWeight}_p(\omega,x)|\le A_p(x)\le R
  \qquad(x\in X)
$$
with $R$ independent of the character. No uniformity in $p$ is asserted.

The proof adapts the finite differences of `TranslatedSum` to commuting
translations on $H$. Choose $u$ with $p+nu$ deep for positive integers $n$.
For each of the finitely many incident flags $i$, `flagHeight_shift`
gives $a_i\in C$ such that its summand satisfies
$f_i(n+1,a_i x)=f_i(n,x)$. Subtracting the sum at $(n,x)$ from the one
at $(n+1,a_i x)$ cancels this summand. Commutativity in $C$ preserves
the other translation identities. Induction therefore carries any
property stable under subtraction and these translates from all positive
$n$ to $n=0$, provided the zero function has the property. This is
`flagWeight_recover`.

Apply this to the common compact support and boundedness property on
every compact family. Translating by $a$ replaces $X$ by $aX$ since
$a$ commutes with the representatives of $\Delta\backslash C$.
Subtraction takes the union of the support sets and adds the bounds.
For deep parameters the assertion follows from the Siegel covering and
`FlagReduction.centralizer_compact_bound`. Integration over the resulting
compact set proves the bound at $p$.
