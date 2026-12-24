# Change of parameter on the geometric diagonal

Fix a base point $t$ and a displacement $X$ in the real cocharacter space.
For an orbit index $J$, `Adelic.parameterGamma` is the complex cast of the
entry from $J$ to the top of $\Gamma(H(x)-t,X)$, where $H$ is the minimal
height. `parameterIntegrand` is the product of the relative diagonal at $t$
with this cutoff.

`Adelic.diagonal_add` assumes `CutoffBoundsStatement` and invariance of each
parabolic kernel on the diagonal under the corresponding rational parabolic.
Writing $D_J$ for `relativeDiagonal`, it proves the pointwise identity
\[
 k^{t+X}(x)=\sum_J\sum_{c\in P_J(F)\backslash G(F)}
 D_J^t(cx)\,\Gamma(H(cx)-t,X)_{J,G}.
\]
This formula does not require chamber inequalities. The module also proves
rational parabolic invariance of the summand and its measurability under
continuity of the kernels. Measurability of the cutoff follows from
`gamma_eq_gammaProd`, the continuity of each orbit weight of the height,
and `measurable_gammaProd`.

The derivation uses `tauHat_sub` to split the signed dual cutoff into products
of a signed dual entry from $I$ to $J$ and the Gamma entry from $J$ to the top.
For each pair `exists_dominating_shift` places all nonzero products over the
smaller parabolic quotient inside the support of a single shifted cutoff.
This gives finite support by the cutoff bound and justifies the finite
expansion under the coset sum. For $I\subseteq J$, `regroup_cosets` uses the
right coset tower and pulls the Gamma factor outside the inner sum. Other
pairs have zero dual entry. The case $I=J$ of the support argument gives
finite outer support, so summing the inner terms over $I$ recovers exactly
the relative diagonal.
