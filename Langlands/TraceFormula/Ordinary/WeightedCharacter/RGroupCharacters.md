# The two virtual characters on the R-group cover

`RGroup.CharacterExpansionStatement` isolates the finite character calculation
in Arthur's paired spectral term. Write $E=\widetilde R_\sigma^M$ for the finite
cover in the application and $Z=Z_\sigma$ for its central kernel. This $Z$ is
separate from the induced torus in the local trace formula. The statement
allows any finite group $E$, central subgroup $Z$ and character
$\chi:Z\to\mathbb C^\times$.

## Constituents and lifts

`Label Z χ` consists of the isomorphism classes of irreducible complex
representations $\rho$ of $E$ on which $Z$ acts by $\chi$. The scalar action
is imposed on the representative from `FiniteRep.VirtualCharacter.rep`.
Write $t_\rho(r)=\operatorname{tr}\rho(r)$. Given a labelling
$\rho\mapsto\pi_\rho\in P$ and a map $p\mapsto p^\vee$ from $P$ to $D$,
form the finitely supported vectors
$$
 v_r=\sum_\rho t_\rho(r^{-1})[\pi_\rho],\qquad
 w_r=\sum_\rho t_\rho(r)[\pi_\rho^\vee].
$$
These are `virtual` and `contragredient`. The inverse in the first vector
comes from the multiplicity representation $\rho^\vee$ in (2.3). The second
vector uses the original labelling, following the convention on p. 92.
The parameter $r$ belongs to the cover in both formulas. The tensor
`diagonal` is $v_r\otimes w_r$ in the free complex vector space on $P\times D$.

The statement gives the inversion formula of (2.4) on each constituent,
$$
 |E|^{-1}\sum_{r\in E}t_\rho(r)v_r=[\pi_\rho].
$$
Replacing $r$ by $zr$ scales $v_r$ by $\chi(z)^{-1}$ and $w_r$ by $\chi(z)$,
so the tensor is independent of the lift. Both $v_r$ and the tensor are
conjugacy invariant. `Essential Z χ r` requires $\chi(z)=1$ whenever $zr$
is conjugate to $r$. Inessential lifts give zero. For injective labelling,
essentiality is equivalent to $v_r\ne0$. The converse to vanishing uses
completeness of the irreducible characters applied to a class function
supported on the central translates of the class of $r$.

## Order of the two factors

In (4.3) the contragredient is on the **first** factor. The function
`weightedSum` is that double sum with $J$ denoting the values on the
individual pairs. If a linear functional $L$ in stable trace formula order
satisfies $J(\pi_\beta^\vee,\pi_\alpha)=L([\pi_\alpha,\pi_\beta^\vee])$
on this block, the assertion is
$$
 \sum_{\beta,\alpha}t_\beta(r)t_\alpha(r^{-1})
    J(\pi_\beta^\vee,\pi_\alpha)=L(v_r\otimes w_r).
$$
For a factored value $J(\pi_\beta^\vee,\pi_\alpha)=
 f(\pi_\alpha)\overline{g(\pi_\beta)}$ the sum is
$f(v_r)\overline{g(v_r)}$, using linear extension and the finite character
identity $t_\beta(r^{-1})=\overline{t_\beta(r)}$. This is the finite
calculation for the leading term in (6.2).

The symbols $P,D$ and the labelling maps are parameters. Realizing them by
tempered constituents of parabolic induction, proving (2.3) for the actual
intertwining operators, and comparing the two normalizations on each pair
are separate representation-theoretic and analytic assertions.

## Sources

* James Arthur, *On elliptic tempered characters*,
  `arthur-1993-elliptic-tempered-characters`, SHA-256
  `252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`,
  §2 pp. 86–88 (2.2)–(2.4), §3 pp. 92–93 (3.1) and essentiality,
  p. 95 (3.3), §4 p. 99 (4.3).
* James Arthur, *A stable trace formula III*, `arthur-stable-trace-formula-III`,
  SHA-256 `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`,
  §6 pp. 74–76 (6.2) and the identification following (6.4).
