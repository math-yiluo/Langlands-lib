# The geometric value on a norm-one test and its central average

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§2 pp. 24–26, takes the noninvariant distribution in (2.1) on the
norm-one group and then projects it to the given central character.
The definitions here use the ordinary geometric kernel for the single
group and the evaluation point specified by the Weyl equations in
`Truncation.Data`.

## Restriction

For $H=G(\mathbb A)^1$ and $t\in C_c(H)$, `Truncation.Data.normOneJ`
evaluates `Truncation.Data.value` on extension by zero. Only the values
on $H$ enter that expression. `normOneJ_eq` proves equality with the
same geometric value on **any** ambient function restricting to $t$ by
`value_congr`. In particular `normOneJ_restrict` applies directly to the
adelic Hecke space from `TestCompacts.ordinary`. Extension by zero is an
auxiliary function and no ambient smoothness is claimed for it.

`normOneJ_of_continues` identifies this value with $p(T_0)$ when an
ambient function $g$ has positive split central average restricting to
$t$ and its integrated truncated kernel has polynomial continuation $p$
in the prescribed degree bound. The proof substitutes the formula for
truncation with this lift and uses uniqueness of polynomial continuation.
The positive split central average used here is distinct from the
character projection below.

## The average on a lift

For $Z_0\le G(\mathbb A)$ put $Z_1=Z_0\cap H$. For a morphism $i:B\to G$
with adelic image $Z_0$, `CentralFibre.principal` maps $B(F)$ into $Z_1$
using the product formula on rational points. `principal_val` and
`principal_le` identify these points in the rational subgroup of $G$.
Use the range of this homomorphism as $\Gamma$ in the central application.

With $\nu$ the chosen measure on $\Gamma\backslash Z_1$ and $\zeta$ a
circle character of $Z_0$, `Truncation.Data.projectedJ` is the expression

$$
 \int_{\Gamma\backslash Z_1} J(t_z)\zeta(z)\,d\nu(\Gamma z),
 \qquad t_z(x)=t(zx).
$$

It uses `CentralProjection.average`, with one representative per coset.
`projectedJ_restrict` expresses the same quantity using translated
ambient Hecke tests and `value`. For a central subgroup and smooth group
of fixed relative dimension `projectedJ_translate` expresses it by the
internal action on the norm-one Hecke space.

If $Z_1$ is trivial, probability measure on the quotient gives the original
value. For probability measure on $Z_1$ itself, equality of the projected
tests also implies equality of the lifts by restriction to $H$. In particular
`projectedJ_bot_restrict` gives the geometric value for the trivial central
subgroup. The general formula uses the total integral on a supplied lift.
Linearity, convergence, invariance under rational translation and descent
to the projected test for nontrivial $Z_1$ require further arguments.
