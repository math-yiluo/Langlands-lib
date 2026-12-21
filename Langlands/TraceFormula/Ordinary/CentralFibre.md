# Projecting a norm-one test on the full central height domain

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§1 p. 13 and §2 pp. 24–25, defines the central height domain and projects
a norm-one test by integration on a fibre of the height map. This module
uses the logarithms of the actual adelic character norms. It works for a
single group scheme over a number field.

## The domain

Write $A=G(\mathbb A)$, $H=G(\mathbb A)^1$ and let $Z_0$ be a subgroup of
$A$. The application takes $Z_0$ to be the image of the adelic points of
the central induced torus. `domain` is the inverse image of $H_G(Z_0)$ under
$H_G$, where `characterLogHom` writes addition in the character dual
multiplicatively. For the image of a morphism $i:B\to G$ from a connected
reductive group, `mem_domain_map` identifies this condition with

$$
 H_G(x)\in\operatorname{im}(\mathfrak a_B\longrightarrow\mathfrak a_G).
$$

Indeed, the logarithm is functorial and the positive points of a split
component of $B$ already give all values in $\mathfrak a_B$. The proof
uses injectivity and finite index of restriction of rational characters to
that component, then `PositiveRealTorus.characterLog_surjective`.

`mem_domain` characterizes membership by the existence of $z\in Z_0$ with
$zx\in H$. `shift` chooses such a $z$. The fibre at $x$ is a right translate
of $U=Z_0\cap H$, realized as `kernel` inside $H$, with `inclusion` into
$Z_0$. No commutation is needed for this description.

## Integral and character conventions

Fix a circle-valued character $\zeta$ on $Z_0$ and a right invariant measure
$du$ on $U$. For $f\in C_c(H,\mathbb C)$, `project` uses the restriction
of $\zeta$ to $U$ in `CentralLift.project`. For **every** $z$ with $zx\in H$,
`project_eq` and `project_integral` give

$$
 f_\zeta(x)=\zeta(z)\,\mathrm{CentralLift.project}(f)(zx)
   =\int_U f(u(zx))\,\zeta(uz)\,du.
$$

The fibre measure is the image of $du$ by $u\mapsto uz$. For another
choice $s$, the point $sz^{-1}$ lies in $U$. The inverse character in
`CentralLift.project_mul` cancels the resulting change of the prefactor.
Choosing $za^{-1}$ at $ax$ gives
$f_\zeta(ax)=\zeta(a)^{-1}f_\zeta(x)$ for $a\in Z_0$ (`project_mul`).
Choosing $1$ on $H$ recovers the original norm-one projection
(`project_normOne`). Consequently two projected tests agree on the full
domain exactly when their norm-one projections agree (`project_eq_iff`).

`compact_mod` uses the image of the compact support of $f$ in the domain.
If the integral is nonzero, some point of the fibre translates $x$ into
that compact set. For closed $Z_0$, continuous $\zeta$ and a measure finite
on compact sets, `integrable_fibre` proves absolute integrability. It pulls
compact support back along a translation and a closed embedding, then
multiplies by the continuous character. Under these hypotheses and right
invariance, `projection` is the resulting complex linear map.

The measure is specified on the intersection inside $H$. No identification
of its normalization with a separately chosen measure on a torus is implicit.
The construction concerns the test itself. It does not prove smoothness or
surjectivity on a prescribed Hecke space, or descent of an averaged distribution.
