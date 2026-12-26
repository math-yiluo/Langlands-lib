# Construction of the R-group resolution

`RGroup.resolution` proves `ResolutionStatement` using `RGroup.matrixUnits`.
The calculation derives the Hilbert space part of the decomposition before
(2.3) of Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993),
pp. 87–88.

The hypotheses $Z\le Z(E)$ and $R(z)=\chi(z)^{-1}1$ enter only through
`RGroup.matrixUnits`. It supplies five facts about the Fourier matrix units
$U^a_{ij}$ (`unitOp R a i j`): the diagonal sum $\sum_a\sum_i U^a_{ii}=1$,
the translation formula $R(r)U^a_{ij}=\sum_k\check\rho_a(r)_{ki}U^a_{kj}$,
where $\check\rho_a(r)_{ki}$ is `dualEntry a r k i`, the $(i,k)$ entry of
the matrix of $\rho_a(r^{-1})$ in the fixed basis, the product law
$U^a_{ij}U^a_{kl}=\delta_{jk}U^a_{il}$, the vanishing $U^a_{ij}U^b_{kl}=0$
for $a\ne b$, and the equivalence between commuting with every $R(g)$ and
commuting with every $U^a_{ij}$.

## Coordinates

Fix a label $a$ and write $o$ for its first index `firstCopy a`, $U_{ij}$
for its matrix units, and $V_a$ for `constituent R a`, the fixed subspace
of $U_{oo}$. The maps `inclusion` and `projection` are
\[
 I_{ai}x=U_{io}x\quad (x\in V_a),\qquad
 P_{ai}y=U_{oi}y\quad (y\in H).
\]
The product $U_{oo}U_{oi}=U_{oi}$ shows that $U_{oi}$ takes values in
$V_a$, which permits restriction of the codomain in the second formula.
Both maps are continuous, being built from the bounded operators $U_{ij}$,
the subspace inclusion and a codomain restriction. The inclusion $I_{ao}$
is the subspace inclusion, since $U_{oo}x=x$ on $V_a$ by definition.

The product law gives, for $x\in V_a$, $P_{ai}I_{aj}x=U_{oi}U_{jo}x=
\delta_{ij}U_{oo}x=\delta_{ij}x$ (`proj_inc`) and $I_{ai}P_{aj}=
U_{io}U_{oj}=U_{ij}$ (`inc_proj`). The vanishing of products for distinct
labels gives $P_{ai}I_{bj}=0$ for $a\ne b$. By `inc_proj` the diagonal sum
$\sum_a\sum_i I_{ai}P_{ai}$ equals $\sum_a\sum_i U^a_{ii}$, which is $1$.
Composing the translation formula for $U_{io}$ with the subspace inclusion
gives $R(r)I_{ai}=\sum_j\check\rho_a(r)_{ji}I_{aj}$ (`inc_action`). These
are the fields of the `Resolution` with the identity as label map, and the
three further identities of the statement.

## Operators in these coordinates

If $A$ commutes with every $R(g)$, it commutes with every $U_{ij}$ by the
last fact of `matrixUnits`. For each label take $T_a=P_{ao}AI_{ao}$
(`unique_components`). Then, using $I_{ai}P_{ao}=U_{io}$ twice and
$P_{ao}I_{ao}=1$,
\[
 I_{ai}T_a=U_{io}AI_{ao}=AU_{io}I_{ao}=AI_{ai}P_{ao}I_{ao}=AI_{ai}.
\]
If a family $T'$ satisfies the same equations, the equation at $i=o$,
composed on the left with $P_{ao}$, gives
$T'_a=P_{ao}I_{ao}T'_a=P_{ao}AI_{ao}=T_a$, proving uniqueness.

Conversely, suppose the equations $AI_{ai}=I_{ai}T_a$ hold for some family
(`commute_of_components`). By the translation formula for the inclusions,
both $AR(g)I_{ai}$ and $R(g)AI_{ai}$ equal
$\sum_j\check\rho_a(g)_{ji}I_{aj}T_a$. Two operators $B,C$ with
$BI_{ai}=CI_{ai}$ for all $a,i$ are equal, since
$B=\sum_a\sum_i BI_{ai}P_{ai}$ and likewise for $C$ (`agree_on_copies`).
Hence $AR(g)=R(g)A$ for every $g$.
