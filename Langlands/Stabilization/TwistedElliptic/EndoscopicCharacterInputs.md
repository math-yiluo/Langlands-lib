# Arithmetic and comparison inputs for endoscopic characters

`EndoscopicCharacterReductionStatement` asks for the implication

$$
  \texttt{EdgeKernelsClosedStatement}\ \Longrightarrow\
  \texttt{AmbientImageControlStatement}\ \Longrightarrow\
  \texttt{ResolutionComparisonStatement}\ \Longrightarrow\
  \texttt{EndoscopicCharacterStatement}.
$$

All three hypotheses have the scope of the [conclusion](EndoscopicCharacters.md).
Fix a number field $F$, a connected reductive group $G$, an automorphism
$\theta$, and a rational point $p$ quasi-semisimple for $\theta$. Write
$i:I\to G$ for the stable centralizer inclusion. The first two hypotheses
apply to every [torus resolution](TorusResolution.md) $R$ of $i$. The third
relates all the resolutions of this same inclusion. There is no connectedness
assumption on $I$.

## The two conditions on adelic torus points

Write $A_R$ and $C_R$ for the [degree-zero groups](AdelicCohomology.md)
with adelic and adelic-class coefficients, respectively. Let
$e_R:V_R(\mathbb A_F)\to A_R$ be the adelic edge, $q_R:A_R\to C_R$
the coefficient projection and $d_R=q_Re_R$ the class edge. Write $B_R$
for the ambient adelic degree-zero group and $b_R:B_R\to A_R$ for the
map from the ambient complex. Put $H_R=\operatorname{im}(q_R b_R)$.

* `EdgeKernelsClosedStatement` requires that $\ker e_R$ and $\ker d_R$
  be closed in $V_R(\mathbb A_F)$.
* `AmbientImageControlStatement` requires that $d_R^{-1}(H_R)$ be
  closed in the same torus and that there exist a finite set $s\subset C_R$
  and a compact set $K\subset V_R(\mathbb A_F)$ with
  $C_R=s\,d_R(K)\,H_R$. Thus one controls representatives modulo $H_R$
  using only finitely many translates. The factor $s$ allows the edge to
  miss entire cosets, and $K$ need not be finite.

These pointwise conditions are designed for the group topologies coinduced
by the edges. For instance, openness of $d_R$ allows closedness of a
subgroup to be tested on its inverse image, and the image of $s\times K$
in the quotient covers it.

## Comparison of resolutions

`ResolutionComparisonStatement` asks for a `TorusResolution.ComparisonSystem`
for $i$. It assigns to every ordered pair $R,S$ homomorphisms
$a_{RS}:A_R\to A_S$, $c_{RS}:C_R\to C_S$ and $u_{RS}:B_R\to B_S$.
Each family acts by the identity on equal indices and respects composition
through every intermediate resolution. The two squares are

$$
  c_{RS}q_R=q_Sa_{RS},\qquad a_{RS}b_R=b_Su_{RS}.
$$

For the ambient edge $j_R:T_R(\mathbb A_F)\to B_R$ the topology tests are
continuity of $a_{RS}e_R$ and $u_{RS}j_R$. In particular the squares prescribe
the transported edges $c_{RS}d_R=q_Sa_{RS}e_R$ and
$a_{RS}e_R v_R=b_Su_{RS}j_R$, where $v_R$ is the quotient map on torus
points. This formulation compares the edge classes without choosing an
identification of the two degree-zero tori. The maps $a_{RS}$ and $u_{RS}$
must preserve the graphs `HasAb` and `HasAmbientAb` of
[adelic abelianization](AdelicAbelianization.md) for the same coset and
the same ambient group element, respectively. The statement asks for
coherent maps with these compatibilities. It makes no uniqueness claim.

## Origin

These are derived sufficient conditions for the topology and duality
assertion in `EndoscopicCharacters`. The adelic complexes and cokernel
come from J.-P. Labesse, *Cohomologie, stabilisation et changement de base*
(1999), §§1.4 and 1.8, especially pp. 40–43. The finiteness conclusion of
Proposition 1.8.4 for connected $I$ does not supply finiteness for general
$I$. The compact quotient and its characters are used in Labesse, *Stable
twisted trace formula: elliptic terms* (2004), IV.1, pp. 509–510, IV.3,
pp. 516 and 518, and V, pp. 524–525. The representative condition and the
system of maps above express the inputs in the specific complexes and
topologies used here. This module states the implication and its hypotheses.
