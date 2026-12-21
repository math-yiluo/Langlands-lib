# The obstruction character for a Levi without global correspondence

`LeviObstructionStatement` isolates the character argument in James Arthur, *A stable trace formula I. General expansions*, §9, pp. 117–118 and Lemma 9.3 on pp. 126–127. It concerns a surviving tuple in the splitting of (9.2). It is conditional on specified root, splitting and arithmetic inputs. It does not assert that transfer is nonzero or construct the transfer factors.

## The Levi and the fixed centres

Let $F$ be a number field, $G$ a global $K$-group and $G^*$ its specified quasi-split inner twist. For a rational Levi inclusion $r\colon R\to G^*$, `ComesFrom` means `HasTransport` for the underlying twist. In the enlarged family, `none` indexes the quasi-split component. The set `leviIndices none r` consists of the indices where some frame transports the image of $r$ over the algebraic closure to a rational Levi. We ask whether it contains an index `some j` of $G$. The statement assumes failure of this global condition. It makes no assumption of failure at a specified place.

`SplittingAction` is an open-kernel finite quotient $q\colon\Gamma_F\twoheadrightarrow\Gamma$ through which the based actions factor. For every place $v$, `atPlace` composes the restriction map supplied by the localization of $G$ with $q$. Write $\Gamma_v$ for the local Galois group acting through this map. The tuple is indexed by a nonempty finite set $V$ of places.

In `LeviCentres` the ambient based datum $D$ and its action model the dual group $\widehat G_{\rm sc}$, and `small` and `mid i` model the preimages $\widehat R_{\rm sc}$ and $\widehat L_{i,\rm sc}$ in that group. In particular $\widehat L_{i,\rm sc}$ denotes the preimage of a Levi, which may have positive dimensional centre. The calculation uses only torus placements, based actions and coroot subsystems. It applies to any data satisfying the displayed hypotheses and does not itself identify a based datum with that of an algebraic group over $F$.

The coroot inclusions give the inclusions of fixed centres by `dualTorusPlacementStatement`. The additional `stable` condition says that the ambient action fixes every point of the placed globally fixed centre of the smallest Levi. This is the compatibility in common coordinates for the dual Levi and the ambient action. Write
$$
 C=\widehat Z_{\rm sc}^\Gamma,\qquad C_i=Z(\widehat L_{i,\rm sc})^\Gamma,
 \qquad A=\big(Z(\widehat R_{\rm sc})^\Gamma\big)^\circ.
$$
`common` and `central i` are $C$ and $C_i$. `quotient` is $(\bigcap_i C_i)/C$, as in (9.3). `Splits E c` requires $c$ to have image the real directions of $A$ and the diagonal on the quotients by the inverse images of the directions of $C$ and $C_i$ to be bijective. This is the dual formulation of the splitting support hypothesis on p. 116 explained in [CentreSplitting](CentreSplitting.md).

## Arithmetic inputs

`LeviArithmetic` specifies ambient characters $\widehat\zeta_{G,v}$ on $\widehat Z_{\rm sc}^{\Gamma_v}$ with three external laws.

* `outside` is triviality off $V$. In the application $V$ contains the ramified places.
* `reciprocity` is triviality of the product **over all places** on the diagonal image of $C$. This is the global Kottwitz law in the form used by Arthur on pp. 54 and 118, referring to R. Kottwitz, *Stable trace formula: elliptic singular terms*, §2, Theorem 2.2 and Proposition 2.6. The product has finite support by `outside`.
* `classification` is Arthur's Corollary 4.2, p. 55, in these coordinates. Global transport is equivalent to triviality of every ambient character on $\widehat Z_{\rm sc}^{\Gamma_v}\cap A$. The component $A$ uses the **global** action.

`LeviPullbacks` supplies the characters on $\pi_0(Z(\widehat L_{i,\rm sc})^{\Gamma_i})$ and their pullback identity on matching local central points. This is the local input for corresponding Levis on p. 118, from Arthur, *On the transfer of distributions: weighted orbital integrals*, Corollary 2.2 and the following paragraph on p. 19. It only compares values at points with the same ambient torus coordinates. The construction of the characters from local correspondence is external to this statement. `localValue` uses [LocalComponent](LocalComponent.md) to restrict them to $C_i$.

## Conclusions

The group (9.3) is finite. The product of the restricted Levi characters on $C$ over $V$ is trivial. Some restricted Levi character is nontrivial on $C\cap A$. Their product on $\bigcap_i C_i$ descends to a nontrivial character $\psi$ of (9.3), and every complex function satisfying $f(s)=\psi(s)f(1)$ has sum zero there. The value of the character is specified on every quotient representative. The character enters multiplicatively as in (9.14), with no inversion or additional coefficient. This cancellation is the part of the argument common to both expansions once the transformation law of the summand is known.
