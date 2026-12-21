# A simultaneous choice of realized proper terms

`realizedStandardTerms` proves [RealizedStandardTermsStatement](RealizedStandardTerms.md).
The key choice is a single source model for each proper Levi, shared by
all its regular classes. The lemma `realizedStandardTerms_of_inducedTransfer`
assembles these models and the operators from `inducedRealization`,
`inducedTransfer` and `standardTerms`.

## Sources and transported targets

For the parabolic $P_l$ of a Levi $M_l$, let $\Gamma_l$ be the join of
the images of $M_l(F)$ and $U_{P_l}(\mathbb A_F)$. The geometric image
equalities and commutativity of the join identify $\Gamma_l$ with
`parabolicQuotientSubgroup`. In `quotientSubgroup_le_normOne`, the product
formula on $M_l$ and functoriality of the norm-one subgroup handle the
rational Levi image. For the radical, smoothness, connectedness and
unipotence give `unipotent_adelicPoints_mem_normOne`. Hence $\xi$ is
trivial on $\Gamma_l$.

Apply [inducedRealization](InducedRealizationProof.md) to $P_l$ to obtain
a right action at zero. Apply its model assertion to that action, $\xi$
and $\Gamma_l$. The section graph and measurability of the twisted orbits
complete the `RealizedAction`. Choosing one such action for every $l$
includes Levi subgroups with no regular classes.

For a regular class $i$ over $l$ write $u=d\theta$ for its representative,
$\tau=\operatorname{Ad}(u)$ and $Q_i=u.P_l$. The parabolic and radical
diagrams in `Transport` identify the composite of the inclusion of
$U_{P_l}$ and the ambient automorphism with the radical isomorphism
followed by the inclusion of $U_{Q_i}$. Passing to adelic points gives
one inclusion of images. The inverse radical isomorphism supplies the
other. This proves `transport_radical` and hence `Conjugate`.

Apply [inducedTransfer](InducedTransferProof.md) with the given transport,
the continuous characters,
triviality of $\omega$ on both $\Gamma_l$ and $G(F)$, triviality of $\xi$
on the norm-one subgroup and the relation
$\xi(\tau z)=\xi(z)\omega(z)$ on the canonical split centre. Choose a
target model for $Q_i$ with subgroup $\tau\Gamma_l$. The transfer assertion
applies to **any** pair of models, so it applies to this target and the
already fixed source for $l$. It gives a unitary $T_{a,i}$ for every
$\gamma=a\theta$. On the evaluated dense domain it acts by
$$
 (T_{a,i} f)(g)=\omega(u^{-1}g\gamma)f(u^{-1}g\gamma).
$$

## A common return operator

Apply [standardTerms](StandardTermsProof.md) once, at $a=1$, with empty
selections and zero test measure. It supplies $I_i=M_{P_l\mid Q_i}(0)$
intertwining the two $\xi$-twisted actions. The projection
`(B.assemble ν I hI).intertwiningOp i` reduces to $I_i$. Thus changing
the point, selections or test measure leaves the `IsStandardAtZero`
assertion unchanged. On every represented square-integrable inducing form
the result still agrees with each regular expansion evaluated at zero.
The measures defining the two Hilbert spaces stay fixed throughout.

For arbitrary choices of these three parameters, `ProperTerms.twistOp`
is $I_i\circ T_{a,i}$. With $\rho_l$ the twisted source action,
`ProperTerms.twistCovariant_twistOp` gives
$$
 \rho_l(\operatorname{Ad}(\gamma)g)\,I_i T_{a,i}
 = \omega(g)\, I_i T_{a,i}\rho_l(g).
$$
This is the operator order in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205 (PDF pp.
643–644), `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
