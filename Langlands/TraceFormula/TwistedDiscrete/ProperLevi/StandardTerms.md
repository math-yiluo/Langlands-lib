# The standard operator in the proper terms

`StandardTermsData` describes the proper terms immediately before inserting
$M_{P\mid u.P}(0)$. Its indices are rational proper Levi data and their
regular twisted normalizer classes in `ProperLevi.Remainder`. At $l$ the
presentation $P_l$ has the indicated rational Levi image and unipotent
adelic image. For $i=(l,[u])$ the presentation $Q_i$ has the conjugate
unipotent image under the chosen representative of $[u]$. The common
Levi condition and the parameter measure comparison are those of
`InducingParabolic.Compatible` from [StandardAtZero](StandardAtZero.md).
The ambient rational subgroup is `rationalSubgroup F G`.

The untwisted actions agree with right translations of inducing forms.
The representations in the proper terms multiply these actions by a
common continuous unitary character $\xi$. Realizations and the unitary
transfer realizing $\gamma_\omega$ are supplied for these twisted
representations. `selected` is a set of isotypic parts of the actual
twisted representation on $P_l$. No choice of selection occurs in the
analytic comparison.

`StandardTermsData.assemble` takes an intertwining unitary for each $i$
and its intertwining proof. These are precisely the last two fields of
`ProperTerms`. The other data carry over directly. Preservation of norms
follows from `norm_characterTwist`. For the measurability field,
continuity of the orbits and of $\xi$ gives continuity of their product,
and the adelic group is second countable. Thus the assembly works for
any measure used for the test operator. This measure is distinct in role
from the compatible measures defining the two Hilbert spaces.

`StandardTermsStatement` asserts that one can fill these fields so that
**the operator in the resulting proper terms** agrees with every regular
expansion at zero in the sense of `IsStandardAtZero`. It applies
[the extension statement](StandardAtZero.md) and
[the action comparison](StandardAtZeroAction.md) class by class. The
resulting `twistOp` composes the given transfer with this operator, in
that order. The statement concerns the two missing fields. It presupposes
the geometric data, the right actions, their realizations and the transfer,
and does not claim trace class or convergence.

## Origin

The order and direction are those in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The packaging derives from the fields of [ProperTerms](Remainder.md)
and its `twistCovariant_twistOp` theorem. In particular the twisting
character of the transfer is $\omega$, whereas $\xi$ enters both actions.
