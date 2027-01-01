# The central Tamagawa index formula for tori

`torusTamagawaIndex` proves [TorusTamagawaIndexStatement](TorusTamagawaIndex.md)
by combining the order identities for [class cohomology](TorusClassOrder.md)
and [invariant classes](TorusFixedClassIndexProof.md). For the central
sequence $K\to B\to H$ write $L,E,D$ for `characterIndex`, `liftingIndex`
and `adelicIndex` respectively. The conclusion for connected orders
$x,y,z$ of $K,B,H$ is

$$
 xzE=yLD,\qquad L,E,D>0.
$$

This is the torus case of the index relation in Oesterlé, *Nombres de
Tamagawa et groupes unipotents en caractéristique p*, III, §§5.1–5.3,
pp. 40–41, including the number field comparison. In the notation there
$(G',G,G'')=(K,B,H)$. The rational lifting index counts the locally
trivial classes of the kernel mapping to the neutral class in the middle
group. The character index is the order of the cokernel of restriction.
The argument here derives the identity from the cohomological definition
of connected order.

## Removing the resolution

Let $a_T$ denote the order of the first Galois cohomology of the geometric
adelic classes of a torus $T$, and $s_T=|\mathrm{ShaOne}(T)|$.
`TorusClassOrder.order` identifies every `HasConnectedOrder` for $T$
with $a_T/s_T$. Indeed in its identity resolution the derived group is
trivial, hence simply connected, so the simply connected cover is an
isomorphism. The differential from the preimage torus into the maximal
torus is then a closed inclusion, by composing with the maximal torus
inclusion. The latter inclusion is itself an isomorphism onto $T$. Its
kernel is the image of the differential because that image maps into the
trivial derived subgroup. Thus `quotient_card` applies to the shifted
ambient complex with quotient $T$.

## Cancellation

The [rational index theorem](CentralRationalIndicesProof.md) supplies
$L,E>0$. Write $N$ for the index on fixed classes. The two identities are

$$
 a_K a_H=N a_B L,\qquad D s_K s_H=E s_B N.
$$

Positivity of each connected order forces the corresponding denominator
to be nonzero. Replace the numerators with $x s_K,y s_B,z s_H$, multiply
the first identity by $E$, and substitute the second identity. Cancelling
$s_K s_H$ proves the equality. Its left hand side is positive, so the
adelic index $D$ cannot vanish.
