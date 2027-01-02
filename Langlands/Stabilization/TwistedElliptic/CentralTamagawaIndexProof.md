# Descent of the connected order identity

`centralTamagawaIndex` proves `CentralTamagawaIndexStatement`. For
$K\overset{k}{\longrightarrow}B\overset{\pi}{\longrightarrow}H$,
write $x,y,z$ for the connected orders of $K,B,H$. Write $L$, $E$, $D$
for the character, rational lifting and adelic indices of
[CentralTamagawaIndex](CentralTamagawaIndex.md).

Form [the square of z-extensions](CentralZSquare.md), with horizontal
maps $p:A\to C$ and $\pi:B\to H$ and vertical maps $q:A\to B$ and
$r:C\to H$. Choose positive connected orders $y',z'$ of $A,C$ by
`exists_order`. Apply [the z-extension formula](ZExtensionConnectedOrderProof.md)
to both columns to obtain

$$
y=y'L(a),\qquad z=z'L(b).
$$

The map $q$ induces a bijection on locally trivial degree-one classes
by `inducedCentralLifting`. Since $qj=k$, `liftingIndex_of_injective`
gives $E(p)=E(\pi)$ by comparing the two neutral fibres on classes of
$K$. The [other index comparisons](CentralZIndices.md) give
$D(p)=D(\pi)$ and $L(b)L(j)=L(k)L(a)$.

The derived group of $C$ is simply connected. Hence
[`cocenterTamagawaIndex`](CocenterTamagawaIndexProof.md) applies to the
upper row and gives $xz'E(p)=y'L(j)D(p)$. Multiplying by $L(b)$ yields

$$
xzE(\pi)=y'L(j)L(b)D(\pi)=y'L(a)L(k)D(\pi)=yL(k)D(\pi).
$$

Positivity of $E$ and $D$ follows from the upper row and the index
equalities. Positivity of $L(k)$ follows directly from
`centralRationalIndices` on the lower row.

## Comparison with the Tamagawa number formula

With $(G',G,G'')=(K,B,H)$, the identity has the form
$\tau(B)D=\tau(K)\tau(H)E/L$ of Oesterlé, *Nombres de Tamagawa et groupes
unipotents en caractéristique p* (1984), III §§5.1–5.3, pp. 40–41,
including the remark on number fields. The adelic image is normal
(`CentralSequence.adelic_normal`), so the subgroup defining $D$ is the
product of the rational subgroup and this image. The neutral fibre
in §5.1 is the kernel on locally trivial classes counted by
`centralRationalIndices`, and $L$ is the order of the cokernel on
rational characters. This comparison explains the placement of the
three factors. The Lean proof derives the identity for the cohomological
orders directly.
