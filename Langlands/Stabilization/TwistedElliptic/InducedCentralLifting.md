# Central lifting through an induced torus

Consider a central exact sequence of connected reductive groups over a
number field $F$ with induced torus kernel $K$,

$$
  1\longrightarrow K\xrightarrow{k} B\xrightarrow{\pi} H\longrightarrow 1.
$$

`InducedCentralLiftingStatement` asserts surjectivity of $\pi$ on adelic
points and equality of the image of the principal subgroup of $B$ with
the principal subgroup of $H$. It also asserts that postcomposition of
locally trivial Galois classes with $\pi$ gives a bijection
$\mathrm{ShaOne}(B)\to\mathrm{ShaOne}(H)$. The localization kernel here
uses a trivialization in the geometric adelic points as in
[ConnectedTamagawa](ConnectedTamagawa.md).

These are the lifting properties relevant to the two point indices and
the denominator of connected order in [CentralTamagawaIndex](CentralTamagawaIndex.md).
They are motivated by [vanishing for induced tori](InducedTorusVanishing.md).
The discrepancy of a geometric adelic lift with prescribed Galois boundary
is a cocycle modulo diagonal points of $K$. A primitive corrects the lift
so that its boundary is diagonal. When the prescribed boundary is trivial,
a further correction by a geometric point of $K$ makes the lift invariant.
