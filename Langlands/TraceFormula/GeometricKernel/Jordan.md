# Rational Jordan decomposition and the coarse partition

Let $G$ be connected reductive over a number field $F$. Use the left
chart $d\mapsto d\delta_0$ of a rational twisted space with
$\theta=\operatorname{Ad}(\delta_0)$. `JordanStatement` asks for the
following assertions for every $F$-automorphism $\theta$ of $G$.

* Every $d\in G(F)$ has a unique $s\in G(F)$ with
  `IsSemisimplePart θ d s`. Thus $s\delta_0$ preserves a Borel pair by
  conjugation over the algebraic closure, and $d=us=s\theta(u)$ with
  $u$ unipotent. Once $s$ is known, $u=ds^{-1}$ is determined.
* Each principal adelic point belongs to exactly one member of
  `Classes θ`. Each member is nonempty, consists of principal points
  and is stable under $d\mapsto g^{-1}d\theta(g)$ for principal $g$.

The second assertion spells out the partition needed to sum the
geometric kernel by rational conjugacy classes of quasi-semisimple
parts. In particular, the indexing sets live in the same adelic group
as the kernel arguments. There is no condition on the order of the
action on the centre in this formulation.

## Source

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4445–4474 for the base point and the rational decomposition,
and 9567–9586 for the classes in the kernel. The partition and
invariance assertions express the consequences of uniqueness and
equivariance in principal adelic coordinates.
