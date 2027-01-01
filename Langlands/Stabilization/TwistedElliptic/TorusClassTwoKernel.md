# Character index as a degree-two kernel order

`TorusClassTwoKernelStatement` concerns a morphism $k:S\to T$ of tori over
any number field $F$. Write $X(U)$ for the rational characters of $U$ and
$C(U)$ for the quotient of its geometric adelic points by its geometric
rational points, with the action `Adelic.classAction`. If the image of
$k^*:X(T)\to X(S)$ has finite index, then

$$
\#\ker\bigl(H^2(F,C(S))\longrightarrow H^2(F,C(T))\bigr)
= [X(S):k^*X(T)].
$$

The cohomology uses locally constant cochains. The induced map is
`(Adelic.classTwoMap k).onH0`, since the coefficient group sits in degree
$-2$. The index on the right is `CentralSequence.characterIndex k`.
Positivity of this natural number expresses finiteness of the quotient.

This internal consequence of `TorusClassTwoDualityStatement` isolates the
character index in `CentralTamagawaIndexStatement`. Under natural duality,
the kernel consists of the characters into $\mathbb Q/\mathbb Z$ of the
finite quotient $X(S)/k^*X(T)$. The formulation also applies when $k$ is
not an inclusion.
