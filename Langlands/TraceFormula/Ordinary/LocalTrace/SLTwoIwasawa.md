# Upper Iwasawa decomposition for nonarchimedean SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field. Write
$K$ for the subgroup `integral F` and $B$ for the upper triangular subgroup
`upperBorel F`. Write $|a|_F$ for `normalizedAbs F a`, the scaling of
additive Haar measure, and $\|a\|$ for the given field norm.

`upperIwasawa` proves $\mathrm{SL}_2(F)=BK$. Right multiply by a signed
permutation if necessary to ensure that the last entry of the bottom row
has maximal norm in its row. The row is nonzero, so an integral lower
shear clears its first entry.

`upperEntry` sends an upper triangular matrix to its first diagonal entry
$a$, with inverse given by the other diagonal entry. `upperModulus` is the
character $|a|_F^2$. This formula comes from multiplication by $a^2$ on
the upper root coordinate under conjugation. `upperModulus_integral` proves
triviality on $B\cap K$ using the determinant equation.

These constructions specialize the Iwasawa weight in
`HarishChandraSchwartz.Spherical`. For $g\in\mathrm{SL}_2(F)$ choose $x$
with norm equal to the maximum norm in its bottom row. Then `upperWeight_eq`
gives the weight $|x|_F^{-1}$. Indeed the row norm is right $K$-invariant
and equals $\|a^{-1}\|$ on $B$. The auxiliary `normalizedAbs_mono` compares
the two absolute values by inclusion of dilates of the closed unit ball
and the scaling formula for its positive finite additive Haar mass.
