# The sign and projected height on rational parabolic cosets

`Langlands.TraceFormula.TwistedParabolic.truncationStatement` proves
[TruncationStatement](TruncationStatement.md). It identifies the standard
parabolic subsets, sign exponent and strict cutoff in the geometric diagonal
of Labesse–Waldspurger (`labesse-waldspurger-2012-friday-morning-seminar`,
`1204.2888.tex`, SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9516–9519). The upper level is the full twisted group, as in the correction
to the translation formula at lines 17403–17404. The proof uses no translation
formula or convergence result.

The theorem [`based`](BasedProof.md) supplies a based action for the automorphism
at the given rational point $\delta_0$. Compose the two order isomorphisms of
[`rational`](RationalProof.md). An orbit subset $I$ with union of roots $J$ first gives
the stable standard parabolic $P_J$, then its rational normalizer in the
twisted space. By stability this subset is $P_J(F)\delta_0$. The composite
transfers finiteness from the orbit index, equipped with `indices`, to the
actual parabolic subsets.

Choose reflection data from [`projection`](ProjectionProof.md). At the empty ordinary
index, `Standard.parabolicStructure` identifies the minimal parabolic map
as a parabolic inclusion. Apply `AdelicGroupPoints.parabolicIwasawaStatement`
and retain the `IsIwasawaCompact` property of the resulting subgroup $K$.
At the empty orbit index, [`cutoffStatement`](CutoffProof.md) gives the bijectivity of character
restriction needed to define the minimal height. The same $K$ works for all
indices, and the proofs of this bijectivity agree by proof irrelevance.

The full simple system $\Delta$ is stable since the based action permutes it.
For each $I$, apply the fixed direct sum of `ProjectionStatement` at this upper
level. With $A_J$ and $A_\Delta$ denoting `fixedA` at the indicated levels and
$W$ denoting `fixedRelative` from $J$ to $\Delta$, this gives
$$
A_J=A_\Delta\oplus W,\qquad
\operatorname{exponent}(I)=\dim W=\dim A_J-\dim A_\Delta.
$$
The first dimension equality is the orbit count in `ProjectionStatement`.
The second follows from `Submodule.finrank_sup_add_finrank_inf_eq` since the
intersection is zero.

Let $L$ be the tuple of complementary orbit weights. Its restriction to $W$
is bijective, so $\pi=(L|_W)^{-1}\circ L$ fixes $W$ and satisfies $L\pi=L$.
For a rational representative $r$, adelic point $x$ and parameter $p$, set
$v=H_0(rx)-p$. The two representative formulas of `CutoffStatement` give
$Lv$ and the strict twisted test on $v$. The former equals $L(\pi v)$.
Since $\pi v\in W$ has exactly these coordinates, the cone comparison in
`ProjectionStatement` identifies the latter with the ordinary strict dual
cone `ArthurRelative.tauHat` at $\pi v$. Both formulas thus hold for every
representative of the same rational coset.
