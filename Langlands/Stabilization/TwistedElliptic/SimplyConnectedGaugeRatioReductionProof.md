# From one absolute volume to the equal-dimensional ratio

`simplyConnectedGaugeRatioReduction` proves the implication in
[SimplyConnectedTamagawaOne](SimplyConnectedTamagawaOne.md). The arithmetic
input is `SimplyConnectedTamagawaOneStatement`. It supplies one level and
one fundamental domain for each simply connected group.

## Recovering the strip mass

Fix a level \(a\) of dimension \(d\) on a simply connected group \(A\).
Let \(b\) be the level supplied by the hypothesis for \(A\). Both levels
carry bases of the same rational Lie algebra. Comparing their cardinalities
with its dimension gives `GaugeLevel.dim_eq`, so \(b\) also has dimension \(d\).

For a semisimple group the rational character group is trivial by
`IsSemisimple.subsingleton_rationalCharacters`. The empty family is a
character basis, since both the source and target in the basis condition
have a single element. Its logarithmic strip is the whole adelic group
and the character torsion has order one. Thus the strip identity reduces
to \(t_b=m_b(D)\) for the given rational fundamental domain \(D\), where
\(m_b\) denotes the pushforward to the adelic group. The hypothesis gives
\(t_b=1\).

## Normalizing each level

Write \(U_s=\prod_{p\in s}u_{p,d}\) for the product of the additive closed
unit ball masses and \(c_F\) for `unitBallCovolume F`. Let \(M_b=m_b(K_b)\)
and let \(L_{b,p}\) be the local slice mass of the rectangle \(K_b\).
The absolute product hypothesis gives
\[
 \prod_{p\in s}\frac{L_{b,p}}{u_{p,d}}\longrightarrow M_b c_F^d.
\]
The global mass \(M_b\) is positive because \(K_b\) is a compact
neighborhood. By [fixed-group independence](RationalGaugeIndependenceProof.md)
the ratio \(V_a(s)/V_b(s)\) of the two finite volumes tends to one.
`GaugeLevel.normalized_limit` multiplies these two limits after dividing
the first by \(M_b\). Indeed, since \(t_b=1\) and \(V_b(s)>0\),
\[
 \frac{V_a(s)}{V_b(s)}\,\frac{1}{M_b}
 \prod_{p\in s}\frac{L_{b,p}}{u_{p,d}}
 =\frac{V_a(s)}{U_s}\longrightarrow c_F^d .
\]

## Canceling the common normalization

The same limit holds for a level on any other simply connected group of
dimension \(d\) over \(F\). The discriminant is nonzero, hence \(c_F^d>0\).
Taking the quotient of the two limits gives one. At each place the
additive closed unit ball is a compact neighborhood of zero, so \(U_s>0\)
for every finite \(s\). It cancels exactly in the quotient. This argument
requires no convergence of the products \(U_s\) themselves.
