# Joint continuity of the geometric densities on Cartan Schwartz pairs

Let $G=\mathrm{SL}_2(F)$ for a nontrivially normed locally compact
ultrametric field and let $S$ be `Uniformizer.GroupSchwartz` with a
fixed central character. Equip $G$ with Haar measure $dg$, the diagonal
torus with Haar measure $dt$ giving its unit subgroup mass one, and the
quotient with a compatible Weil measure $dq$ for the split results.

The map from $S\times S$ to the elliptic density
$f_1(x)\overline{f_2(y^{-1}xy)}$ is continuous into
$L^1((dg|_{G_{\rm ell}})\times dg)$. The theorem `continuousDensity_splitMass` gives continuity of the orbital density
into $L^1$ for `splitMass` with any positive height scale $\ell$.
On the measure $dt\times dq\times dq$, `continuousDensity_split_multiplier`
proves the same for the orbital density multiplied by the absolute
Weyl discriminant and a fixed measurable complex function $a$ satisfying
$|a|\le 1+v$, where $v$ is the orbital volume weight at scale $\ell$.
The cases $a=1$ and $a=v$ give `continuousDensity_split` and
`continuousDensity_volume`.

The proof combines `norm_groupSchwartz_le` from `SLTwoCartanSchwartz`
with the integrable radial products from `SLTwoRadialIntegral`.
For two pairs $f,g$ the difference of the tensors is the sum of the
tensors for $(f_1-g_1,f_2)$ and $(g_1,f_2-g_2)$, with conjugation in
the second variable. Thus the product of the two radial bounds is
multiplied by `pairBound`, given by

$$
p_r(f_1-g_1)p_r(f_2)+p_r(g_1)p_r(f_2-g_2).
$$

This factor tends to zero as $f$ approaches $g$. Order five suffices
on the elliptic locus and order four on the split locus. In the latter
case `integrable_withDensity_iff` moves the factor $|D|(1+v)$ onto the
majorant for the product measure. Each conclusion follows by
`ContinuousDensity.of_majorant` from `SchwartzPassage`.
