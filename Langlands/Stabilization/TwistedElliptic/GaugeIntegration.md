# The two mass formulas for patched rectangles

Let $a$ be a gauge level on $A$ and $da$ a measure of strip covolume $x$.
In `patch_eq_box`, `IsPlacewise.preimage_box` for the full adelic group
identifies the [patched rectangle](GaugeOutside.md) with a box. Its
complementary set is the restriction of the original rectangle. Each
one-place set is obtained by inserting the corresponding test $U_p$ at
$p$ and the identity elsewhere.

Write $M_p(U_p)$ for its mass in the one-place subgroup. In `patch_mass`,
use the [rectangle mass identity](RationalGaugeRectangle.md) for the
original rectangle and the same `BoxMeasures` for the patch. The
complementary mass for the adelic measure of the level is
$a.t/a.\mathrm{volume}(s)$, since the original one-place masses are
positive. Now `IsCovolume.scale_cross` replaces the strip covolume $a.t$
by $x$ and gives

$$ da(\mathrm{patch})=\frac{x}{a.\mathrm{volume}(s)}\prod_{p\in s}M_p(U_p) $$

with masses taken in real numbers.

For three measurable sets $U,V,W$ satisfying `Fibres`, `integrate` proves
$db(V)=dk(U)dh(W)$ using `QuotientIntegrates`. Take the indicator of $V$
and the function $dk(U)\mathbf 1_W$. The latter vanishes off the adelic
image because every element of $W$ has a lift. Over $W$ any representative
is of the form $i(a)y$ for the distinguished lift $y$ by `exact_points`.
The inner integrand is $\mathbf 1_U(ta)$, whose integral is $dk(U)$ by
adelic unimodularity of the connected reductive kernel and Haar uniqueness.
Over the complement of $W$ the inner integrand vanishes. The calculation
uses nonnegative extended integrals before taking real values.
