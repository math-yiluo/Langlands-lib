# Evaluation of the translated sum

This module uses the parity calculation in `SliceParity` for the twisted
centralizer sum in Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8. Take a torsion element $s$ in the component, $T$ a maximal
torus in the connected centralizer and $N$ the normalizer of $sT$ in $G^0$.
Write $\eta_s$ for the character of `SliceSpectrum`.

`SliceNormalizer.twisted_sum` proves that `WeylExchange.sum G 1 R` for the
relevant classes of this component is zero if $\eta_s$ is nontrivial on
$T[2]$. Otherwise its value is

$$
\frac{1}{|N/T|}\sum_{\substack{w\in N/T\\\det(w-1)\ne0}}
\epsilon_{P_{t_w}}(w),
$$

with the fixed points $t_w$ chosen by `SliceNormalizer.exists_fixed`.
The sign uses the positive roots of the connected centralizer at $t_w$.

First, replacing $s$ by $sz$ changes the eigenvalue label $\lambda$ at
weight $a$ to $\lambda a(z)^{-1}$. The inverse translation reverses this
bijection, which preserves pairing and positivity. The character therefore
agrees at any two torsion points of the translate. Each chosen fixed point
$t_w$ is torsion because it is relevant.

The fixed set for a regular $w$ is $t_wT^w$. Each $y\in T^w$ is the
square of a point with displacement $v\in T[2]$. By `SliceSpectrum.weyl`,
the sign at $t_w y$ equals the sign at $t_w$ times $\eta_{t_w}(v)$. If
this character is trivial on two-torsion, the cardinal of $T^w$ cancels
the determinant denominator. Otherwise choose a displacement where the
character differs from one. Surjectivity supplies a point with this
displacement. Translation by its square permutes the fixed points and
multiplies the sign sum by a scalar different from one. This proves
vanishing. `SliceSpectrum.value` records the two cases before summing.
