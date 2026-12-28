# Projected heights on the regular centralizer

Fix the Iwasawa data, a regular twisted point $s$, and an incident flag
$q$ of type $I$. Write $t_q$ for `flagLift`, $L_I$ for the projection to
the relative orbit weights, and $H$ for the minimal Iwasawa height. For
$x$ in the full adelic twisted centralizer of $s$, `flagHeight` is

$$
\lambda_q(x)=L_I H(t_q x t_q^{-1}).
$$

The quantity is continuous and additive under multiplication of centralizer
elements. `flagHeight_translate` proves the translation formula

$$
 L_I(H(t_q x g)-p)=\lambda_q(x)+L_I(H(t_q g)-p).
$$

These identities are consequences of `flagLeviHom` and the parabolic
height comparison. In `project_adelicLevi_mul`, project first to the dual
of the parabolic character group via `Idempotence.toCharacterDual_height`.
The parabolic Iwasawa height adds the character logarithm under left
translation by an adelic Levi element. The discrepancy at minimal level
therefore belongs to the Levi coroot span, which $L_I$ kills. Continuity
follows coordinatewise from `OrbitCones.continuous_orbitWeight_height`.

For a rational centralizer element, the conjugate by $t_q$ is rational
in the ambient group. The closed subgroup criterion
`rational_mem_adelicPoints_range_iff` then gives rational Levi membership
in `flagLeviHom_rational`. Rational parabolic invariance of the projected
height implies `flagHeight_rational`, so $\lambda_q$ vanishes there.

`flagWeight_centralizer` substitutes the translation formula into
`flagWeight_eq_levi_sum`. Each strict cone is tested at the translated
relative coordinates, with its original sign and flag index. The formula
is pointwise and makes no integrability assertion about an individual cone.
