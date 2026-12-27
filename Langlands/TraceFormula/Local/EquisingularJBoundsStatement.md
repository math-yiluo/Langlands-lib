# Analytic reduction for equisingular weighted orbital integrals

`Langlands.TraceFormula.Local.EquisingularJBoundsStatement` isolates the
contribution of the parabolic weight to the analysis of the equisingular
integral of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186. This is a derived statement for the
model in `EquisingularJ`. It allows any continuous character with values
in the complex units.

## Data and unconditional conclusions

Take the characteristic-zero nonarchimedean data, parabolic heights,
Jordan decomposition \(\gamma=u\eta\), full centralizer model, measure on
the height space, compatible Haar and quotient measures, and character
\(\omega\) of `EquisingularJLawsStatement`. Assume that the neutral
centralizer of \(\gamma\) lies in the Levi. Let \(H\) be its rational
points in \(G(F)\), and put
\[
  \pi:H\backslash G(F)\longrightarrow \tilde G(F),
  \qquad Hx\longmapsto x^{-1}\gamma x
\]
in twisted coordinates. Let \(\nu\) be the quotient measure. The character
factor in `weightedOrbit` gives the zero function when \(\omega\) is
nontrivial on \(H\).

* For each compact \(S\), the norm of the descended hull volume is bounded
  on \(\pi^{-1}(S)\). The geometric input is compact containment modulo
  the Levi, as in `EquisingularSupportStatement`. Levi translation shifts
  all heights equally and preserves the volume.
* Multiplying the ambient Haar measure by \(c\geq 0\) and the Haar measure
  of \(H\) by \(d>0\), with compatible measures as in the statement,
  multiplies the integral by \(c/d\).
* If some rational point of the full twisted Levi centralizer has ambient
  image on which \(\omega\) is nontrivial, the integral vanishes for every
  test function.

These three clauses do not assume convergence. The integral in the last
two uses the Bochner integral convention, which gives zero on functions
that are not integrable.

## Sufficient conditions for the analytic estimates

The remaining conclusions hold in each of the following cases.

1. The ambient twisted point \(\gamma\) is semisimple.
2. For every Schwartz–Bruhat test \(f\), the function `weightedOrbit`
   on the quotient, including the character and omitting the hull volume,
   is integrable against \(\nu\).
3. For every compact \(S\), the measure of \(\pi^{-1}(S)\) is finite and
   \(|\omega(x)|\) is bounded on its representatives. For a unitary
   character the character bound holds with constant one.

The conclusions are absolute integrability of `centralizerDensity`,
complex linearity of `equisingularJ`, and a bound
\( |J(\gamma,f)|\leq C_S b \) whenever \(f\) vanishes outside a fixed
compact set \(S\) and \(|f|\leq b\). Properness of the semisimple orbit
map motivates the first case. In general the bound on the hull volume
allows comparison with the character-weighted restriction of a compact
open cutoff equal to one on \(S\). This reduction leaves the verification
of the orbital measure and character estimates in the nonsemisimple case
separate from the analysis of the parabolic weight.
