# Translations of the regular flag cutoffs

Fix a rational regular point, a torus model of its centralizer and a
torus section. Let $E$ be the relative real centralizer space. Write
$\rho_{p,x}$ for `parameterDensity` with trivial character, parameter
$p$ and outer variable $x\in G(\mathbb A)^1$. The number
`regularFlagCount` counts all incident rational flags over the standard
twisted parabolic types, including the full group. Each type has only
finitely many incident flags by `FiniteFlags`.

For a flag $q$ of type $I$, its contribution to $\rho_{p+nu,x}(v)$ is
a signed strict cone indicator with argument
$$
 \lambda_q(v) + \operatorname{pr}_I(H(t_q x)-p-nu).
$$
Here $t_q$ is the rational lift and $\lambda_q$ is the map of
`FlagLinear`. Surjectivity from `FlagShift` gives $z_q\in E$ with
$\lambda_q(z_q)=\operatorname{pr}_I(u)$. The change $(n,v)\mapsto
(n+1,v+z_q)$ leaves this term fixed. Summing over the dependent pairs
$(I,q)$ gives `translated_parameterDensity`.

## Support and extrapolation at arbitrary parameters

Choose $u$ so that all positive steps lie in the chamber of the compact
support bound in `ParameterBound`. Boundedness with support in a compact
set is preserved under subtraction and translation. Applying
`TranslatedSum.recover` gives the same property at $p$. Multiplying by
any circle character preserves the norm, so the support set and bound
for fixed section, $p$ and $x$ work for every character. For continuous
characters measurability then gives absolute integrability against any
Borel measure finite on compact sets.

Now take **any** step $u$ and the Haar measure on $E$ from
`CentralizerHaar`. All the samples are integrable. The integral
extrapolation theorem for translated sums applies with every order at
least `regularFlagCount`. The identification of this integral with
`heightWeight` for the trivial character yields
`FlagMeasures.heightWeight_extrapolate` in arbitrary twisted rank.
