# Vanishing of Arthur's limit for characters nontrivial on the centralizer

`Langlands.TraceFormula.Local.ArthurVanishingStatement` is the Remarque of
Mœglin–Waldspurger II.1.2, p. 186: \(J^{\tilde G,\mathrm{Art}}_{\tilde M}(\gamma,
\omega,f)=0\) if \(\omega\) is not trivial on all of \(Z_M(\gamma;F)\).

## Setting

Take a nonarchimedean local field \(F\) of characteristic zero,
`X : ArthurData θ τ R a T` (module `ArthurWeighted`), a Jordan decomposition
`J` of a rational point \(p\) of the Levi space, a model \(C\) of the twisted
centralizer of \(p\) in \(M\), and a character \(\omega\) of \(G(F)\). The
full twisted centralizer \(Z_M(\gamma;F)\) is the set of \(z\in M(F)\) with
\(z^{-1}p\,\tau(z)=p\).

## Statement

Suppose some \(z\in Z_M(\gamma;F)\) has \(\omega(z)\neq1\), where \(z\) acts
through the Levi embedding. Then for all rank-one data `Q`, Haar measures
\(dg\), `OrbitMeasure`s \(m\) for `X.stabilizer C` and Schwartz–Bruhat tests
\(f\):

1. `X.arthurSum J Q C m ω f t = 0` for every \(t\) in the torus, on the root
   walls as well;
2. if moreover \(\chi_\alpha\neq0\) for every nonzero restricted root
   \(\alpha\), then `X.arthurWeightedJ J Q C m ω f = 0`.

No continuity of \(\omega\) and no convergence is assumed. A non-integrable
density has integral \(0\) by convention, so item 1 holds for every term.

## Mathematical origin

The Remarque of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, printed p. 186
(`moeglin-waldspurger-2016-twisted-stabilization-1`), says that this is
checked directly. The argument behind item 1 is as follows; it is an internal
consequence.

Each term `perturbedJ` is an integral over
\(M_\gamma(F)\backslash G(F)\). Left translation by \(z\) preserves the
three ingredients of the density:

- **the orbit:** \(z\) commutes with the central, \(\tau\)-fixed
  \(\operatorname{cen}t\) (`ArthurData.conj_cen_mul`), so it fixes
  \(\operatorname{cen}t\cdot p\);
- **the weight:** `ArthurData.weight_mul`;
- **the quotient measure:** \(z\) normalizes \(M_\gamma(F)\), and a power of
  \(z\) lies in \(M_\gamma(F)\) because the twisted centralizer of \(p\) in
  \(M\) has finitely many components. Hence the modulus of conjugation by
  \(z\) on \(M_\gamma(F)\) is \(1\).

The character is multiplied by \(\omega(z)\). Thus each integral equals
\(\omega(z)\) times itself, and so vanishes. For item 2, the sum vanishes
identically near \(1\), and the filter `𝓝[offRootWalls R a F X.χ] 1` is
nontrivial (`ArthurApproachStatement`), so its `limUnder` is \(0\).

The analogue for `ParabolicHeights.equisingularJ` is the vanishing item of
`EquisingularJLawsStatement`.

This file states the result and does not prove it.
