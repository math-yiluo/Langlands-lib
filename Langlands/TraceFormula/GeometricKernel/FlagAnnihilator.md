# Vanishing on the common kernel of the flag heights

Fix a regular rational twisted point $s$ and truncation data $D$.
Write $C$ for its twisted centralizer in the norm-one adelic group, and
$\Delta$ for the rational subgroup of $C$. In the namespace
`Langlands.TraceFormula.Ordinary.Truncation.Data`,
`regularCentralizerInclusion` maps $C$ into the full adelic centralizer.
`flagHeightKernel` is the subgroup $N$ of $C$ on which **every** shift
from [FlagHeight](FlagHeight.md) vanishes. The intersection runs over
the stable standard types and their incident rational flags. Continuity
of the shifts makes $N$ closed, and rationality gives $\Delta\le N$.

This construction isolates a character obstruction in the regular
orbital formula of [RegularFlagOrbital](RegularFlagOrbital.md). Suppose
the circle character $\omega$ is trivial on rational points and there
is some $a\in N$ with $\omega(a)\ne1$. Then `centralizerFlagWeight_eq_zero`
gives zero for the inner integral at every truncation parameter and
every outer point, for any compatible orbital measures.

Indeed, the affine cutoff formula shows that right translation by $a$
preserves every cutoff in the signed sum. The density on
$\Delta\backslash C$ is thus multiplied by $\omega(a)$, whereas the
quotient measure is right invariant. The resulting equality forces the
integral to vanish. This identity holds for the totalized Lean integral
and uses no assertion of integrability at shallow parameters.
`regularFlagOrbital_eq_zero` then gives zero for the outer integral.
For a continuous character also trivial on the canonical split subgroup
and a test function, `integrated_regular_eq_zero` deduces vanishing of the
integrated regular class polynomial by uniqueness of continuation from
deep parameters.
