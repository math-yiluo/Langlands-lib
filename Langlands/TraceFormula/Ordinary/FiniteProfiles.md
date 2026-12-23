# Compact profiles and scalar translate estimates

Fix a trace term $T$ on the norm-one group, a set of classes $s$, and the test compacts $D$. A Hecke bound $b$ specifies an open finite level $J$ inside the given compact open subgroup and a finite-dimensional space $E$ of functions on $K_\infty$. Inflate the action by the canonical projection to norm one. `TraceTerm.profileSpace` consists of the vectors $x$ in the closed sum selected by $s$ that are fixed by $J$ and satisfy

$$
  (k\mapsto \ell(\rho(k)x))\in E
  \quad\text{for every continuous linear functional }\ell.
$$

`TraceTerm.FiniteProfiles` asks for finite dimension for each $b$. `DiscreteComponent.FiniteProfiles` asks this of each term at the specified radius. The finiteness condition is an explicit hypothesis. Its validity can depend on the choice of compact subgroup at infinity.

## Passage from the test bound to the trace estimate

An adelic compact subgroup belongs to the norm-one group since each character norm is trivial there. Thus the canonical projection fixes the adelic images of the two compact subgroups. For a test $f$ with bound $b$, the left translation identities of $f$ therefore hold on its restriction. `SelectedTrace.translateSpace_fixed` transfers the finite-level identities to any vector in the translate space. `SelectedTrace.translateSpace_profile` transfers the scalar profiles by finite-dimensional interpolation. This proves `TraceTerm.translateSpace_le_profileSpace`.

Every norm-one test is a restriction. Under `FiniteProfiles` its translate space is finite dimensional, so `hasTranslateEstimate_of_finite` applies with the constant sequence of approximants and zero error. `DiscreteComponent.estimated_of_finiteProfiles` applies this to every term and `DiscreteSystem.estimated_of_finiteProfiles` applies it to the chosen lifts on all components.
