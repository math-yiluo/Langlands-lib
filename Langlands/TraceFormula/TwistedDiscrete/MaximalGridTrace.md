# Joint scalar heights on maximal parabolics

`HasJointHeightModes` asks, for one standard parabolic and one finite
level, for a common space of normalized scalar height profiles of all
represented discrete eigenrows in the window $|s|\le R$. Its dimension
is to be at most $C R^k$ for $R\ge 1$. The constant terms are unrestricted
on smaller faces. Restricting to rows with those terms zero gives
`HasPolynomialCorootModes` by `HasJointHeightModes.cuspidal`.

For a fixed face $Q$, suppose this common space exists for every maximal
parabolic omitting a simple root outside $Q$. For a fixed cutoff select
these spaces simultaneously and apply `MaximalHeightGridStatement` to
the continuous rational representatives. Its product estimate gives a
single space at $Q$ of dimension at most
$$
  \prod_j C_j R^{k_j} = \left(\prod_j C_j\right) R^{\sum_j k_j}.
$$
This proves `HasJointHeightModes.of_maximal`. The same rows are used at
every maximal parabolic, including rows whose smaller constant terms
there do not vanish.

`lowerFaceModes_of_maximal` then supplies all the scalar inputs in
`LowerFaceTrace`. Only groups of relative rank at least two need these
bounds. `canonicalTraceClass_of_maximal_modes` chooses the compatible
compact and the coroot counting frame and applies that module's rank
induction. This is a derived reduction conditional on the full maximal
scalar estimates, the grid statement, the two radial statements, and
the smoothness, boundary, cuspidal section and cutoff integrability
hypotheses in its signature.
