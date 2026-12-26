# Minimal Levi sections and rank-one discrete trace class

`IsBoundaryEigenSection` describes a single boundary class $b$ in terms of
normalized induction at parameter zero. Fix a realized action with trivial
character. A vector $z$ must have a continuous section $\varphi$ that is right
invariant by the prescribed finite level and whose restriction to the norm-one
Levi times the compact subgroup represents $b$. The vector is required to be a
smooth eigenrow for the indicated frame and eigenvalue.

`fixed_of_section` uses the graph of the section model and injectivity of
evaluation to pass right invariance to the vector. For an arbitrary family
of such sections, `boundarySection_gram` applies `exists_boundaryPairing`.
The weighted induced pairings are $C$ times the boundary pairings. Multiplying
all vectors by $1/\sqrt C$ gives the boundary Gram matrix exactly. The smooth
eigenrow equations and level invariance are preserved by this rescaling.

`canonicalTraceClass_of_minimalSections` applies this calculation in relative
rank one. The inducing datum uses the group of the minimal standard Levi and
the same maximal compact as the boundary integral. The hypothesis identifies
boundary values with sections through their restrictions. At every compact
open finite level inside the maximal compact it assumes

* an orthonormal family of fixed discrete eigenrows whose closed span contains
  the fixed residual space, together with locally bounded invariant
  representatives,
* a single exponential for each normalized minimal constant term along a common
  positive ray, with positive decay rates $r_j$ bounded above at that level,
* a boundary eigen-section for each value at eigenvalue $s_j+r_j^2$, where
  $s_j$ is the original eigenvalue and the same projected frame is used.

The compactness theorem `compactSpace_normOneRationalQuotient_bot` and the
canonical quotient homeomorphism give compactness of the inducing Levi quotient.
Thus `Ordinary.inducingTests_of_compact` supplies Hilbert–Schmidt tests.
`Ordinary.induced_centre` gives triviality on the positive split centre.
With an adapted frame for a compact infinite subgroup, the Gram calculation
now supplies the realization in `canonicalTraceClass_of_rankOneInducedRows`.
This proves discrete trace class under the given assumptions. The construction
of the residual representatives and the shifted eigen-sections is separate.
