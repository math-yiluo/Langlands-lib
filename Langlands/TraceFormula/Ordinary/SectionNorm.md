# The norm of an induced section

`InducingSections.SectionNorm` says that the section evaluations are in
$L^2(\mu)$ and their $L^2$ norms equal the given Hilbert norms. The intended
measure is the image of a compact subgroup measure in the ambient group.
The results also apply to general measures satisfying these assumptions.

Evaluation into $L^2$ is then a linear isometry on the dense subspace of
sections. It gives the integral inner product formula and integrability of
the pointwise inner products. Sections in two models with equal evaluations
almost everywhere have equal norms. In particular a section vanishing on
a set of full measure is zero.

If the inducing group is separable, `UnitaryModel.separable` proves that the
inducing irreducible space is separable. The orbit of its distinguished unit
vector is a continuous image of the group, and irreducibility makes its
closed linear span the whole irreducible space. For an s-finite measure on
a countably generated measurable space, the resulting vector-valued
$L^2$ is second countable. The isometric embedding and density now give
`SectionNorm.separable` for the full induced Hilbert space.

These are derived Hilbert space facts for compact realizations of the
induced operators in Arthur, *A stable trace formula I. General expansions*,
§3, pp. 47–49, (3.14)–(3.15).
