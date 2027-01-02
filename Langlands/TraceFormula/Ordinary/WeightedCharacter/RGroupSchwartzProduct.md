# Uniqueness on elementary tensors

`CentralSchwartz.ProductStatement` concerns the space `CentralSchwartz.Product`
for two topological groups with compact open levels, independent subgroups
and characters, positive majorants and nonnegative heights. Each height
satisfies `IsCentralHeight` for its subgroup. This means continuity,
invariance under left multiplication by that subgroup, bi-invariance
under some compact open subgroup and containment of each sublevel set
in the subgroup times a compact set.

Two continuous complex-linear maps from the product space to a Hausdorff
locally convex target coincide if they agree on all elementary tensors.
The target is a complex topological vector space, locally convex over
$\mathbb R$. In particular, any two continuous linear forms $l,m$ on the
respective factors have a unique continuous product functional $T$ with
$$
T(f\otimes g)=l(f)m(g).
$$

This internal result combines the partial evaluation of
`CentralSchwartz.SliceStatement` with the uniqueness principle of
`WeightedCharacter.CentralSchwartzExtensionStatement`. The argument for
compact support modulo the subgroup is the finite row calculation of
`Ordinary.LocalTrace.HeckeTensorSpan`, applied to the Schwartz slices on
two possibly different groups. The result allows character identities
proved on the product tests of Arthur, *A stable trace formula III*, §6,
to determine a continuous linear functional on the full product Schwartz
space. In the case of the conjugated second test this uses surjectivity of
conjugation onto the space for the inverse character.
