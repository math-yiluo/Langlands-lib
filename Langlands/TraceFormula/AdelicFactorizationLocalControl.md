# Local support and invariance of factorizable adelic tests

`AdelicFactorizationLocalControlStatement` uses the actual restricted
tensor formula `IsAdelicFactorization` over a number field. At a place
in the finite set of named factors, the projection of the topological
support of the whole test lies in the topological support of that
factor. For left translation by a member of a local subgroup, the whole
test is invariant when the named factor there is invariant. The same
invariance holds for the subgroup at a place outside the finite set,
where the local test is the unit indicator.

`adelicFactorizationLocalControl` bounds ordinary support because a zero
local factor makes the finite product zero. The inverse image of local
topological support is closed by continuity of the place projection,
so it also contains global topological support. For the invariance
claim, local inclusion gives the specified translating element at its
place and the identity at other places. Left multiplication by a
subgroup element preserves membership in that subgroup. Thus the tail
indicator is unchanged, and the named factors are unchanged by the
assumed local invariance and the identity at the other places.

`integratedIsometricAction_leftFixed` applies to an action `π` of a
measurable group `B` (with measurable multiplication) by norm-preserving
continuous linear operators on a complex Banach space, a left-invariant
measure `m` on `B`, and an integrable test `f`. Its hypothesis on the
orbits is that for every vector `x` the orbit map `a ↦ π a x` is almost
everywhere strongly measurable for `m` (`AEStronglyMeasurable`); this is
the premise under which `integratedIsometricAction` is defined, since it
makes the integrand `g ↦ f g • π g x` Bochner integrable. Borel
measurability of the orbit maps alone would not suffice when orbits are
not almost everywhere separably valued. The proof moves the operator
`π k` through the Bochner integral and changes variables by left
translation by `k`. If `f (k * g) = f g` for all `g`, the image of the
integrated action is therefore fixed by `π k`. This is used with local
subgroup elements in the adelic group to control which summands can
contribute when spherical tests vary.

Both assertions are derived from the Library's place projection,
local inclusion, restricted tensor formula, and definition of the
integrated isometric action.
