# The radius of an action trivial near the archimedean identity

The radius selection in `Ordinary.RadiusSelection` simplifies if the canonical
projection to the norm-one subgroup kills a neighbourhood of the identity
in the infinite adelic group. For any connected reductive group with the
smooth model used for `CanonicalInfinitesimalCharacter`, `radius_of_projection`
then puts every nonempty `radiusSet` at the same real parameter, the radius of
`trivialInfinitesimal` in the given Cartan frame. The equality does not assign
that radius a numerical value or assert that the set is nonempty.

Here `augmentation` is the algebra map from the complex enveloping algebra to
ℂ extending the zero Lie map. This construction follows from the universal
property. `trivialInfinitesimal` restricts it to the centre for the infinite
adelic Lie group. The following argument derives the radius assertion from the
definitions of the smooth action and `UnitaryClass.HasInfinitesimal`.

* For any action trivial on an identity neighbourhood, each orbit map is
  locally constant there. Its manifold derivative at the identity vanishes
  (`derivative_zero`). Thus a simple tensor in the complexified Lie algebra
  acts by zero. Tensor induction and then induction on the enveloping algebra
  give scalar action by the augmentation on all smooth vectors
  (`action_augmentation`).
* Inflation through the projection has this local triviality. On the nonzero
  smooth vector supplied by `HasInfinitesimal`, compare central actions and
  cancel the vector. The two characters agree on every central element
  (`infinitesimal_of_projection`). Substitution into the defining radius
  equality gives the result.
