# Local constituents in the outside fixed space

Arthur, *A stable trace formula I*, §3, p. 45, uses the constituents of
local parabolic induction in (3.11) and describes generic irreducibility
after (3.12). The comparison on pp. 47–49 requires relating these local
classes to the global induced action. Here we give a sufficient condition
for this identification in the ordinary branch of `ProperSections`.

`SectionAction.Constituents` realizes a finite multiset of local unitary
classes in a local action. Its labels run over positions, allowing repeated
classes. Each occurrence has an equivariant linear isometric embedding
of the space of its chosen irreducible model. Distinct positions have
orthogonal images and the sum of the ranges is dense. For a singleton,
`Constituents.singleton` proves unitary equivalence to the given class.
The only range is dense by totality and closed because the source is
complete. The resulting surjective isometry retains equivariance.

`SectionFamily.onFixed` uses the local action from `FixedAction` on the
whole outside fixed space of selected sections. The underlying embedding
is the submodule inclusion. `onFixed_localizes` identifies the action on
adelic elements central outside the selected places, including the outside
central scalar.

`ParabolicFactorization.ae_diagonal` assumes the central domain closed,
the global ratios realized as in `ChamberIntertwiners` almost everywhere,
and a decomposition of `onFixed` with the prescribed inducing multiset
almost everywhere. On the regular set of `InducingFamilies` the singleton
lemma identifies the chosen branch with the whole fixed space. Composing
with the inclusion gives the required embedding. Equivariance transports
the localization identity, and `ae_normalized_origin` gives the chamber
normalization on its range. This proves existence of the diagonal model
almost everywhere. The actual decomposition and the regularity of the
inducing families remain hypotheses.
