# Comparison at cofinal levels for the ordinary and companion traces

`FamilyCofinalStatement` supplies a criterion for the place comparisons
in the supplementary argument of Arthur, *The Endoscopic Classification
of Representations*, §3.5, pp. 161–164, (3.5.9)–(3.5.12), and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, v5, §4.3, pp. 99–100, Proposition 4.3.9.

Fix the simple Hecke family $J$, a label $(t_0,c_0)$, a finite set covering
the nonempty fibres, a simple member with surjective family projection,
and the component forms and critical place at that member. Use the place
expansion with unit weights. Assume trivial central subgroups for the
Hecke tests on the targets and the ordinary isotypic covering property
`HeckeDiscrete.Covers` at the transferred label for every simple datum.

## The place hypotheses

`FamilyTraces.FactorPlaces` requires the following data through each
specified datum and each finite set of places.

* There is a localization whose source levels agree with the given ones
  and which retains at least all the active Hecke data. For each retained
  target the displayed places include its exceptional set, and outside
  them its unit subgroups equal the given levels.
* There are compact coordinates with the volume calibration, and unitary
  local labels occurring in the separate one-place restrictions of each
  global action with nonzero outside fixed vectors over the retained data.
  The initial global label map is irrelevant.
* There are block evaluations, preservation by the source twist, local
  orbital restriction and matching, descent from standards and cuspidal
  charts as in `RowData`. When the distinguished place and member are
  present, the nontrivial supplementary characters have placements for
  the same marking of the rows as in `Rows.Placed`.

## Conclusions

For each ordinary model realization the place hypotheses imply
`HeckeSystem.CofinalRows` on `FamilyTraces.expansion`. The ordinary
weights are the positive simple coefficients times the actual isotypic
multiplicities. For a connected reductive companion target, a unitary
induction and its given negative-space decomposition, there is a choice
of companion models unitarily identifying the actions with the summands.
For this choice the place hypotheses on the enlarged expansion imply
`HeckeSystem.CofinalRows` there as well. The choice is made once for all
levels. The additional summands carry weight $1/4$, corresponding to
$\tfrac18\operatorname{tr}((1-R)I(f))$ for the involution, as in Arthur
§5.2, pp. 265–268, (5.2.12), §5.4, p. 293, (5.4.11), and Mok §6.2,
p. 163, (6.2.10), §6.4, pp. 184–185, (6.4.21)–(6.4.22).

The implication uses `FamilyCofinalLemmas` for selection, tensor products
and companion localization. Existence of the indicated local data remains
an input for each side.
