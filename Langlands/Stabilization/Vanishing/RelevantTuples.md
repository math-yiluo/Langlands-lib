# Relevance on projected fibres

Arthur, *A stable trace formula I. General expansions*, §4, p. 57,
requires local relevance at every place for an endoscopic datum of the
inner form. The parameter coset in §9, pp. 115–117, is formed for the
quasi-split group. `RelevantTuplesStatement` extends the calculation
of [TupleVanishing](TupleVanishing.md) to this distinction.

`InducedDatum` records the global datum, its realized group and transfer
setup at a point of the coset. Local relevance off $V$ is an explicit
input, used in the unramified setting of §6, p. 83. Transfer data and
their canonical normalization on a common z-extension are required
only given relevance everywhere. In particular no global base point is
required when some local group has no image. `Relevant` cuts each
projected fibre down to the parameters relevant to the inner form.

`Restrictions` fixes the auxiliary Levi, coordinates and stable test
space for the fibre and provides restrictions for this relevant subset.
The comparison laws are required for a nonempty subset, under the same
local correspondence condition as in `LeviFibre.Compatible`. The external
image compatibility `images` is used even for a parameter outside the
subset. It says that if the local Levi row matches a given source class,
then there is an image of that class in the ambient endoscopic group.
This is the inclusion of images along the Levi in the construction on
pp. 116–118. It is weaker than specifying the actual lift of the row
and its factor on the whole parameter set.

The conclusion first gives relevance for the whole fibre when there is
a matching tuple. The term evaluates a stable form on the normalized
restricted transfer for a relevant point and is zero elsewhere. It is
also zero if any intermediate Levi fails to correspond locally. The sum
of the terms over a finite union of orbits is zero for every active
rational tuple if $R$ does not come from the inner form. Thus one can
keep the entire parameter coset even if relevance of the individual
ambient data has not been decided in advance.
