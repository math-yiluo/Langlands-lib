# The strip covolume from the positive centre

For a smooth affine group \(I\) over a number field let \(i:C=I^\circ\to I\)
be the identity component. `hasCovolumes_of_splitComponent` assumes that
\(C\) is reductive and its split components are central in \(I\). It also
assumes finite generation of the rational characters of \(I\) and that
restriction to any split component of \(I\) has torsion kernel and image of
finite index.

## Injectivity on real duals

Let \(a:A\to C\) be a split component. Its composite into \(I\) is still a
split component. Indeed, any larger central split torus in \(I\) factors
through \(C\) by connectedness. It stays closed and central in \(C\), and
maximality there gives the required isomorphism.

The real dual map for \(a\) is surjective by `realCharacterDualTorsionEquiv`
using the connected character restriction theorems for \(C\). The dual map
for the composite is injective by finite index. Factoring the latter map
therefore gives injectivity on real duals for \(i\).

## The section and the volume

`isLogChart_of_isSplitComponent` identifies the positive centre of \(I\)
with its real character dual. Finite generation supplies a lifted basis
modulo torsion and finite torsion. Use the inverse of `LogBox.chart` in
these basis coordinates as a section. Every point so obtained comes from a
central split torus, so it commutes with every rational point and lifts
through \(C\). These properties give a `StripChart` and allow application
of `normOneFiniteVolume_of_identityComponent`.

For a given Haar measure \(m\), `StripChart.exists_eq_chartMeasure` writes
it in this chart using Lebesgue measure and a positive multiple \(a\) of
norm-one Haar measure. If \(c\) is the total mass of the corresponding
norm-one rational quotient for the unscaled Haar measure, it is finite and
nonzero. For every lifted basis and every rational fundamental domain the
strip has mass \(ac\), by `StripChart.chartMeasure_strip` and
`StripChart.haar_normOneDomain`. Thus \(n_I ac>0\) is a covolume in the
sense of `IsCovolume`, where \(n_I\) is the order of character torsion.
