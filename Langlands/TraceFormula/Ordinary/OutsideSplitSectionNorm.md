# A compact restriction norm for the split upper sections

Fix a number field and the upper Iwasawa chart of $\mathrm{SL}_2$ associated
to test compacts with maximal compact at infinity. `sectionPoint` sends a
point of the chart's compact subgroup to the norm-one group using the inverse
of `ambientEquiv`. `sectionMeasure` pushes the compact Haar probability
forward under this inclusion. The measure gives full mass to the image of
`sectionPoint` and is independent of the discrete class and the real twist.

For a class in the image of the torus main term, at any real twist,
`discreteSections_sectionNorm` proves `InducingSections.SectionNorm` for
this probability measure. Each dense section has square-integrable evaluation
with $L^2$ norm equal to the Hilbert norm of the section.
`discreteSections_determined` deduces that a section vanishing on this compact
subgroup is zero. The compact set here is the image of the chart subgroup.
No condition on its inclusion in a prescribed finite level is imposed.

The general calculation `sectionNorm_of_scalar` pulls evaluation back along
a measurable embedding of a second-countable compact space. When the result
is a continuous scalar function times the distinguished unit vector, its
pointwise norm agrees with that of the scalar function. The change of
measure formula for the $L^2$ seminorm therefore gives the assertion from
the scalar norm identity. Here the embedding follows from compactness and
injectivity. The scalar is the restriction of `recover`, so `embed_recover`
proves the required identity.

This is an internal norm calculation for the induced spaces paired with the
outside factors of Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and
Lemma 3.2, pp. 42–45.
