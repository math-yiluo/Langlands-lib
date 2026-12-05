# Vanishing on nonregular rational classes for cyclic induction

The geometric comparison in Henniart–Herb, *Automorphic induction for GL(n)*,
§7.7, uses test functions supported at a finite place on the locus of regular
elliptic restriction. In the split-centre quotient the averaged upper test
then vanishes on the norm-one conjugates of rational elements whose
restriction of scalars is not regular semisimple.

`inductionBasisAtUniquePlace` extends a rational basis to the tensor product
with the base completion and maps it to the upper completion. The lemma
`restrictionEmbedding_atUniquePlace` checks entry by entry that restriction
in this basis is completion of the rational restriction matrix. Its blocks
are multiplication matrices, and the basis coordinates commute with extension
of scalars.

`cyclicInductionNonregularOrbitVanishing` proves the claimed vanishing for
any averaging measure. A positive point of a split torus has trivial
projection at the finite place. Local restriction therefore sends each
point of the integrand to a conjugate of the completed rational
restriction. Regular semisimplicity is invariant under conjugation and is
reflected by the scalar extension of the characteristic polynomial. The
support condition makes each integrand zero.
