# Local weights and adelic test functions

`localWeight_eq_comp_ofPlace` compares the norm-one component of the weight
with the weight on the adelic local insertion. Their arguments differ by a
positive central point on which the weight is trivial. The archimedean
construction takes a smooth compactly supported nonnegative kernel in a
specified neighbourhood. Positivity of its convolution at the product of two
positive points follows from positivity on an open set of integration.

The tensor convolution formula integrates the archimedean factors over the
slice above a compact open finite subgroup on which the first finite factor is
the indicator. Its hypotheses express left invariance of the second finite
factor under that subgroup. For the resulting test with two prescribed local
factors, `twoPlaceExterior` is the product of all remaining factors. Inserting a
point at either of the two places leaves that exterior function unchanged by
the restricted-product coordinate formulas. These identities are the
character-weighted test construction's versions of the adelic tensor and
two-place factorizations.
