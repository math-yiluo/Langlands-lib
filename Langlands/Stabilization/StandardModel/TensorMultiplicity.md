# Counting selected copies in different simple tensor bases

Arthur, *The endoscopic classification of representations* (2013), §4.6, pp. 225–226, uses the fixed Lie algebra to compare multiplicities in the sign formula (4.6.4) on p. 216. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149, uses the same argument with (5.8.10) on p. 142. `TensorMultiplicityStatement` is a finite-dimensional change-of-basis result for this comparison. A multiplicity space with a chosen basis contributes one copy of the parameter tensor per basis vector. This allows different groupings of equal copies in the two decompositions.

Consider a family of linear operators on one complex vector space, indexed by $P\times\mathrm{SL}_2(\mathbb C)$. Suppose two finite families of `TensorTypes.Label` give bases of that space, with the operators acting in each copy by the product of its simple factors (`Acts`). Using `TensorTypesStatement`, the result gives two conclusions.

1. There is a bijection between the individual basis indices along nonzero entries of the transition matrix. Matched coordinates belong to copies with equivalent parameter factors and equivalent Arthur factors.
2. Assign a complex number to each copy on either side, with equal values across the two decompositions for equivalent parameter factors. The index sets of copies satisfying the reduced sign test `Selected` are equinumerous. This counts copies, even when the tensor dimensions vary.

The second conclusion gives existence of an equivalence of the selected index sets. It does not assert that the coordinate bijection preserves whole copies.
