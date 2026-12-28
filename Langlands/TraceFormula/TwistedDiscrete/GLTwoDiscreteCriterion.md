# A discrete trace-class criterion for GL₂ over a number field

Let $F$ be a number field. The group is $G=\mathrm{GL}_{2/F}$, with its diagonal torus, upper triangular Borel and standard adelic maximal compact. The quotient is the canonical automorphic quotient by the rational points and the restriction-of-scalars split centre. The action considered here is the ordinary discrete part of the right regular action.

`GLTwo.inductionData` uses the identity matrix representation with smooth relative dimension given by the cardinality of the matrix index pairs. The commutator law is `adelicDifferentialCommutator_of_smooth`. These choices specialize `ProperLevi.InductionData` intrinsically over $F$.

`GLTwo.canonicalTraceClass` assumes `InducedFormSmoothStatement`, `HeightSectionAutomorphyStatement`, an `AdaptedFrame` for the infinite factor of this compact and `HasNonzeroSplitGradient` for that frame at the upper Borel. It proves that convolution by every integrable adelic test function on the discrete part is trace class. The gradient hypothesis concerns the first derivatives on the projected frame and includes existence of the associated flows. The theorem does not construct this gradient.

The proof specializes `canonicalTraceClass_of_nonzeroSplitGradient`. The decreasing cocharacter of `GeneralLinearStandardFamily.family` fixes the choice of positive roots. `GLTwo.simpleRoots` identifies the simple roots as a singleton by reducing `simpleRelativeRoots_eq` to the range of a function on $\operatorname{Fin}(2-1)$. The standard family theorems `isIwasawaCompact_p` and `isMaximalCompactSubgroup_levi` provide the Iwasawa property at the Borel and maximal compactness in every standard Levi.

`GLTwo.nonempty_countedSpectrum` then applies `nonempty_countedSpectrum_iff_canonicalTraceClass` at the specified smooth dimension. It gives a single frame with polynomial spectral counting at every compact open finite level. The frame given by this equivalence need not be the input frame.

These are derived specializations of the rank-one criterion and the general linear standard family constructions.
