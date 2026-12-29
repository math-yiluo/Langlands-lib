# Simultaneous compact data for maximal faces

`IsMaximalFaceCompact` records properties of the compact subgroup in the induction data for a fixed maximal split torus and generic cocharacter. These include Iwasawa decompositions at the minimal and all standard parabolics, compatibility with the positive torus for every Siegel setup, and maximal compactness of the pullback to each standard Levi.

`exists_maximalFaceCompact` obtains one such compact subgroup from `exists_mainTermSplittingCompact` in `AdelicTruncatedEisensteinFamilyMainTermCompact`. The proof supplies the other induction data using smoothness of the connected reductive group, a closed matrix realization at infinity, and the differential commutator identity. `IsMaximalFaceCompact.iwasawa` specializes the result to the standard family index of a given maximal face.

## Lower constant terms

If a set $S$ omits exactly one simple root, any strict subset $I$ of $S$ omits at least two. Hence `VanishingLowerConstantTerms.strict` applies the vanishing condition from `MaximalFaceIntegral` to $I$. The lemma `VanishingLowerConstantTerms.below` treats an arbitrary smaller index of the standard parabolic family. The index is finite because it lies in $S$. Converting it to a finite set and composing the unipotent inclusion with the parabolic inclusion identifies the two definitions of the constant term.

Given `CuspidalHeightSectionStatement`, the theorem `IsMaximalFaceCompact.section_mem` applies this vanishing result to a represented eigenrow. The representative is automorphic by `RepresentsEigenrow`. The compact data give the required Iwasawa decompositions and Levi compactness. It follows conditionally that the height section of the maximal constant term belongs to the corresponding inducing forms at every split height.
