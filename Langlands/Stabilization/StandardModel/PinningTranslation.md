# Producing the required roots in a centralizer

Start with a finite-order normalizer preserving the chosen positive chamber. It permutes the simple roots by `ChartWeyl.Data.based`. The simple roots are linearly independent, so `Pinning.prescribe` supplies a torsion torus point whose simple character values invert the scalars in `Pinning.vectors`. Right multiplication by this point yields a finite-order element permuting the chosen vectors exactly.

The original action on characters preserves their restrictions to the slice. Sum the vectors of all simple roots having one specified restriction. The sum is fixed by the corrected element and is nonzero by independence of weight spaces. It has the required weight on the slice. `CentralizerReductive.tangent` puts it in the tangent space of the neutral centralizer, and `RegularSlice.restrict_root` gives nonvanishing of the restricted character. This proves the claimed root occurrence for every simple root.
