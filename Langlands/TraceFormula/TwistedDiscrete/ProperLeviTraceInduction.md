# Induction on relative semisimple rank for the discrete trace estimate

Fix a number field $F$. The size of the simple relative root set of a standard parabolic family measures its rank. The induction concerns the canonical discrete trace estimate on the group of that family.

## Passing to the inducing group

`exists_lowerRank_family` constructs a family on the given rational Levi $M$ of a parabolic of $G$ whenever the principal image of the Levi is proper. By `exists_proper_standardLevi_iso`, $M$ is isomorphic to the standard Levi at a proper index $Q$. Transport the intrinsic maximal split torus across this isomorphism. The original generic cocharacter remains generic and the set of simple relative roots is still $Q$. Strict inclusion in the finite ambient set gives strict decrease in cardinality. In particular the induction need not transfer any analytic estimate along this isomorphism.

`ProperLeviTraceClass.induced` applies `InducingParabolic.inducingTrace` to the estimate on $M$. Given the right action at parameter zero, it supplies the Hilbert–Schmidt test property, existence of a counted discrete spectrum and trace-class convolution for compact tests on the full inducing space.

## Rank bounds and induction

`RankOneGradientFrames F` requires minimal gradient frames for standard families of rank exactly one over $F$. Assume these frames, induced-form smoothness and height-section automorphy. `canonicalTraceClass_of_rank_le_one` then applies the subsingleton result in `LowRankTraceClass`. Finiteness of the root set converts the bound on cardinality into the subsingleton condition. A nonempty subsingleton has cardinality one, so frames are needed only in that case. `properLeviTraceClass_of_rank_le_two` now applies this argument on every proper inducing group.

Under the same three hypotheses `canonicalTraceClass_induction` isolates the remaining step in ranks at least two. For a family in such a rank the step must establish the canonical discrete estimate assuming `ProperLeviTraceClass` for its ambient group. Strong induction supplies that hypothesis by applying the strict decrease separately to each rational Levi pair. This is a reduction and leaves the higher-rank analytic step open.

These results follow from transport of the simple relative roots, the low-rank trace estimate and the induced trace theorem.
