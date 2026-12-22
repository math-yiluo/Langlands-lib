# Polynomial counting from concentration in height sublevels

This module derives a sufficient analytic criterion for counting the discrete rows in the summation of Müller–Wakatsuki, Theorem 11.1, pp. 14–16. The criterion uses the adelic height of a closed matrix embedding of positive rank and the actual canonical quotient. The two quantitative inputs are as follows.

* `HasFrameKernels` at a compact open level requires continuous nonnegative probability densities for Haar measure. At energy $R\ge1$ their supports lie in frame balls with $\sqrt R\,\delta\le1/4$, all their closed supports lie in one compact $V$, and they are bounded by $BR^b$.
* `HalfMassAtHeight` requires at least half the squared mass of each unit discrete eigenrow with absolute eigenvalue at most $R$ to lie in the quotient image of the height sublevel $LR^c$. The vectors in this condition are for the projected directions when applying the criterion. For a compact quotient, the height exhaustion covers the entire quotient at some fixed level, proving this condition with $c=0$.

`AgreesOnNormOne.exists_eigenrowBound` applies `AgreesOnNormOne.card_le` to this compact measurable image. At any point in the image, choose a representative of height at most $LR^c$. By monotonicity of subgroup mass on compact sets and `canonicalSubgroupConjugateGrowth` applied to $VV^{-1}$, the overlap is at most $A(LR^c)^m$ for a fixed $A$ and growth degree $m$. The finite volume of the full quotient bounds the measure of the image. This gives the exponent $b+cm$ for the cardinality of every finite orthonormal family under the cutoff.

`AdaptedFrame.countedSpectrumOfHeight` uses the criterion at each compact open level and the projected density theorem via `AdaptedFrame.countedSpectrum`. It requires a norm-preserving action agreeing with the canonical action on the norm-one subgroup and having continuous infinite orbits. The kernel condition and the general noncompact half-mass estimate remain hypotheses here.
