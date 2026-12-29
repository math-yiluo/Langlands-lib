# Decay and eigensections of an induced boundary

Let $Y$ be an inducing parabolic, with a realized action at the trivial twist. The boundary measure is Haar measure restricted to the fundamental domain of the norm-one Levi, times probability Haar measure on the compact subgroup. `HasDecayingEigenSections` describes a normalized boundary profile $p$ at spectral value $s$. It requires a finite set $P$ of real thresholds and, for each $q\in P$, a rate $0<r(q)<d$ with $s+r(q)^2=q$. For every real $t$ one has

$$
p(y,t)=\left(\sum_{q\in P}e^{-r(q)t} b(q)\right)(y)
$$

almost everywhere in $y$, with the sum taken in boundary $L^2$. The coefficients are restrictions of smooth eigensections of the induced action with eigenvalue $q$ and the prescribed finite level. Outside $P$ the coefficient is zero and the rate can be any positive real number.

## Proof of the decay criterion

`HasInducingRadialExpansion.decay` begins with the pointwise exponential polynomial expansion and coefficient equations in `MaximalFaceRadial`. It assumes `InducedFormSmoothStatement`, `BoundaryRestrictionStatement`, and the two scalar bounds of `HasRadialL2Bound` for almost every $y$. The latter require $p(y,t)$ and $e^{-dt}p(y,-t)$ to be square integrable for $t\ge0$.

1. `HasRadialL2Bound.restrict` in `RadialExpansionBounds` retains only the complex rates $\lambda$ with $0<\operatorname{Re}\lambda<d$. This finite set is independent of $y$.
2. For each retained rate, `HasRadialFormChain.exists_sections` lifts the coefficient recurrence to the induced Hilbert space. Symmetry in `RadialEigenchain` forces all positive-degree vectors to vanish and the rate to be real when the constant vector is nonzero. The graph of the realized action transfers vanishing to the sections themselves.
3. A single linear restriction map from `BoundaryRestrictionStatement` realizes the constant coefficients in boundary $L^2$. For each time the proof compares their finite sum with the scalar expansion on a set of full measure.
4. The fibers of $\lambda\mapsto q=s+(\operatorname{Re}\lambda)^2$ group the surviving modes. Each fiber has common rate $\sqrt{q-s}$. Finite sums in the section graph preserve the level and membership in the smooth eigenblock, including the empty fiber.

This extends the grouping argument of `RankOneRadialModes` to arbitrary inducing Levis under the stated boundary restriction hypothesis.
