# Compatible Casimir actions on normalized induction

Müller–Wakatsuki, *Absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, §11, p. 15, use $\Delta=1-\Omega+2\Omega_K$ on each occurring level block. `InducedCasimirStatement` states a version using the actual imaginary actions on the completion and a uniform comparison in place of the numerical constant in (11.1). This file gives definitions and a statement only.

## Directions and signs

`CasimirBasis` strengthens `NormalizedDiscrete.AdaptedFrame` to a basis whose distinguished directions span all velocities of smooth curves in the compact through the identity. Their sum of squares at the identity must be invariant under compact conjugation. In the real basis $Y$ with compact indices $I$ the central signed sum is $\Omega=\sum_i Y_i^2-2\sum_{i\in I}Y_i^2$ and $\Omega_K=-\sum_{i\in I}Y_i^2$. Thus $\Delta=1-\sum_i Y_i^2$. The same sign convention applies to the Levi basis. `squareSumAtOne` uses the right directional derivatives `orbitD` on the infinite factor.

`IsCasimirScalar` evaluates the signed sum on coefficients $\langle y,\rho(g)v\rangle$ at the identity. The row vectors with smooth coefficients against every $v$ must span densely in the given subspace, and the equation is required for all such vectors. Here it is used on the actual discrete isotype of the canonical Levi representation. `HasBlockCasimir` identifies the compact scalar on every vector of the corresponding nonzero induced block. Scalars are real, so complex conjugation in the first variable leaves them unchanged. At a fixed level equal Levi labels have equal Levi scalars, and likewise for compact labels.

## Statement

Given a presented parabolic and `IsImaginaryInducedAction X ρ`, one choice of bases, positive definite parameter form $q$, nonpositive shift $e_P$ and comparison constant $b>0$ must work for all compact open levels inside the adelic compact. With $a=\lambda_\pi$ and $t=\lambda_\tau$ the statement requires $0\le t$, $a+e_P\le t$ and the `SmoothEigenrow` equation with

$$\mu=1+q(\nu)-a+2t-e_P,\qquad \mu\ge1,\qquad 1+a^2+t^2+q(\nu)\le b\mu^2.$$

Here $\nu$ is the real parameter of an imaginary twist. The energy inequality $a+e_P\le t$ expresses nonpositivity of the noncompact squares at zero. Allowing $b$ to depend on the frame and shift suffices for (11.2). The projected frame `normOneTangent ∘ Y` must have the same eigenvalue whenever the representation factors through `normOneEnd`. Factorization at zero is part of the conclusion. Application at other parameters needs the corresponding factorization. This statement does not identify the parameter form with a preassigned Euclidean norm or assert a dimension count.
