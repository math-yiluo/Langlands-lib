# Hilbert–Schmidt kernels from the counted discrete spectrum

For a family $f_z$ of compactly supported adelic tests, `IsEllipticTestFamily` requires a common compact open finite level of left invariance. For each $m\ge 0$, the $m$-th iterate of `ellipticTest` must be jointly continuous in $z$ and the group variable, and supported in a common compact set in the group variable. This set may depend on $m$.

Let $W$ be a closed invariant subspace of the discrete part of a norm-preserving representation $\rho$ with measurable orbits and `CountedDiscreteSpectrum`. For $z=(k,k')$ ranging over the square of a second countable compact space $K$ with Borel probability measure, take the kernel $A_z$ given by `testCompression` of $f_z$ to $W$. Then `CountedDiscreteSpectrum.isHilbertSchmidt_kernel` proves that
$$
  v\longmapsto \left(k\mapsto \int_K A_{k,k'}v(k')\,dk'\right)
$$
is Hilbert–Schmidt on $L^2(K,W)$. This is an internal compact-picture criterion. Identifying a particular induced action with an operator on a subspace of this model requires its own integral formula.

The integrated action bound controls $\|A_z-A_w\|$ by $\|f_z-f_w\|_1$, giving continuity by integration with uniform compact support. At the common level, `FixedSpectrum.traceEstimate` bounds the trace norm by a fixed constant times the $L^1$ norm of one elliptic iterate. This upper bound is continuous in the parameter. Applying the ideal and diagonal bounds in `traceNormBounds` to $I A_z A_z^*$ bounds each finite sum of $\|A_z^* b_i\|^2$ over a Hilbert basis by the product of $\|I\|$, the trace norm bound, and $\|A_z^*\|$. Compactness gives a uniform bound. The result follows from `isHilbertSchmidt_continuousOperatorKernel`.
