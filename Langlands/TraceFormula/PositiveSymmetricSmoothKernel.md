# Positive symmetric smooth tests on prescribed compact sets

`PositiveSymmetricSmoothKernelStatement` chooses a smooth compactly
supported test on a finite-dimensional smooth real Lie group. The group
is Hausdorff, locally compact and sigma-compact. The test is real,
nonnegative and invariant under inversion. It is strictly positive at
the identity and everywhere on the supplied compact set.

The proof puts the compact set and the identity in the interior of a
larger compact set. The smooth support theorem gives a nonnegative bump
with support equal to this interior, so that the bump is positive on the
prescribed points and has compact topological support. Adding the bump
pulled back by inversion preserves smoothness and compact support and
makes the sum symmetric. The real-to-complex inclusion makes this a
member of `smoothCompactKernels`. The construction allows a smoothing
test positive both at the identity and at a prescribed local component
of a rational element.
