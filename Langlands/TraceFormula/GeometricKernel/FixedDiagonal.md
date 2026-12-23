# Translation of the relative diagonal

Fix an orbit index \(J\), an orbit-weight vector \(y\) for \(J\), and
write \(a=\mathrm{fixedShift}(J,y)\). The point `fixedShiftPoint`
represents \(a\) in the positive split component of \(P_J\).
Let \(d\) be the square of the half-modulus of \(P_J\) at this point.
For the relative diagonal of `GeometricKernel.RelativeDiagonal`,
`relativeDiagonal_fixedShift_mul` proves
\[
 D_J^t(ax)=d\, D_J^t(x).
\]
Here the class set, character and test are the same on both sides.
The action must transport the standard data. The character is continuous
and trivial on the rational and canonical subgroups, and the test is
continuous with compact support. For each orbit index, membership in
the class set on the rational parabolic must be invariant under right
multiplication by the twisted rational radical lattice.

## The scalar on each summand

For \(I\subseteq J\), `exists_fixedShiftLift` lifts the same adelic
point to the positive split component of \(P_I\) by `exists_splitLift`.
The equality of half-moduli follows from `standardNestedHalfModulusCompatibility`.
Centrality in the Levi gives `commute_levi_splitPoint` after identifying
the composite of the standard inclusions. The twist fixes \(a\) by
`fixedShift_fixed`, and `character_fixedShift` kills its character.
Thus `kernel_split_mul` gives `kernel_fixedShift_mul` with multiplier
\(d\). The signed dual cutoff stays fixed by `dual_fixedShift_mul`.
For \(I\not\subseteq J\) it vanishes identically. Together these facts
give `relativePiece_fixedShift_mul` for every pair of indices.

## The relative cosets

In `relativePiece_mul_fixedShift` a rational representative of \(P_J\)
is written \(mr\) with \(m\) in its rational Levi and \(r\) in its
rational radical. By `relativePiece_radical_mul`, removing \(r\) from
both \(mr(ax)\) and \(mr x\) contributes the same scalar \(\omega(r)\).
Now \(m\) commutes with \(a\), so the preceding translation identity
applies at \(mx\). The uniform scalar passes through the relative coset
sum by `tsum_mul_left` and then through the finite sum over indices.
The argument establishes a pointwise identity and uses no rearrangement
of the cosets.
