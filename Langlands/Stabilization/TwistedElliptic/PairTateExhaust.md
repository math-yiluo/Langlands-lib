# Descent of adelic two-cocycles and detection of norms

Let \(S\) be a torus over a number field \(F\). The degree convention for
`single S` puts adelic degree two in `H0`. For a finite Galois splitting
field \(E\), choose a cocycle in the arithmetic fundamental class.
`twoClass_eq_one_iff` proves that the adelic class `twoClass` of an
invariant cocharacter \(s\) is trivial precisely when \(s=N_{E/F}x\) for
a cocharacter \(x\) at this same level. `twoClass_exhaust` proves that
each adelic class is represented by such an invariant cocharacter at
every sufficiently large splitting level, for any choice of arithmetic
cocycle there. The threshold can depend on the class.

## Passing to a finite level

This extends the descent method of `GlobalTateNakayamaExhaust` to the
finite degree-two comparison in `PairTateTwo`. `Factors₂` means that
both arguments of the cochain can be replaced by any lifts of the same
restrictions to the level. Local constancy gives this property by
`Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂`.
For a cocycle, comparing its equation with first argument in the
restriction kernel to the equation with first argument the identity
shows that the kernel fixes its values. Thus `exists_evalTensor_eq`
lifts those values to finite-level tensors. Injectivity and equivariance
of evaluation reflect the cocycle law, giving `lift_two`. The assertion
about representatives now follows from `twoClass_of_tensor`.

## Descending a norm

A locally constant primitive of a trivial class may require a larger
level \(L\). Choose one containing \(E\) through which the primitive
factors, using `GaloisCohomology.Local.exists_finiteGalois_rightInvariant`.
Write \(j\) for lattice extension and \(m=[L:E]\). Multiplication by
`correction₁` turns the primitive into one for the cochain of \(m j(s)\)
by `two_inflate`. The boundary equation implies that its values are fixed
by the restriction kernel, so `lift_primitive` and `norm_of_tensorBoundary`
give \(N_{L/F}y=m j(s)\). Since \(S\) splits over \(E\), write \(y=j(x)\).
The norm on extended cocharacters is \(m j(N_{E/F}x)\). Injectivity of
\(j\) and torsion-freeness of the lattice allow cancellation of the
positive integer \(m\). The converse is `twoClass_norm`.
