# Comparing proper slices with the discrete trace

`propagation` proves `PropagationStatement`, the X.3.4 step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1, pp. 1241–1242, under the local Fourier inputs of
`ProperSlice`.

Fix the other factors and take the linear form obtained by inserting the
variable factor into the tensor and applying the difference between the
invariant trace and the weighted finite sum of endoscopic forms. By the
comparison for the invariant trace and `sharpFamily`, this evaluates to
the trace difference on every representative at the enlarged level.
`adelicDiscreteDecomposition` and subtraction give semi-finiteness of the
coefficient difference.

On a slice, the common compact types leave only finitely many visible
indices at the given infinitesimal character. `ProperSlice.vanish` rewrites
the trace as the sum over those indices and expands each character by the
slice data. The pairs consisting of a visible index and one of its evaluation
points give a single finite sum. On the joint kernel of the slice orbital
forms the comparison holds by the allowed test hypothesis. Hence
`Ordinary.Spectral.vanishes_on_slice` separates this finite sum from the
orbital densities and proves vanishing on the slice.

The kernel of the insertion form is a submodule, so it contains the sum
of all these slices. Apply the cover to the original local factor and
use independence of the chosen representative once more.
