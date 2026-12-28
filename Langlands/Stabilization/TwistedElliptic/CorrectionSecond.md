# The second Galois identity on the stable covering torus

`Alignment.Correction.secondZ` computes the Galois conjugate of the first
correction at a geometric point. Use the shorthand
\(Z_\tau(x)=B.Z_\tau(\tau x)\), and similarly for \(V\) and \(W\), using
\(\sigma\tau\) for the action on the input of \(W_{\sigma,\tau}\).
The identity is

\[
 \sigma Z_\tau(x) \cdot W_{\sigma,\tau}(v(x)) \cdot Z_\sigma(\tau x)
 = Z_{\sigma\tau}(x).
\]

The proof first computes the image under the target composite \(r'f'\).
Apply `actT` for \(\sigma\tau\) and expand the action as two successive
actions, applying `actT` for each. The equation `Correction.second`
expresses the resulting ratio of the three \(V\) terms as the image of
\(W\) under \(f'\). Cancelling in the commutative ambient torus gives the
projected identity.

`pow_eq_one_of_rf_eq_one` bounds the exponent of the kernel of \(r'f'\).
The resolution square identifies this map, followed by the ambient
inclusion, with the stable covering map on its maximal torus followed by
inclusions. Thus one may use the kernel exponent of the central isogeny of
the stable cover. For a positive such exponent \(n\), write \(x=y^n\)
using divisibility of geometric torus points. The ratio at \(y\) lies in
the kernel, so its \(n\)-th power, the ratio at \(x\), is trivial.
