# Split logarithms inside the period space

Let \(P\) be a `MatrixPairing` over a number field, with admissible
torus \(T\). The surjection `splitProj` is the composite
\[
 X_*(T)\longrightarrow M\longrightarrow X=M_\Gamma/(M_\Gamma)_{\rm tors},
\]
where \(M\) is the character module of the ambient dual centre. It
intertwines the two twists. Pulling a logarithm on \(X\) back through
this projection and taking its period class defines `splitLog`.
These classes are Galois fixed because the projection factors through
coinvariants.

`matrixExp_splitLog` follows by evaluating on the cocharacters of
\(T\), using `matrixExp_eq_of_eval` and `SplitExponential.eval_atLog`.
Thus on the split logarithms the matrix exponential has image the
identity component of the fixed centre, kernel the periods of the
integral dual of \(X\), and is continuous and open onto its image.
Here the kernel and topology refer to the composite on the space of
logarithms in basis coordinates.

Assume also a reductive ambient matrix model and a diagonal Cartan
of the endoscopic dual. The split exponential belongs to the central
lifts by `lift_iff`, since its restriction to the relative character
module is Galois fixed. For an `EllipticEndoscopy` with a norm marking
on the pairing, `NormMark.periodLifts_atLog` computes the period
class attached to that lift. It is `splitLog` applied to the
logarithm \(\ell\circ\theta-\ell\), with \(\theta\) acting on \(X\).
Indeed, the character of the lift on the quotient torus is obtained
by exponentiating the logarithm pulled back through the relative
presentation. The identity `relativePresentation_v` identifies its
further pullback with precisely this difference on cocharacters.
