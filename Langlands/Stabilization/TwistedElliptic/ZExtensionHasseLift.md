# Lifting Hasse classes through a z-extension

`HasseFinite.surjective_zExtension` concerns a z-extension
\(1\to Z\xrightarrow{i}H\xrightarrow{p}G\to 1\) over a number field
\(F\). Assume a central isogeny \(m:A\to G\) factors as \(p r\) for
\(r:A\to H\). The map on Hasse kernels induced by \(p\) is surjective.

## Global lift

Represent a class on a finite Galois cover. Refine first to contain a
splitting field for the induced torus \(Z\), then to obtain coefficient
lifts through \(m\). Write \(L\) for the resulting field. Exactness gives
a homomorphism \(j:\ker m\to Z\) satisfying \(ij=r|_{\ker m}\).
Applying \(r\) to the lifted coefficients sends their multiplication
defect to its image under \(j\), viewed inside \(H\).

`induced_defect` gives a primitive of the image defect in \(Z(L)\).
`CentralCocycleLift.exists_cocycle_lift_of_isMulCoboundary₂` corrects the
coefficients by the inverse primitive. They then obey the crossed
cocycle law and still project to the prescribed coefficients.
`GaloisCocycle.ofValues` constructs the scheme cocycle. Equality of the
projected Galois values implies equality on all pairs of test points.

## Local triviality

At each completion the image of the lift is a coboundary. To lift a
trivializing cochain, pull the quotient morphism back along that cochain
and choose an affine faithfully flat refinement. Twisting by the resulting
lift gives a cocycle in the kernel. This kernel is the base change of the
induced torus. Its Weil restriction presentation after scalar extension
identifies the relevant coefficient algebra with a finite algebra over
the completion. The semilocal form of Hilbert 90,
`Cocycle.isTrivial_of_weilPresentation_of_semilocal`, trivializes the
kernel cocycle. Triviality descends along the refinement by
`Cocycle.IsTrivial.of_refine_fpqcCover`.

Finally pull the locally trivial lift back to the geometric cover using
an embedding of \(L\) into the algebraic closure. Two maps from that
cover to the initial finite Galois cover induce cohomologous refinements
by `Cocycle.cohomologous_refine_maps`. Thus the projected class agrees
with the original one independently of the embedding chosen.
