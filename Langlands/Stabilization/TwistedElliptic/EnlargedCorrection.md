# Extending the first correction across a central enlargement

`TorusResolution.EnlargedCorrectionStatement` is an internal refinement of the
extension problem in `ToralCorrection`. It allows the toral inputs of
`SpecialFactorTransferStatement` to lie in the enlarged ambient torus. Such a
point may have an original torus part only after a change of base.

Fix two torus resolutions, an alignment, a correction `B`, an induced transport
`φ` on classes and an adelic pair `P` enlarging the source. The assertion asks
for a locally constant family `Z` of homomorphisms over the algebraic closure
from `P.T` to the target stable covering torus. For every geometric point `t`
of `P.T` whose image in `P.H` differs from the image of an original torus point
`x` by a point of the auxiliary central torus, `Z σ` at `t` must equal `B.Z σ`
at `x`. This is the `HasPart` relation of `AlignedPoints`.

The assertion also asks for a `ToralExtension` of `φ` using the enlarged torus
on classes, the original covering projection followed by `P.incl`, and `P.v`.
Its first correction on the class of each geometric adelic point `t` must be
the class of `Z σ` evaluated at `σ t`. Thus the extension includes local
constancy on classes, restriction to `φ.U`, and the second identity with `φ.W`
from `ToralFactorTransfer`. The conditions come from the central overlap of an
`AdelicPair` and the central vanishing condition in `Alignment.Correction`.
