# Represented eigenrows and standard constant terms

Fix the level, the elliptic operator and a real eigenvalue. The submodule
`representedFacePairs` consists of pairs $(x,f)$ where $x$ belongs to the
discrete eigenblock, $f$ represents $x$ in the sense of `RepresentsEigenrow`,
and the constant terms of $f$ at a prescribed finite list of faces vanish.
Keeping both entries allows one to impose further constant term conditions
linearly without choosing representatives. The proofs of closure use linearity
of the actual enveloping action and the almost everywhere formulas for addition
and scalar multiplication in $L^2$.

`standardFaceMap` inserts the evaluated smooth rational function in the top
continuous invariant submodule and takes the family constant term. At a subset
of the simple roots `standardFaceMap_apply` identifies this with the ordinary
constant term by `constantTerm_eq_familyConstantTerm`. For an arbitrary finset
the definition uses the family's `finsetIndex`.

The purpose of `exists_standardFaceOperator` is to let the same eigenvalue
distinguish boundary images from different eigenblocks. Extend the elliptic
operator on smooth infinite slices linearly to all functions on the infinite
group and apply that extension one finite coordinate at a time. On a constant
term of a representative, automorphy supplies smoothness. The extension then
agrees with the slice action, and `sliceEllipticAction_constantTerm` carries
the eigenvalue equation to this constant term. This internal construction
makes no continuity claim about the extension on arbitrary functions.
