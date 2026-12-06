# Morphisms between schemes glued along opens

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFunctor.Glue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For open immersions f : W ⟶ X and g : W ⟶ Y, `Scheme.gluePairInl_eq_gluePairInr_iff` says that a point of X and a point of Y have the same image in the gluing exactly when both come from one point of W.

Let f′ : W′ ⟶ X′ and g′ : W′ ⟶ Y′ be a second pair of open immersions and w : W ⟶ W′, x : X ⟶ X′, y : Y ⟶ Y′ morphisms with f ≫ x = w ≫ f′ and g ≫ y = w ≫ g′. `Scheme.gluePairMap` is the induced morphism of gluings, given by the universal property; `Scheme.gluePairInl_gluePairMap` and `Scheme.gluePairInr_gluePairMap` (with pointwise forms) say that it restricts to x and y on the two pieces, and `Scheme.gluePairMap_id` says that identities induce the identity.

If y pulls the image of g′ back to the image of g, `Scheme.preimage_opensRange_gluePairInl_gluePairMap` says that the induced morphism pulls the first target piece back to the first source piece, and `Scheme.isPullback_gluePairInl_gluePairMap` makes the square of x with the first legs cartesian; `Scheme.preimage_opensRange_gluePairInr_gluePairMap` and `Scheme.isPullback_gluePairInr_gluePairMap` are the same for the second piece, assuming that x pulls the image of f′ back to the image of f. The proofs move a representative between the two pieces over the common open. Under both conditions, `Scheme.isAffineHom_gluePairMap` shows that the induced morphism is affine when x and y are: affineness is local on the target, the two pieces cover it, and over each piece the cartesian squares identify the restriction with x or y.

The composition law for induced morphisms, announced in the module docstring, is not in this file. The file cites Stacks Project Tags 07RN and 01JA; it does not prove Tag 07RN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFunctor/Glue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.gluePairMap_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
