# Pasting of base-change morphisms for direct images of modules

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Pasting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g' ≫ f = f' ≫ g` and `h' ≫ f' = f'' ≫ h` be commutative squares of schemes sharing their vertical edge `f'`; `comp_square` gives the commutativity of the outer square. `baseChangeNatTrans_paste` proves that the base-change map of the outer square is the vertical composite of those of the two inner squares, whiskered with the comparisons `Scheme.Modules.pullbackComp` for iterated pullbacks.

The formula `baseChangeNatTrans_comp_square_app` at a module on the upper-right corner is read in this order: split the pullback along `h ≫ g` into successive pullbacks; pull back the first base-change map along `h`; apply the second base-change map at the module already pulled back along `g'`; then combine the pullbacks along `g'` and `h'` inside the final direct image.

To prove `baseChangeNatTrans_paste`, compare adjunction mates: by `mateEquiv_baseChangeNatTrans` the mate of each base-change map is the identification `pushforwardSquareIso` of the composite direct images, and Mathlib's `mateEquiv_hcomp` with the conjugate computations of `pullbackComp` reduces the claim to `pushforwardSquareIso_paste`, the pasting identity for these identifications. That identity is checked on sections: both sides are the same restriction map. This identity does not imply invertibility of the two inner maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Pasting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
