# Spreading geometric irreducibility from a model on a principal open

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.AwayModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An affine model of the function field of an integral scheme may be defined only after inverting a nonzero element of the base. The file applies the model argument over that principal open and transports the resulting open back to the original base.

`AlgebraicGeometry.exists_open_geometricallyIrreducible_of_awayModel` takes a domain R and an integral X with f to Spec R locally of finite type and quasi-compact. It assumes that the generic point of X maps to the generic point of Spec R and that the generic fibre is geometrically irreducible. For some nonzero a in R, the model is a domain S with an injection from the localization Rₐ, inducing a locally finite type, geometrically irreducible map on spectra. The generic residue field of X must be a fraction field of S. The conclusion is a nonempty open in Spec R over which the restriction of f is geometrically irreducible.

The compatibility hypothesis `hmodel` identifies the map from R to the generic residue field through the model with the map given by f on global sections followed by evaluation at the generic point. Uniqueness of maps out of the localization upgrades this to agreement over Rₐ. The proof identifies D(a) with Spec Rₐ, transports the fraction-field and generic-fibre data along open immersions, and applies `exists_open_geometricallyIrreducible_of_specModel` on that base.

The result assumes the model, its geometric irreducibility, and the fraction-field identification as inputs. It carries out the model-to-open part of Steps D, E, and F of the first proof of Tag 0559.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/AwayModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
