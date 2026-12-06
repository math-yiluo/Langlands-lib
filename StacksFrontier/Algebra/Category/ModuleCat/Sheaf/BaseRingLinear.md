# Linearity of sheaves of modules over a base ring

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.BaseRingLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site with terminal object `T`, and assume the rings of sections of `R` are commutative. `Stacks.SheafOfModules.terminalSectionRingHom` maps `R(T)` to the center of the category of sheaves of `R`-modules. It sends a section to the natural endomorphism of the identity that multiplies local sections by the restriction of that section. The ring identities are checked on sections; commutativity identifies the product in the center with the order of multiplication in `R(T)`.

Given a ring homomorphism `φ : A → R(T)`, `Stacks.SheafOfModules.linearOfTerminalSection` supplies an `A`-linear structure by composing `φ` with this ring map to the center. By `Stacks.SheafOfModules.smul_val_app`, the map `a • g` on a local section has value `φ(a)|_U • g_U(x)`. At `T` this uses `φ(a)` itself (`Stacks.SheafOfModules.smul_val_app_terminal`), because the terminal-to-terminal restriction is the identity.

`AlgebraicGeometry.Scheme.linearOfRingHom` specializes to a scheme `X` with a ring map `A → Γ(X,𝒪_X)`, for a ring `A` in the universe of `X`. Here commutativity of sections is supplied by `AlgebraicGeometry.Scheme.isMulCommutative_ringCatSheaf`, and `AlgebraicGeometry.Scheme.smul_val_app_top` computes the scalar action on global sections. The base ring `A` is part of the supplied data; its linear structure is not selected by a global instance.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BaseRingLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
