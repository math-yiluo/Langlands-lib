# Characterizing coherent modules: the implications not ending in coherence

Module `StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme `X`, five conditions on an `𝒪_X`-module `F` are equivalent: (1) coherent; (2) quasi-coherent and of finite type; (3) of finite presentation; (4) on every affine open `U`, `F|_U` is `M^~` for a finite `Γ(X, U)`-module `M`; (5) the same on the members of some affine open cover. This file defines the predicate of (4) and proves the implications (1) ⇒ (2), (1) ⇒ (3), (3) ⇒ (2), (4) ⇒ (5) and (5) ⇒ (2). The implications into (1), (2) ⇒ (4), and the assembled equivalence are in other files.

## Main definitions and results

- `IsFiniteTildeOn F U hU`: there is a finite `Γ(X, U)`-module `M` with `F|_U` isomorphic to the pullback of `M^~` along `U ≅ Spec Γ(X, U)`.
- `isFiniteTildeOn_of_finite_specModule`: for `F` quasi-coherent, `IsFiniteTildeOn F U hU` holds as soon as the module `specModule F hU` is finite.
- `isQuasicoherent_isFiniteType_of_isCoherent`: (1) ⇒ (2).
- `isFinitePresentation_of_isCoherent'`: (1) ⇒ (3).
- `isQuasicoherent_isFiniteType_of_isFinitePresentation`: (3) ⇒ (2), from the quasi-coherent data of a finite presentation.
- `exists_affineOpenCover_isFiniteTildeOn`: (4) ⇒ (5), using the cover by all affine opens.
- `isQuasicoherent_of_cover_isFiniteTildeOn`, `isFiniteType_of_cover_isFiniteTildeOn`, combined in `isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn`: (5) ⇒ (2). Quasi-coherence comes from a presentation of `M^~` restricted along open immersions; finite type from finitely many generating sections of `M^~` (`exists_finite_generatingSections_tilde`) pulled back to each member of the cover.

## Watch for

- None of these results assumes `X` locally Noetherian; they hold on any scheme.
- `IsFiniteTildeOn` is the library's own predicate; it only asserts that some isomorphism exists.
- Coherence in (1) is `F.IsCoherent`, the class `SheafOfModules.IsCoherent` of the root namespace, defined in the library and not in Mathlib; the notes also name a second library predicate, `Stacks.SheafOfModules.IsCoherent`.

## References

Tag 01XZ, Tag 01BW, Tag 01PB, Tag 01BG; the notes also name Tag 01Y1.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentTFAE/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
