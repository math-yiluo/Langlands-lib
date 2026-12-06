# Modules on a ringed space: tensor product, flatness and stalks

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.FlatModuleSheavesAndStalks.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space; the space, the rings and the modules use one universe.

## Main definitions

- `OXModule.ringSheaf` views the structure sheaf O_X, a sheaf of commutative rings, as a sheaf of rings on the Grothendieck topology of open covers of X; forgetting commutativity preserves the sheaf condition. `OXModule X` is Mathlib's abelian category `SheafOfModules` over it, the category of O_X-modules.
- The instance `monoidalPresheafModules` is Mathlib's sectionwise tensor product of presheaves of O_X-modules, and `OXModule.sheafify` is the sheafification functor from presheaves of O_X-modules to O_X-modules.
- `OXModule.tensorBy F` is the functor G ↦ G ⊗_{O_X} F: tensor the underlying presheaves, then sheafify. `OXModule.Flat F` says that this functor preserves monomorphisms.
- `OXModule.stalk M x` is the stalk Mₓ as a module over the stalk ring O_{X,x}, and `OXModule.FlatStalkwise F` says that every Fₓ is a flat O_{X,x}-module.
- The local instances `sectionModule`, `sectionPresheafModule` and `stalkModule` make sections over an open U modules over O_X(U), and stalks modules over O_{X,x}; they act only inside this file.

## Main results

- `stalkMap_injective_of_isLocallyInjective` and `stalkMap_surjective_of_isLocallySurjective`: a morphism of presheaves of abelian groups on a topological space that is locally injective (resp. locally surjective) for the open-cover topology is injective (resp. surjective) on every stalk.
- `sheafifyUnitPshMap P` is the unit P → sheafify(P) on underlying presheaves of abelian groups; `sheafifyUnitPshMap_eq_toSheafify` identifies it with `toSheafify`, and two instances record that it is locally injective and locally surjective. Hence `sheafifyStalkFwd`, the O_{X,x}-linear map Pₓ → sheafify(P)ₓ, is bijective, and `sheafifyStalkLinearEquiv` is the resulting linear equivalence.
- `presheafTensorStalkFwd M N x` is the O_{X,x}-linear map from the stalk at x of the presheaf tensor product of M and N (carrier `presheafTensorStalkCarrier`) to Mₓ ⊗_{O_{X,x}} Nₓ, sending the germ of m ⊗ n to germ(m) ⊗ germ(n). The helpers `ptsFwd_*` build it: on each open U an O_X(U)-balanced map, compatible with restriction, glued by the colimit property of the stalk; linearity is checked after writing the scalar and the element as germs over a common neighbourhood.

## Watch for

`Flat` asks only that G ↦ G ⊗ F preserve monomorphisms; its docstring calls this equivalent to exactness because the tensor functor is right exact, which the file does not prove. Only the forward stalk map of the tensor product is built, with no inverse. The module docstring and the long comment after it announce the tensor product of two modules, stalkwise Tor₁ and comparison theorems that the file does not contain.

The docstrings cite Tags 01CB and 05ND for the tensor product and flatness; the structure sheaf as a sheaf of rings is EGA 0 4.1.1.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.1 | `ringSheaf` |  |
| SGA | 2 I 1.7 | `_root_.OXModule` | partial |
| SGA | 4 II 6.7 | `_root_.OXModule` | special case |
| SGA | 4 IV 11.1.2 | `_root_.OXModule` | special case |
| SGA | 4 V 3.5 | `_root_.OXModule` | special case |
| SGA | 4 V 6.13 | `_root_.OXModule` | special case |
| SGA | 4 Vbis 2.4.0 | `_root_.OXModule` | partial |
| SGA | 6 II 2.0 | `_root_.OXModule` | Mod for a ringed space |
| SGA | 6 II 2.3.2 | `_root_.OXModule` | Mod(S), special case |
| SGA | 6 III 5.1 | `_root_.OXModule` | special case |
| SGA | 6 IV 2.1 | `_root_.OXModule` | partial |
| SGA | 4 IV 12.4 | `sheafify` | A-module structure on aM |
| EGA | 0 4.1.5 | `tensorBy` | special case |
| EGA | III 6.5.7 | `tensorBy` | (ii), special case |
| SGA | 4 IV 12.7 | `tensorBy` | Functor M ↦ M ⊗_{O_X} F |
| SGA | 4 XVII 4.1.6 | `tensorBy` | special case |
| SGA | 6 IV 2.6 | `tensorBy` | special case |
| SGA | 4 V 1.1 | `Flat` | special case |
| SGA | 4½ Etat_0 6.2 | `Flat` | special case |
| EGA | 0 6.7.1 | `FlatStalkwise` | special case |
| EGA | IV 2.1.1 | `FlatStalkwise` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/FlatModuleSheavesAndStalks/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 30 are kept. The 6 left out are not needed by the results for which the extract is made: `OXModule.Tor1IsZero`, `OXModule.Tor1Stalk`, `OXModule.sheafifyUnitHom`, `OXModule.sheafifyUnit_app_smul`, `OXModule.sheafify_stalk_iso`, `OXModule.tensor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 21 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
