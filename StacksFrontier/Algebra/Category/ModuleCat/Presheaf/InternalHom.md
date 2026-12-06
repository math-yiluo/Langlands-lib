# The internal hom of presheaves of modules, and its sheaf property

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

Let `O` be a presheaf of commutative rings on a category `C`, and `F,G` presheaves of `O`-modules. For `U ∈ C`, `ORestr` and `restrFun` restrict the rings and modules to `C/U`. The internal Hom `internalHom O F G` has value `Hom_{O|_U}(F|_U,G|_U)` at `U`. Its `O(U)`-module structure `homModule` acts by restricting a scalar to each object of the slice and multiplying in `G|_U`. The restriction `homRestr` along `V ⟶ U` is given by the functor `C/V ⥤ C/U`; the file checks semilinearity and functoriality.

Given a Grothendieck topology `J` on `C`, `IsCompatibleFamily` requires a family of local morphisms indexed by arrows of a cover to agree on every relation of the cover. If the underlying abelian presheaf of `G` is a sheaf, `internalHom_glue` makes restriction `restrictToCover` a bijection onto such families. `internalHom_isSheaf` uses this bijection to prove the sheaf condition for the underlying abelian presheaf of the internal Hom.

For existence, the underlying abelian morphisms glue using the sheaf of homomorphisms of abelian presheaves. The glued map is linear because the linearity identities hold locally and `G|_U` is separated. Separation on the slice also gives uniqueness.

## Watch for

Neither `O` nor `F` is required to be a sheaf. Relations of the cover are used without requiring chosen fiber products in `C`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EM](https://stacks.math.columbia.edu/tag/03EM) | `internalHom_isSheaf` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 4.3.17 | `ORestr` | special case |
| SGA | 3 I 3.1.4 | `restrFun` |  |
| SGA | 3 IV 4.3.17 | `restrFun` | special case |
| SGA | 4 IV 11.2.2 | `restrFun` | special case |
| SGA | 4 Vbis 1.3.7 | `restrFun` | special case |
| EGA | 0 5.4.3 | `multEndoHom` | value of O_X → Hom(F |
| EGA | 0 4.1.5 | `homModule` | partial |
| EGA | 0 4.1.5 | `internalHomObj` | partial |
| SGA | 3 I 3.1.4 | `internalHomObj` | partial |
| SGA | 3 I 4.6.2 | `internalHomObj` | Value clause |
| SGA | 3 VIB 11.4 | `internalHomObj` | more general |
| SGA | 3 I 3.1.4 | `internalHomMap` | partial |
| EGA | 0 4.1.5 | `internalHom` |  |
| SGA | 3 I 3.1.4 | `internalHom` |  |
| SGA | 3 I 4.6.2 | `internalHom` |  |
| SGA | 3 II 4.2.0.4 | `internalHom` | partial |
| SGA | 3 VIB 11.4 | `internalHom` | more general |
| SGA | 4 IV 12.1 | `internalHom` | partial |
| EGA | 0 3.3.2 | `IsCompatibleFamily` | special case |
| EGA | 0 3.3.2 | `gluedHom` |  |
| EGA | 0 3.3.2 | `homRestr_gluedHom` | partial |
| SGA | 4 IV 12.4 | `internalHom_isSheaf` | sheaf property |
| EGA | 0 4.1.5 | `internalHom_isSheaf` | partial |
| SGA | 3 IV 4.5.13 | `internalHom_isSheaf` | special case |
| SGA | 4 IV 12.1 | `internalHom_isSheaf` | partial |
| SGA | 4 IV 12.2 | `internalHom_isSheaf` | Hom_A(M |
| SGA | 4 IV 12.5 | `internalHom_isSheaf` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 27 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
