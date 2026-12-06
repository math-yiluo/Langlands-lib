# Universal injectivity of sections from a free comparison on a fibrewise open

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeMapSectionsInjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be a flat morphism of affine schemes, locally of finite presentation, with geometrically integral fibres. Let F be a quasi-coherent module of finite type on X, and let α be a map to F from a direct sum of r copies of the structure sheaf. Suppose that α is an isomorphism on an open W of X that surjects onto S. Then `universallyInjective_schemeApp_of_isIso_on_open` proves that the map of global sections of α is universally injective over Γ(S, ⊤): it stays injective after tensoring with any Γ(S, ⊤)-module. The Lean file cites Stacks Tags 05IA and 05CL for the two halves of the argument.

Write R = Γ(S, ⊤) and A = Γ(X, ⊤). Then R → A is flat and of finite presentation, and its spectrum map has geometrically integral fibres, because it is isomorphic to f. The sections of F are finite over A, and the sections of the free sum are identified with Aʳ (the private `freeSectionsIso`). Take a prime q of A and let 𝔯 = q ∩ R. The extended ideal 𝔯A is prime: it is the generic point of the fibre over 𝔯. Its point lies in W, since it specializes to every point over 𝔯 and W meets that fibre. At this point the map becomes bijective after tensoring with the residue field. Also, F is flat over S at this point, since its stalk there is free. The public lemma `flat_localizedModule_sections_of_isFlatOverAt` restates such flatness for sections. For affine opens V of S and U ⊆ f⁻¹V of X and a point z of U where F is flat over S, it makes the localization of Γ(U, F) at the prime of z flat over Γ(S, V). The library's form of Tag 05IA then makes the map, localized at 𝔯, universally injective over R.

Tag 05CL is applied over the primes of A rather than those of R, because Spec A → Spec R need not be surjective. Injectivity after tensoring with any R-module Q is checked at the maximal ideals of A, and each of these lies over a prime covered above.

The file also declares the instances `isFiniteType_coproductUnit` and `isQuasicoherent_coproductUnit` for finite direct sums of copies of the structure sheaf.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeMapSectionsInjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
