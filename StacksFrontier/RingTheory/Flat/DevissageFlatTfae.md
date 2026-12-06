# Equivalent flatness tests for a finite free dévissage map

Module `StacksFrontier.RingTheory.Flat.DevissageFlatTfae`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a local ring with maximal ideal `𝔪`, `S` an `R`-algebra (in the universe of `R`) that is flat and projective over `R`, with `p = 𝔪S` prime, and `q` a prime of `S` lying over `𝔪`. Let `N` be a finite `S`-module in an independent universe and `α : Sʳ → N` bijective over `κ(p)`, with cokernel `C`. `Module.flat_localizedModule_tfae_of_projective'` (Tag 05I3) shows that `R`-flatness of `N_q` is equivalent to `R`-flatness of `C_q` together with any one of: universal injectivity of `α` over `R` (test modules in the joint universe), injectivity of `α`, bijectivity of `α_p`, or injectivity of `α_q`.

The criterion of Tag 05FQ for a projective source over a local ring first gives universal injectivity, and the localized cokernel sequence (Tag 058P) gives flatness of `C_q`. Nakayama yields surjectivity at `p`; elements outside `p` act injectively on the free source, so injectivity of `α_p` gives injectivity of `α_q`. Flatness of the localized free source and of `C_q` gives the reverse implication. `Module.injective_of_flat_localizedModule_of_projective` and its variant `Module.injective_of_flat_localizedModule_of_projective_finsupp`, for `Fin r →₀ S` and a fibre hypothesis via `LinearMap.baseChange`, isolate the implication that flatness of `N_q` makes `α` injective. See [Stacks 05I3](https://stacks.math.columbia.edu/tag/05I3).

The module docstring also announces `Module.flat_localizedModule_tfae`, which is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/DevissageFlatTfae.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.flat_localizedModule_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
