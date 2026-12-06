# Local lifts and vanishing of sections of a principal zero scheme

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.ZeroSchemeSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a ring `A`, a morphism `f : X ⟶ Spec A` and `c ∈ A`, and let `Z ⊂ X` be the closed subscheme cut out by `c`, with structure sheaf `𝒪_X / c𝒪_X` (`zeroSchemeStructureSheaf`). In the namespace `AlgebraicGeometry.ZeroScheme`, `Sec f c W` is the type of sections of `𝒪_Z` over an open `W`, `proj` the quotient map `Γ(W, 𝒪_X) → Γ(W, 𝒪_Z)`, `resZ` restriction of sections of `𝒪_Z`, and `baseRes f c W` the function `c` restricted to `W`.

- `exists_lift`: every section of `𝒪_Z` is, near each point of its domain, the image of a function on `X`.
- `exists_eq_mul_of_proj_eq_zero`: a function whose image in `𝒪_Z` is zero is, near each point, `c` times a function.
- `exists_germ_sub_eq_mul`, `residue_germ_eq`: two local lifts of the same section have germs at `y` differing by `c` times a germ, hence the same residue in `κ(y)` when the germ of `c` lies in the maximal ideal of `𝒪_{X,y}`.
- `liftOpen`, `lift`: a chosen lift of a global section near each point; `residue s y` is the residue of its germ, and `residue_eq` computes it from any local lift where `c` vanishes.
- `eq_zero_of_forall_coheight_eq_one`: let `A` be a Noetherian normal local domain of Krull dimension 2, `X` integral and normal, `f` a modification (`IsModification f`) and `c ≠ 0`. A global section of `𝒪_Z` that vanishes on a neighbourhood of every point `y` of coheight 1 with `f y` not the closed point is zero.

The last result is proved by dividing the chosen lifts by `c` in the function field. Two chosen lifts differ near a point by `c` times a function, and at the codimension-one points not over the closed point the lifts are divisible by `c` (`mem_stalkSubring_of_eq_mul`); the polar lemma `forall_mem_stalkSubring_of_polar_of_isModification` then makes each quotient regular at its point. So every chosen lift is locally a multiple of `c`, and `s` vanishes locally, hence is zero (`eq_zero_of_locally`). The file cites Stacks Tags 0AXB and 0AXJ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Vanishing/ZeroSchemeSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
