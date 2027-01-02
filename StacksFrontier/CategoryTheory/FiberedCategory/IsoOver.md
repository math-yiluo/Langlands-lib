# Iso Over

Module `StacksFrontier.CategoryTheory.FiberedCategory.IsoOver`.

Let `𝒞` be a category. An *isomorphism over `𝒞`* between two categories over `𝒞` is an
isomorphism in the 2-category of categories over `𝒞` (Stacks 003Y), that is a pair of functors
over `𝒞` which are mutually inverse *on the nose* — not merely up to natural isomorphism. This is
the relation used to define split fibred categories (Stacks 02XW) and split categories fibred in
groupoids (Stacks 04TL), where the source is explicit that isomorphism rather than equivalence is
meant.

## Selected declarations

- `CategoryTheory.BasedCategory.IsoOver` (definition)
- `CategoryTheory.BasedCategory.IsoOver.symm` (theorem)
- `CategoryTheory.BasedCategory.isoOver_iff_nonempty_iso` (theorem)
- `CategoryTheory.BasedCategory.IsoOver.comp_p` (theorem)
- `CategoryTheory.BasedCategory.IsoOver.refl` (theorem)
- `CategoryTheory.BasedCategory.BasedFunctor.ext'` (theorem)

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedCategory/IsoOver.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
