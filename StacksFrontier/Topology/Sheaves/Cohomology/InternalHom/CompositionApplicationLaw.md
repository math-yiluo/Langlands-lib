# Composition against application for the derived internal Hom

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.CompositionApplicationLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with the standing assumptions of the file: `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, additivity of the sheaf tensor product in each variable, and existence of the total tensor complexes. Write ⊗ for the derived tensor product `derivedTensor` on D(𝒪_X), α for `derivedAssociatorHom`, cmp for the composition `derivedSheafHomComposition` (Tag 0A8V) and ε for the application `derivedSheafHomCounit` (Tag 08J8).

## Main result

`derivedSheafHomComposition_whiskerRight_comp_derivedSheafHomCounit_model`: for complexes P, J, I of 𝒪_X-modules with J and I K-injective, on their classes in D(𝒪_X),

  (cmp ⊗ 1) ≫ ε_{P,I} = α ≫ (1 ⊗ ε_{P,J}) ≫ ε_{J,I},

that is, applying a composite is applying the two factors in turn.

## Steps

- `homComparisonSpace B C` is the comparison σ : Q(SheafHom•(B, C)) ⟶ RSheafHom(QB, QC) (Tag 08DM).
- `derivedSheafHomCounit_homComparison_curry`: for f : A ⟶ SheafHom•(B, C), (Q f ⊗ 1) ≫ (σ ⊗ 1) ≫ ε = t ≫ Q(curry f), where t : QA ⊗ QB ⟶ Q(Tot(A ⊗ B)) is the canonical map (`toTensor`, Tag 06YU). The case f = 1 is `derivedSheafHomCounit_homComparison`: (σ ⊗ 1) ≫ ε = t ≫ Q(ev). Neither needs a hypothesis on the complexes; the proof passes through a K-flat resolution of B.
- `homComparison_derivedSheafHomComposition`: (σ_{J,I} ⊗ σ_{P,J}) ≫ cmp = t ≫ Q(curry of the double contraction) ≫ σ_{P,I}; `derivedSheafHomComposition_eq_ofBifunctor` unfolds cmp to the ringed-site construction.
- `associatorTot` is the associator of total tensor complexes, which `associatorTot_tensorComplexSection` evaluates on local pure tensors. `curryHomEquiv_curryHomEquiv_doubleContraction_space` shows that the double contraction, curried twice (Tag 0A90), is this associator followed by 1 ⊗ ev_{P,J} and ev_{J,I}; `Q_map_curryHomEquiv_curryHomEquiv_doubleContraction` is its image in D(𝒪_X).
- `toTensor_naturality_right`, `derivedAssociator_toTensor_tot` and `derivedAssociatorHom_naturality_left_middle` are the naturality and associativity identities the assembly needs.

The main result follows from a general descent lemma for an arbitrary bifunctor, imported under the private alias `comp_app_descent`: σ_{J,I} and σ_{P,J} are isomorphisms because J and I are K-injective, so the identity can be checked after composing with them, where the steps above compute both sides.

## Watch for

The opening of the module docstring states the law for arbitrary objects K, L, M of D(𝒪_X); the file proves it only for classes of complexes with the second and third K-injective.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/CompositionApplicationLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
