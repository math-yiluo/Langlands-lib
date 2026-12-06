module

public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GenericFibreSpreading

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Dense elementary fibrations

Let `X` be a scheme over a field `k` and let `π : X̄ ⟶ T` be a *generic elementary fibration*: a
projective morphism to a normal integral `T` smooth of relative dimension `d - 1` over `k`, with
smooth geometrically irreducible generic fibre of relative dimension `1`, together with an open
`V ⊆ X` embedded in `X̄` over `k` and meeting the generic fibre, and a reduced boundary étale over
`T` at its points over the generic point, some of which exist. Then some nonempty open of `X` is an
elementary fibration over an affine scheme smooth of relative dimension `d - 1` over `k` (SGA 4,
Exposé XI, Proposition 3.3, in its weakest form: some nonempty open, with no condition at a given
point).

## Main results

* `AlgebraicGeometry.IsElementaryFibration.precomp_iso`: elementary fibrations are stable under
  precomposition with an isomorphism.
* `AlgebraicGeometry.exists_dense_isElementaryFibration_of_genericFibre`: a nonempty open
  elementary fibration from a generic one.

## References

* SGA 4, Tome 3, Exposé XI, Proposition 3.3.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Elementary fibrations are stable under precomposition with an isomorphism.** -/
theorem IsElementaryFibration.precomp_iso {U U' S : Scheme.{u}} {f : U ⟶ S}
    (hf : IsElementaryFibration f) (φ : U' ≅ U) : IsElementaryFibration (φ.hom ≫ f) := by
  obtain ⟨Xbar, Z, j, fbar, i, hj, hjf, hsm, hproj, hgi, hi, hZ, hrange, hfin, het, hsurj⟩ :=
    hf.exists_compactification
  refine ⟨⟨Xbar, Z, φ.hom ≫ j, fbar, i, inferInstance, by rw [Category.assoc, hjf], hsm, hproj,
    hgi, hi, hZ, ?_, hfin, het, hsurj⟩⟩
  rw [hrange, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr φ.hom.surjective, Set.image_univ]

end AlgebraicGeometry

end
