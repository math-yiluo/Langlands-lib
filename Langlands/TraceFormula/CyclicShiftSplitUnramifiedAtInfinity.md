# Split extensions at the infinite places are unramified there

Let `L/K` be a finite extension of number fields. `IsCyclicShiftSplit K L A σ l`
(`Langlands/TraceFormula/CyclicFieldGlobalizationStatement.lean`) says that the `A`-algebra
`A ⊗_K L` is isomorphic to `A^l` with `id ⊗ σ` acting as the cyclic shift. This module proves
that if this holds for the completion `A = K_u` at every infinite place `u` of `K`, then every
infinite place of `L` is unramified over `K`, in Mathlib's sense `IsUnramifiedAtInfinitePlaces K L`
(no complex place of `L` lies over a real place of `K`). This is the elementary fact that a
completely split extension of a local field has all its local degrees equal to one.

## Results

- `range_algebraMap_eq_of_surjective_pi`: for fields `A` and `B` with `B` an `A`-algebra, a finite
  type `ι`, and a surjective `A`-algebra homomorphism `ψ : (ι → A) →ₐ[A] B`, every element of `B`
  lies in the image of `algebraMap A B`. The images of the coordinate idempotents
  `Pi.single i 1` are idempotents of the field `B`, hence `0` or `1`
  (`IsIdempotentElem.iff_eq_zero_or_one`), and every `x : ι → A` is `∑ i, x i • Pi.single i 1`.

- `CyclicShiftSplitUnramifiedAtInfinityStatement`: for number fields `K` (universe `u`) and `L`
  (universe `v`) with `L` a `K`-algebra, every `σ : L ≃ₐ[K] L` and every `l : ℕ`, if
  `IsCyclicShiftSplit K L u.Completion σ l` holds for every infinite place `u` of `K`, then
  `IsUnramifiedAtInfinitePlaces K L`.

  `cyclicShiftSplitUnramifiedAtInfinity` proves it. Suppose an infinite place `w` of `L` is
  ramified, and let `u` be its restriction to `K`, so that `w` lies over `u`. The comparison
  `infiniteTensorMap u : u.Completion ⊗[K] L → ∏_{q | u} q.Completion` is bijective
  (`infiniteTensorMap_bijective`, `Langlands/Global/AdelicFunctoriality/Norm.lean`), so its
  coordinate at `w` is a surjective `u.Completion`-algebra homomorphism onto `w.Completion`.
  Composed with the inverse of the splitting `u.Completion ⊗[K] L ≃ₐ (Fin l → u.Completion)`, it
  is a surjective homomorphism from `Fin l → u.Completion`, so by the first result the algebra map
  `u.Completion → w.Completion` is surjective and `w.Completion` has dimension at most one over
  `u.Completion` (`LinearMap.finrank_range_le`). A ramified place has dimension two
  (`InfinitePlace.IsRamified.finrank_eq_two`), a contradiction. The automorphism `σ` and the shift
  condition are not used.
