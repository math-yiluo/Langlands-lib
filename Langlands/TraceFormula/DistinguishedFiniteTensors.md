# Finite tensor tests with one varying local factor

The module `Langlands.TraceFormula.DistinguishedFiniteTensors` concerns
finite adelic test functions that are tensors of local Schwartz–Bruhat
functions at a finite set `s` of finite places and of the integral
indicator elsewhere, when the factor at one place of `s` varies and the
others are fixed.

## Ordinary side: `OrdinaryPlaceTensorLevelStatement`

Let `K` be a number field, `r ≥ 0`, `s` a finite set of finite places of
`K` and `place ∈ s`. Let `F` be a `p`-adic field (`PadicField p`) with a
ring isomorphism `eF : K_place ≃ F` that is continuous in both directions,
and let `e = localFieldGL K r s place F eF …` be the induced topological
group isomorphism `GL_{r+1}(K_place) ≃ GL_{r+1}(F)`. For each `w ∈ s` let
`f w` be a Schwartz–Bruhat function and `U w` an open subgroup of
`GL_{r+1}(K_w)`. Assume

* every `U w` is compact;
* for every `w ≠ place`, `f w` is bi-invariant under `U w`.

Let `J = placeTensorLevel K r s U`, the open subgroup of the finite adelic
points of the group scheme `GL_{r+1}` over `K` whose coordinates at `s` lie
in `U` and whose other coordinates are integral. The statement asserts:

1. `J` is compact;
2. for every Schwartz–Bruhat function `h` on `GL_{r+1}(F)` whose pullback
   along `e` is bi-invariant under `U place`, the finite adelic test
   `placeTensorTest K r s place F eF … f h`, which is the tensor of the
   `f w` for `w ≠ place`, of the pullback of `h` at `place`, and of the
   integral indicator outside `s`, is bi-invariant under `J`.

No invariance is assumed of `f place`, which the tensor does not use.

### Proof

`ordinaryPlaceTensorLevel` proves the statement. Compactness is
`isCompact_placeTensorLevel`. Replace `f place` by the pullback of `h`; all
factors are then bi-invariant under their levels. On the matrix model
`FiniteAdelicGL K (r + 1)`, right invariance of
`GlobalizationTensor.finiteSchwartzTest` under
`GlobalizationTensor.finiteLevel` is `finiteTest_mul_of_mem`. Left
invariance is the private lemma `finiteTest_mul_left_of_mem`: the factors
at `s` are left invariant, and left multiplication by an element that is
integral outside `s` preserves the set of points integral outside `s`.
`pullback_mem_biInvariant_comap`, also proved here, transports
bi-invariance of a Schwartz–Bruhat function along a topological group
isomorphism to the inverse image of the level, here along
`GeneralLinearGroupPoints.finiteHomeomorph` from the finite adelic points
of the group scheme to the matrix model. `isCompact_comapLevel` is the
corresponding statement for compactness of the level.

## Exterior of an updated tensor

For an affine group scheme `G` over `K`, subgroups `U v ⊆ G(K_v)` such that
the tail `finiteTensorTail K G s U` is clopen and the points with all
coordinates in `U` form a compact set, local Schwartz–Bruhat functions
`f v`, a place `place ∈ s` and a Schwartz–Bruhat function `h` on
`G(K_place)`, the theorem
`finiteSchwartzTensor_update_eq_local_mul_exterior` states that for every
adelic point `x`

```
finiteSchwartzTensor (update f place h) (finite x)
  = h (x_place) * finiteSchwartzTensorExterior place f (finite x).
```

The exterior on the right is that of the original family `f`: it is the
product over `s` without `place`, times the tail indicator, so it does not
depend on the factor at `place`. The proof rewrites with
`finiteSchwartzTensor_eq_local_mul_exterior` and observes that the updated
family agrees with `f` away from `place`.

## Use

These statements provide, for a family of global test functions that
differ only at one place, a common compact open level and a common
complementary factor, as required when comparing traces of such a family
(Arthur–Clozel 1989, Ch. 1, §4; Henniart–Lemaire 2011, II.6).
