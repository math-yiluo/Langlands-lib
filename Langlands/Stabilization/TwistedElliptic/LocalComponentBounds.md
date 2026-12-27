# Local component bounds

This module proves the first half of `Components.HasLocalOrders`
(`Langlands/Stabilization/TwistedElliptic/QuasiTamagawa.lean`) for every smooth
affine group scheme `I` over a number field `F`:

```
Components.localOrders_bounds :
  ∀ v, 0 < (localOrders I v).1 ∧ (localOrders I v).1 ≤ (localOrders I v).2
```

At a place `v` with completion `K`, `(localOrders I v).1` is the number of cosets
`I°(K) \ I(K)` (`Components.Image I K`), and `(localOrders I v).2` is the number of
geometric components that are fixed by the absolute Galois group of `K`
(`Components.Fixed I K`). The statement says that the first number is positive and
at most the second. The bound holds over any field `K` over `F`
(`Components.orders_bounds`); reductivity and the number field are not used. This is
the injection `H°(F_v)\H(F_v) → D(F_v)` of Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes* (2001), §1.2, proof of Lemma 1.1, p. 410, where `D` is the
component group of `H`.

## Proof

1. `identityPoints I A` is the image of `I°(A) → I(A)` for an `F`-algebra `A`.
   `mem_identityPoints_iff` characterizes it: a point lies in it exactly when its
   underlying morphism factors set-theoretically through the open and closed
   identity component. The lift is `FiniteEtaleImage.liftOver`.
2. Over fields the range of a point does not change under extension of
   coefficients (`range_affineMap_left`, a point of `Spec` of a field is unique). So
   a point over `A` lies in the identity component exactly when its extension to a
   field `B` does (`affineMap_mem_identityPoints_iff`).
3. `identityPoints_finiteIndex`: over a field `L`, the identity-component points
   have finite index. The proof compares the points with coefficients in `L` with
   the rational points of the base change `I_L` (`GaloisPointComparison.baseChangeCoeffEquiv`).
   The rational identity subgroup of `I_L` maps into `identityPoints I L`
   (`baseChangeIso_inv_comp`), and `finite_rationalComponentQuotient` says that subgroup
   has finite index. Hence `Components.Image I L` is finite (`finite_image`).
4. `toClosure` sends the class of a point over `K` to the class of its extension to
   the algebraic closure of `K`. It is well defined and injective by step 2
   (`toClosure_injective`), and its classes are Galois-fixed (`toClosure_mem_fixed`):
   an automorphism `σ` fixes the extended point, so it fixes its class. This gives
   the injection `toFixed : Image I K → Fixed I K` (`toFixed_injective`).
5. `orders_bounds`: the image is nonempty (it contains the class of `1`), so its
   cardinality is positive. It is at most the cardinality of the finite set
   `Fixed I K` by the injection. `localOrders_bounds` applies this at the infinite
   and finite completions.
