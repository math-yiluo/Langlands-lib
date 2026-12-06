module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Fibres of ind-étale algebras

Let `A` be a commutative ring, let `B` be an `A`-algebra which is a filtered colimit of étale
`A`-algebras and a Noetherian ring, and let `p ⊆ A` be a prime ideal. Then there are finitely many
primes `q₁, …, q_r` of `B`, exactly the primes of `B` lying over `p`, such that
`B ⊗_A κ(p) ≅ ∏ᵢ κ(qᵢ)` as `κ(p)`-algebras and each extension `κ(qᵢ)/κ(p)` is separable algebraic
(Stacks 0AH1).

## Main definitions

* `IsFilteredColimitEtale`: `B` is a filtered colimit of étale `A`-algebras.

## Main results

* `IsFilteredColimitEtale.baseChange`: a base change of a filtered colimit of étale algebras is a
  filtered colimit of étale algebras.
* `IsFilteredColimitEtale.isReduced`, `IsFilteredColimitEtale.krullDimLE_zero`: a filtered colimit
  of étale algebras over a field is reduced, of Krull dimension zero.
* `IsFilteredColimitEtale.isSeparable_quotient`, `IsFilteredColimitEtale.isAlgebraic_quotient`: its
  residue fields are separable algebraic over the field.
* `IsFilteredColimitEtale.exists_fiber_algEquiv_pi_residueField`: the decomposition of the fibre
  `B ⊗_A κ(p)` above.

## Implementation notes

* The residue field `κ(p)` of a prime `p` is `Ideal.ResidueField p`; for a prime `q` of `B` lying
  over `p`, the map `κ(p) → κ(q)` is `Ideal.ResidueField.map`. The fibre `B ⊗_A κ(p)` is
  `TensorProduct A (Ideal.ResidueField p) B`, and "separable algebraic" is `Algebra.IsSeparable`
  together with `Algebra.IsAlgebraic`.
* A filtered colimit of `A`-algebras is encoded by its universal property: the transition maps and
  the cocone maps are `A`-algebra homomorphisms, the index preorder is nonempty and directed, and
  the cocone is compatible with the transition maps, jointly surjective and injective in the limit.
* In `IsFilteredColimitEtale.{u, v, x, y} A B` the four universe levels are independent. Base
  change along `A → K` with `K : Type w` raises the level of the carriers from `y` to `max w y` and
  leaves the index level `x` unchanged, so tying `x` to `y` (or either to `v`) would make
  `IsFilteredColimitEtale.baseChange` unstatable without reindexing the system through `ULift`.
-/

open TensorProduct

universe u v w x y

/-! ## Main definitions -/

section BaseChange

variable {A : Type*} (K : Type*) [CommRing A] [CommRing K] [Algebra A K]

variable {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, CommRing (G i)] [∀ i, Algebra A (G i)]
  (f : (i j : ι) → i ≤ j → (G i →ₐ[A] G j))

variable [IsDirectedOrder ι] [Nonempty ι]

end BaseChange

/-! ## Base change of an ind-étale algebra -/

/-! ## Ind-étale algebras over a field -/

/-- The fiber `κ(p) ⊗[A] B` of a Noetherian `A`-algebra `B` at a prime `p` is Noetherian. -/
theorem Ideal.stacks_isNoetherianRing_fiber {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
    (B : Type v) [CommRing B] [Algebra A B] [IsNoetherianRing B] :
    IsNoetherianRing (p.Fiber B) := by
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := Localization.AtPrime p) (B := B)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl)
      (Localization.AtPrime p ⊗[A] B) := inferInstance
  have : IsNoetherianRing (Localization.AtPrime p ⊗[A] B) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B p.primeCompl) _ inferInstance
  have hsurj : Function.Surjective
      ⇑(IsScalarTower.toAlgHom A (Localization.AtPrime p) p.ResidueField) := by
    change Function.Surjective (IsLocalRing.residue (Localization.AtPrime p))
    exact IsLocalRing.residue_surjective
  have hmap : Function.Surjective
      ⇑(Algebra.TensorProduct.map (S := A)
        (IsScalarTower.toAlgHom A (Localization.AtPrime p) p.ResidueField)
        (AlgHom.id A B)) :=
    Algebra.TensorProduct.map_surjective _ _ hsurj Function.surjective_id
  exact isNoetherianRing_of_surjective (Localization.AtPrime p ⊗[A] B)
    (p.Fiber B) (Algebra.TensorProduct.map _ _).toRingHom hmap

/-! ## Main result -/
