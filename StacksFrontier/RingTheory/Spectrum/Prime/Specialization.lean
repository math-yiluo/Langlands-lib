module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Sheaves.Init
import StacksFrontier.Topology.Spectral.ConstructibleTopology
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Going up and going down as lifting of specializations along `Spec`
-/

/-!
# Going up and going down

A ring map `f : R →+* S` *satisfies going down* if for every pair of primes `p ≤ q` of `R` and
every prime `Q` of `S` with `f⁻¹(Q) = q` there is a prime `P ≤ Q` of `S` with `f⁻¹(P) = p`, and
*satisfies going up* if for every such pair and every prime `P` of `S` with `f⁻¹(P) = p` there is a
prime `Q ≥ P` of `S` with `f⁻¹(Q) = q`. Equivalently, generalizations resp. specializations lift
along `Spec S → Spec R`, and in that form both properties are visibly stable under composition:
along `R → S → T` a chain of primes of `R` is lifted first to `S` and then to `T`.

The second result is about a base change. Let `k` be a commutative ring whose prime spectrum has at
most one point and let `A`, `B` be `k`-algebras; then `Spec (A ⊗[k] B) → Spec A`, induced by
`a ↦ a ⊗ 1`, is open. Some hypothesis on `k` is needed, and flatness of `A → A ⊗[k] B` is not what
is at work: over `k = A = ℤ` the image of `Spec (ℤ ⊗[ℤ] ℤ ⧸ 2ℤ)` is the closed point `(2)` of
`Spec ℤ` and the image of `Spec (ℤ ⊗[ℤ] ℚ)` is the generic point, neither of them open, while `ℚ`
is flat over `ℤ`.

## Main results

* `RingHom.hasGoingDown_and_hasGoingUp_comp`: going down is stable under composition of ring maps,
  and so is going up.
* `PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_subsingleton`: for `k` with at most
  one prime ideal and `k`-algebras `A`, `B`, the map `Spec (A ⊗[k] B) → Spec A` is open.

## Implementation notes

Going down and going up are Mathlib's classes `Algebra.HasGoingDown` and `Algebra.HasGoingUp`,
which are properties of an algebra structure, so a ring map `f : R →+* S` is read through the
algebra structure `f.toAlgebra` it induces, exactly as `RingHom.Flat` reads flatness of a ring map.
For a tower of algebras — `[Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]`, which
pins `algebraMap R T` to `(algebraMap S T).comp (algebraMap R S)` — both assertions are already
available as `Algebra.HasGoingDown.trans` and `Algebra.HasGoingUp.trans`, whose conclusions are
classes and hence reachable by instance synthesis, which a conjunct of an `And` is not. Stated here
is the source's own formulation, for two bare ring maps and the induced structure on the composite;
each formulation yields the other, the tower one by `IsScalarTower.algebraMap_eq` and this one by
`IsScalarTower.of_algebraMap_eq'`.

The hypothesis on the base of the base change is stated topologically, as
`Subsingleton (PrimeSpectrum k)`. For nonzero `k` it says that `k` is local of Krull dimension
zero, i.e. that its nilradical is its maximal ideal, so it admits `ℤ ⧸ 4ℤ` as well as any field;
for a field it holds by instance inference, so the field case,
`PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field`, is an instance of the statement
proved here. It is sufficient but not necessary: a finite product of fields has the property too,
by splitting `A ⊗[k] B` into a product along the idempotents of `k`, and its spectrum is not a
point.

Nilpotents in the base are invisible to both spectra, and that is what a subsingleton spectrum buys
over a field: every prime of `k` is the nilradical, so a maximal ideal `m` of `k` satisfies
`m ≤ nilradical k` while `k ⧸ m` is a field. Both `I = m A` and its extension to `A ⊗[k] B` consist
of nilpotent elements, so the two quotient maps induce homeomorphisms on spectra and openness
descends from `A ⧸ I` to `A`, where it is the field case for `k ⧸ m` because `(A ⧸ I) ⊗[k] B` is
`(A ⧸ I) ⊗[k ⧸ m] ((k ⧸ m) ⊗[k] B)`. Only `A` is quotiented, `B` being left alone, so that the
change of base ring is absorbed by a single `Algebra.TensorProduct.cancelBaseChange`. For `k` the
zero ring there is no maximal ideal, and also nothing to prove: `A ⊗[k] B` is the zero ring and its
spectrum is empty.

The base change is written with `A` as the left factor, where the source writes `S ⊗_k R` with `R`
on the right. The left factor is the side carrying the global `Algebra A (A ⊗[k] B)` instance, so
`Spec (A ⊗[k] B) → Spec A` is `PrimeSpectrum.comap (algebraMap A (A ⊗[k] B))` with no local
instance in scope; the two orderings are `Algebra.TensorProduct.comm`-isomorphic, as `R`-algebras
once `Algebra.TensorProduct.rightAlgebra` is granted.

## References

* [Stacks 00HX](https://stacks.math.columbia.edu/tag/00HX)
  (`algebra-lemma-going-up-down-composition`); the translation into lifting of generalizations and
  specializations is Stacks 00HW, whose topological input is Stacks 0064.
* [Stacks 037G](https://stacks.math.columbia.edu/tag/037G)
  (`algebra-lemma-what-does-it-mean`).
-/

@[expose] public section

namespace RingHom

end RingHom

section BaseChange

open TensorProduct

end BaseChange

end

/-!
# Going up / going down via lifting of (in)specializations

Let `φ : R → S` be a ring map.

1. `φ` satisfies going down if and only if generalizations lift along the map
   `Spec(S) → Spec(R)`.
2. `φ` satisfies going up if and only if specializations lift along the map
   `Spec(S) → Spec(R)`.

Here `Spec(S) → Spec(R)` is `PrimeSpectrum.comap φ`. "Going up" and "going down"
are the literal ring-map definitions from tag 00HV
(`RingHom.GoingUp` / `RingHom.GoingDown`), and "(in)specializations
lift along a continuous map" is the Topology definition from tag 0063
(`LiftsGeneralizations` / `LiftsSpecializations`).

The argument goes through Mathlib's `GeneralizingMap` / `SpecializingMap`: the literal
going-down/up properties are identified with these, and then transported along the
bridges of tag 0063.
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

end

/-! ### Stacks 00HY

Stacks 00HY — for a ring map `f : R → S`, a specialization-stable image of `Spec S` in
`Spec R` is closed — is Mathlib's `PrimeSpectrum.isClosed_range_of_stableUnderSpecialization`
(and `PrimeSpectrum.stableUnderSpecialization_range_iff`), both already carrying the tag
upstream. -/

/-!
# Going up is equivalent to closedness of the Spec map

Let `φ : R → S` be a ring map. The following are equivalent:

1. going up holds for `φ` (Stacks 00HV (1)), and
2. the induced map `Spec(S) → Spec(R)` is closed.

The closed-implies-going-up direction is general topology: specializations lift
along a closed map (`IsClosedMap.specializingMap`), and going up is exactly the
literal ring-map shadow of `SpecializingMap (PrimeSpectrum.comap φ)` recorded in
Stacks 00HW (`goingUp_iff_specializingMap`).

For the converse, a specializing map carries closed sets to specialization-stable
sets (`SpecializingMap.stableUnderSpecialization_image`), and on `PrimeSpectrum`
a specialization-stable image of a closed set is closed
(`PrimeSpectrum.isClosed_image_of_stableUnderSpecialization`).
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

end

/-! ### Stacks 00I0

Stacks 00I0 — a constructible subset of `Spec R` stable under specialization is closed, and one
stable under generalization is open — is Mathlib's
`PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible` and
`PrimeSpectrum.isOpen_of_stableUnderGeneralization_of_isConstructible`, both already carrying
the tag upstream. -/

@[expose] public section

/-! ### Stacks 00I1

Stacks 00I1 — a finitely presented ring map satisfying going down induces an open map on prime
spectra — is Mathlib's
`PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation`, which already carries
the tag upstream. The flat specialisation below is kept only because other draft files call it;
it is that Mathlib lemma with `Algebra.HasGoingDown` obtained from flatness. -/

/-- If `R → S` is flat and of finite presentation, then the induced map `Spec S → Spec R`
is open. -/
theorem primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S] :
    IsOpenMap (PrimeSpectrum.comap (algebraMap R S)) :=
  PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

end

/-!
# An open spectral map satisfies going down

Let `φ : R → S` be a homomorphism of commutative rings. It induces a continuous
map on prime spectra

  `φ* : Spec(S) → Spec(R),  q ↦ φ⁻¹(q)`,

sending a prime ideal `q ⊆ S` to its contraction `φ⁻¹(q) ⊆ R` (in Mathlib this
is `PrimeSpectrum.comap`).

For a prime `q ⊆ S` and a prime `p ⊆ R`, we say that `q` lies over `p` when
`φ⁻¹(q) = p` (equivalently, `φ*(q) = p`).

Definition (Going down). The ring map `φ : R → S` satisfies going down if for all
prime ideals `p ⊆ p'` of `R` and every prime ideal `q' ⊆ S` lying over `p'`, there
exists a prime ideal `q ⊆ S` such that
  1. `q ⊆ q'`, and
  2. `q` lies over `p` (i.e. `φ⁻¹(q) = p`).

Definition (Open map). The map `φ* : Spec(S) → Spec(R)` is open if for every open
subset `U ⊆ Spec(S)`, the image `φ*(U)` is open in `Spec(R)` (in Mathlib this is
`IsOpenMap`). Here `Spec` carries the Zariski topology.

If `φ*` is open, then `φ` satisfies going down.  The notion of going down is the one of
Stacks Tag `00HV` (Definition 10.41.1, part 2).

## Outline

The proof localizes `S` at the prime `q'` and works with `S' := S_{q'}`, writing
`g : S → S'` for the localization map, and splits into two independent pieces.

* `core_mem_range_localization`: the prime `p` lies in the image of
  `comap (g ∘ φ) : Spec S' → Spec R`.  This is where openness of `comap φ` is used: for
  every `t ∉ q'` the basic open `D(t) ⊆ Spec S` has `comap φ '' D(t)` open and containing
  `p'`, hence, `p` being a generization of `p'` and open sets being stable under
  generalization, `p ∈ comap φ '' D(t)`; equivalently the fibre ring `S_t ⊗_R κ(p)` is
  nonzero.  Taking the directed colimit over `t ∉ q'`, where `S_{q'} = colim_t S_t`, gives
  `S_{q'} ⊗_R κ(p) ≠ 0`, that is, `p` lies in the image of `Spec S_{q'} → Spec R`.
* `core_descend_localization`: a prime `P` of `S'` whose contraction along `g ∘ φ` is `p`
  produces a prime `q ≤ q'` of `S` lying over `p`, namely `q := comap g P`.  Indeed
  `comap φ q = comap (g ∘ φ) P = p`, and `q ≤ q'` because
  `Set.range (comap g) = {q | Disjoint q'.primeCompl q.asIdeal} = {q | q ≤ q'}` by
  `PrimeSpectrum.localization_comap_range`.

The main theorem chains the two.
-/

@[expose] public section

open PrimeSpectrum

-- `RingHom.SatisfiesGoingDown`, the going-down property phrased through
-- `PrimeSpectrum.comap`, is imported from
-- `StacksFrontier.RingTheory.Ideal.GoingUpGoingDown.Defs`.

section GoingDownSketch
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

end GoingDownSketch

end
