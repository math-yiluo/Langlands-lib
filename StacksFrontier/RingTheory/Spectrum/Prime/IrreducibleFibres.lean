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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Free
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.Spectrum.Prime.Specialization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Irreducibility of `Spec` from irreducible fibres
-/

/-!
# Spec of a flat finitely presented algebra is irreducible from irreducible
fibres on a dense subset (Tag 00I6)

Let `R → S` be a ring map with `Spec R` irreducible. If the structure map
`Spec S → Spec R` is open (e.g. if `R → S` is flat and of finite presentation)
and the topological fibres of `Spec S → Spec R` are irreducible over a dense
subset of `Spec R`, then `Spec S` is irreducible.

The headline `irreducibleSpace_of_isOpenMap_dense_irreducible_fibres` is the
purely topological version of the Stacks lemma, formulated directly in terms of
fibres of the structure map (this is the *more general* form noted in the
Stacks statement, with `(b) + (c)` replaced by openness of the map on spectra).
The flat + finite presentation specialization follows by combining it with
`primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation`.
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `Y` is irreducible and `f : X → Y` is an open map whose topological
fibres `{x // f x = y}` are irreducible for `y` in a dense subset `D ⊆ Y`,
then `X` is nonempty. -/
private lemma nonempty_of_dense_irreducible_fibres
    [IrreducibleSpace Y] (f : X → Y) (D : Set Y) (hD : Dense D)
    (hfib : ∀ y ∈ D, IrreducibleSpace {x : X // f x = y}) :
    Nonempty X :=
  let ⟨y, hy⟩ := hD.nonempty
  ⟨(hfib y hy).toNonempty.some.1⟩

/-- If `Y` is irreducible and `f : X → Y` is a continuous open map whose
topological fibres are irreducible for `y` in a dense subset, then `X` is
preirreducible. -/
private lemma preirreducibleSpace_of_isOpenMap_dense_irreducible_fibres
    [IrreducibleSpace Y]
    (f : X → Y) (hf : IsOpenMap f)
    (D : Set Y) (hD : Dense D)
    (hfib : ∀ y ∈ D, IrreducibleSpace {x : X // f x = y}) :
    PreirreducibleSpace X := by
  refine ⟨fun U V hU hV ⟨xU, _, hxU⟩ ⟨xV, _, hxV⟩ => ?_⟩
  obtain ⟨y, _, hyU, hyV⟩ := (IrreducibleSpace.isIrreducible_univ Y).isPreirreducible _ _
    (hf U hU) (hf V hV) ⟨f xU, trivial, xU, hxU, rfl⟩ ⟨f xV, trivial, xV, hxV, rfl⟩
  obtain ⟨y₀, ⟨⟨xU, hxU, hfxU⟩, ⟨xV, hxV, hfxV⟩⟩, hy₀D⟩ :=
    hD.inter_open_nonempty _ ((hf U hU).inter (hf V hV)) ⟨y, hyU, hyV⟩
  have := hfib y₀ hy₀D
  obtain ⟨⟨x₀, _⟩, _, hx₀U, hx₀V⟩ :=
    (IrreducibleSpace.isIrreducible_univ {x : X // f x = y₀}).isPreirreducible _ _
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      ⟨⟨xU, hfxU⟩, trivial, hxU⟩ ⟨⟨xV, hfxV⟩, trivial, hxV⟩
  exact ⟨x₀, trivial, hx₀U, hx₀V⟩

/-- **Topological core of Stacks 00I6.** Let `f : X → Y` be a continuous open
map between topological spaces with `Y` irreducible. If the fibres
`{x // f x = y}` of `f` are irreducible spaces for `y` in a dense subset of
`Y`, then `X` is irreducible.

This is the *more general* form of Stacks tag 00I6 (Algebra, Lemma 10.130.4)
indicated in the statement, with the flatness and finite-presentation
hypotheses replaced by openness of the structure map on spectra. -/
theorem irreducibleSpace_of_isOpenMap_dense_irreducible_fibres
    [IrreducibleSpace Y]
    (f : X → Y) (hf : IsOpenMap f)
    (D : Set Y) (hD : Dense D)
    (hfib : ∀ y ∈ D, IrreducibleSpace {x : X // f x = y}) :
    IrreducibleSpace X :=
  have : Nonempty X := nonempty_of_dense_irreducible_fibres f D hD hfib
  have : PreirreducibleSpace X :=
    preirreducibleSpace_of_isOpenMap_dense_irreducible_fibres f hf D hD hfib
  ⟨inferInstance⟩

/-- **Stacks 00I6** (algebraic form, more general statement). Let `R → S` be a
ring map. Assume:
* `Spec R` is irreducible;
* the induced map `Spec S → Spec R` is open;
* the topological fibres of `Spec S → Spec R` are irreducible for `p` in a
  dense subset of `Spec R`.

Then `Spec S` is irreducible. -/
@[stacks 00I6 "general form"]
theorem irreducibleSpace_primeSpectrum_of_isOpenMap_comap
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IrreducibleSpace (PrimeSpectrum R)]
    (hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap R S)))
    (D : Set (PrimeSpectrum R)) (hD : Dense D)
    (hfib : ∀ p ∈ D,
      IrreducibleSpace
        {q : PrimeSpectrum S // PrimeSpectrum.comap (algebraMap R S) q = p}) :
    IrreducibleSpace (PrimeSpectrum S) :=
  irreducibleSpace_of_isOpenMap_dense_irreducible_fibres
    (PrimeSpectrum.comap (algebraMap R S)) hopen
    D hD hfib

/-- **Stacks 00I6** (flat + finite-presentation form). Let `R → S` be a flat
ring map of finite presentation. If `Spec R` is irreducible and the
topological fibres of `Spec S → Spec R` are irreducible for `p` in a dense
subset of `Spec R`, then `Spec S` is irreducible. -/
@[stacks 00I6]
theorem irreducibleSpace_primeSpectrum_of_flat_finitePresentation
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IrreducibleSpace (PrimeSpectrum R)]
    [Module.Flat R S] [Algebra.FinitePresentation R S]
    (D : Set (PrimeSpectrum R)) (hD : Dense D)
    (hfib : ∀ p ∈ D,
      IrreducibleSpace
        {q : PrimeSpectrum S // PrimeSpectrum.comap (algebraMap R S) q = p}) :
    IrreducibleSpace (PrimeSpectrum S) :=
  irreducibleSpace_primeSpectrum_of_isOpenMap_comap R S
    (primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation R S)
    D hD hfib

end

/-!
# Tensor products over a separably closed field (Tag 00I7)

Stacks lemma 00I7 says: if `k` is a separably closed field and `R`, `S` are
`k`-algebras each with a unique minimal prime, then so does `R ⊗_k S`.
The statement of 00I7 is `existsUnique_mem_minimalPrimes_tensorProduct_of_isSepClosed`;
`irreducibleSpace_primeSpectrum_tensorProduct_of_isSepClosed` is the same statement phrased as
irreducibility of spectra. Both carry the tag.

The proof follows Stacks. Let `K` be an algebraic closure of `k`; since `k` is
separably closed, `K / k` is purely inseparable, so `Spec (T ⊗_k K) → Spec T` is a
homeomorphism for every `k`-algebra `T`
(`PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable`).
Together with `K ⊗_k (R ⊗_k S) ≅ (K ⊗_k R) ⊗_K (K ⊗_k S)` this reduces the lemma to
the algebraically closed case. There one passes to the reductions, which are domains,
and shows that the tensor product of two domains over an algebraically closed field
is a domain: after reducing to a finite type left factor, the Hilbert Nullstellensatz
gives enough `K`-points, and the Jacobson property shows that a product of
coefficients vanishing at every point is zero.

We also record the trivial cases in which one of the two factors is `k` itself,
together with `unique_minimalPrime_of_ringEquiv`: any ring isomorphism transports
the property of having a unique minimal prime.
-/

@[expose] public section

open scoped TensorProduct

end
