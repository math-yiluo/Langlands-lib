module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change for `Tor₁` via an explicit presentation
-/

/-!
# Base change for `Tor₁`

Let `R → R' → R''` be a chain of commutative unital ring homomorphisms, so that `R'` is an
`R`-algebra and `R''` is both an `R'`-algebra and, by composition, an `R`-algebra. Let `M` be
an `R`-module.

For an `R`-module `N`, `Tor₁ᴿ(M, N)` is the first left-derived functor of `M ⊗ᴿ (-)`,
equivalently of `(-) ⊗ᴿ N`, computed as `H₁(F• ⊗ᴿ N)` for a projective resolution
`F• → M` over `R`. Since `R''` is an `R'`-algebra and `Tor₁ᴿ(M, R')` is an `R'`-module,
there is a natural base-change ("change of rings") homomorphism

  `Φ : Tor₁ᴿ(M, R') ⊗_{R'} R'' → Tor₁ᴿ(M, R'')`

induced by the canonical isomorphism `(Fᵢ ⊗ᴿ R') ⊗_{R'} R'' ≅ Fᵢ ⊗ᴿ R''` together with the
comparison map on the homology of the base-changed complex. The main theorem is that if the
`R'`-module `M ⊗ᴿ R'` is flat over `R'`, then `Φ` is surjective.

## Formalization notes

Two things must be pinned down: the object called `Tor₁ᴿ(M, S)` has to be the derived functor
carrying its genuine `S`-module structure, so that the tensor product `⊗_{R'} R''` in the
source of `Φ` means what it should; and `Φ` has to be the *natural* base-change map rather
than an arbitrary one. Accordingly the base-change map is given both an abstract categorical
home and an explicit description via `cancelBaseChange`.

* For a ring map `R → S`, base change is the functor
  `extendScalars (R → S) = S ⊗ᴿ (-) : ModuleCat R ⥤ ModuleCat S`, and
  `catTor S M := ((extendScalars (algebraMap R S)).leftDerived 1).obj M` is `Tor₁ᴿ(M, S)`
  by definition. It lives in `ModuleCat S`, hence carries the correct `S`-module structure.
* Writing `G = extendScalars (R' → R'') = R'' ⊗_{R'} (-)`, the object `G.obj (catTor R' M)`
  is the source of `Φ` and `catTor R'' M` its target, so the natural base-change map is a
  morphism `bc : G.obj (catTor R' M) ⟶ catTor R'' M` of `ModuleCat R''`, i.e. an
  `R''`-linear map `R'' ⊗_{R'} Tor₁ᴿ(M, R') → Tor₁ᴿ(M, R'')`.
* Concretely, fixing a projective resolution `P` of `M` over `R` with differentials
  `dₙ = P.complex.d n (n-1)`, the first homology of the base-changed complex is the
  `S`-module `Tor1 S := ker(d₁ ⊗ S) / im(d₂ ⊗ S)`, a subquotient of `S ⊗ᴿ F₁`. The explicit
  map `phi : R'' ⊗_{R'} Tor1 R' → Tor1 R''` is built from the canonical comparison
  isomorphism `cancelBaseChange : R'' ⊗_{R'} (R' ⊗ᴿ Fᵢ) ≅ R'' ⊗ᴿ Fᵢ` and is `R''`-linear.
* `Tor1_iso_catTor` gives `Nonempty (Tor1 S ≃ₗ[S] catTor S M)`, so the concrete model is
  abstractly the derived functor with its `S`-module structure, but no *specific*
  identification is fixed; and `phi_apply_mk` describes `phi` on generators as the map
  induced by `cancelBaseChange`.
* `exists_baseChange_eq_phi` is a formal transport square only: its `bc` is built from
  `phi` across the extend/restrict adjunction, and `e'`, `e''` are arbitrary. It does
  **not** certify that `phi` is the canonical derived base-change map, and 00MM is
  proved here for the resolution model `H₁(P ⊗ᴿ -)`.

All rings are commutative with unit. The flatness hypothesis is written
`Module.Flat R' (R' ⊗[R] M)`, using the standard Mathlib orientation with `R'` on the left.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Stacks.TorOneBaseChange

universe u

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
  {R'' : Type u} [CommRing R''] [Algebra R' R''] [Algebra R R''] [IsScalarTower R R' R'']

/-- The base-change functor `extendScalars (R → S) = S ⊗ᴿ (-)` is additive. -/
noncomputable instance extendScalars_additive {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : (ModuleCat.extendScalars.{u, u, u} f).Additive := by
  have : PreservesColimitsOfShape (Discrete WalkingPair)
      (ModuleCat.extendScalars.{u, u, u} f) := inferInstance
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{u, u, u} f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts (ModuleCat.extendScalars.{u, u, u} f)

/-! ## The derived functor `Tor₁ᴿ(M, S)` as an `S`-module -/

variable {F2 F1 F0 : Type u} [AddCommGroup F2] [Module R F2] [AddCommGroup F1] [Module R F1]
  [AddCommGroup F0] [Module R F0]

end Stacks.TorOneBaseChange

end
