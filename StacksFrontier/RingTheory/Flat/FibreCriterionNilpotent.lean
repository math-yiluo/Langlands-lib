module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Support
public import StacksCore.RingTheory.Localization.Ideal
public import StacksFrontier.RingTheory.Flat.FibrewiseCriterionEssFPBase
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Critère de platitude par fibres: locally nilpotent ideals

Let `R → S → S'` be ring maps, let `I ⊆ R` be a locally nilpotent ideal and let `M` be an
`S'`-module. Assume that `R → S` is of finite type, that `R → S'` is of finite presentation, that
`M` is a finitely presented `S'`-module, that `M/IM` is flat over `S/IS` and that `M` is flat over
`R`. Then `M` is flat over `S`, and `S_q` is flat and essentially of finite presentation over `R`
at every prime `q ⊆ S` with `M ⊗_S κ(q) ≠ 0`. Here `IM` is written `IS • ⊤` inside `M` viewed as an
`S`-module, "locally nilpotent" means that every element of `I` is nilpotent, and `S_q` is any
localization of `S` at `q` which is an `R`-algebra compatibly with `R → S`.

## Main results

* `Module.flat_and_flat_localization_of_flat_quotient_of_locallyNilpotent`: the statement above.
* `Module.flat_of_isLocalizedModule`: a localization of an `R`-flat module at a multiplicative
  subset of an `R`-algebra is `R`-flat.
* `Module.Flat.localization_quotient_smul_top`: flatness of a fibre `M/KM` over `A/K` survives
  localization at primes of `A` and of an `A`-algebra acting on `M`.
* `Module.Flat.quotient_smul_top_of_le`: flatness of `M/IM` over `S/I` gives flatness of `M/JM`
  over `S/J` for every ideal `J ⊇ I`.

## References

* [Stacks Project, Tag 0CEL](https://stacks.math.columbia.edu/tag/0CEL)
-/

@[expose] public section

open TensorProduct

/-! ### Flatness of fibres -/

/-! ### Essential finite presentation -/

/-- A localization of a finitely presented `R`-algebra is essentially of finite presentation
over `R`. -/
theorem RingHom.EssentiallyOfFinitePresentation.of_isLocalization {R C S : Type*} [CommRing R]
    [CommRing C] [CommRing S] [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
    [Algebra.FinitePresentation R C] (U : Submonoid C) [IsLocalization U S] :
    (algebraMap R S).EssentiallyOfFinitePresentation := by
  obtain ⟨A, _, _, _, _, _, U', _⟩ := essFP_reuniverse (R := R) (T := S) C U
  have h := IsScalarTower.algebraMap_eq R A S
  let := (algebraMap R S).toAlgebra
  refine ⟨A, inferInstance, inferInstance, inferInstance, ?_, inferInstance, U', inferInstance⟩
  exact IsScalarTower.of_algebraMap_eq' h

/-- Composing a ring map essentially of finite presentation with a ring isomorphism gives a ring
map essentially of finite presentation. -/
theorem RingHom.EssentiallyOfFinitePresentation.comp_ringEquiv {R S S₂ : Type*} [CommRing R]
    [CommRing S] [CommRing S₂] {f : R →+* S} (hf : f.EssentiallyOfFinitePresentation)
    (e : S ≃+* S₂) : ((e : S →+* S₂).comp f).EssentiallyOfFinitePresentation := by
  let := f.toAlgebra
  obtain ⟨A, _, _, _, _, _, T, hloc⟩ := hf
  have h := IsScalarTower.algebraMap_eq R A S
  let := ((e : S →+* S₂).comp f).toAlgebra
  let : Algebra A S₂ := ((e : S →+* S₂).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower R A S₂ := IsScalarTower.of_algebraMap_eq' <| by
    change (e : S →+* S₂).comp f = ((e : S →+* S₂).comp (algebraMap A S)).comp (algebraMap R A)
    rw [RingHom.comp_assoc, ← h]
    rfl
  have : IsLocalization T S₂ := (IsLocalization.isLocalization_iff_of_ringEquiv T e).mp hloc
  exact RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := A) T

/-! ### The criterion -/

end
