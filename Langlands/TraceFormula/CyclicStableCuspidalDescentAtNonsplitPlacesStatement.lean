import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement
import Langlands.Automorphic.Unramified.CyclicTransferStatement

/-!
# Descent of a stable cusp that is supercuspidal at two non-split places

Statements only (no proof). Let `E/F` be a cyclic extension of number fields of prime degree `l`
with generator `σ`, unramified at the infinite places, and let `v ≠ v'` be finite places of `F`
with exactly one place `w`, respectively `w'`, of `E` above them. Let `T` be a cuspidal operator
realization of `GL_{r+1}` over `E` with unitary central character whose class is stable under
`σ`, with a spectral presentation `P` whose local components at `w` and `w'` are supercuspidal.

* `CyclicStableCuspidalDescentAtNonsplitPlacesStatement`: there is a cuspidal operator
  realization `S` of `GL_{r+1}` over `F` with unitary central character such that the class of
  `T` is a weak base change of the class of `S`.
* `CyclicStableCuspidalDescentAtNonsplitPlacesReductionStatement`: the matching of cusp forms
  for a `σ`-stable supercuspidal representation
  (`Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement`) implies the first
  statement.

This is the existence clause of Arthur–Clozel 1989, Chapter 3, Theorem 4.2(d), restricted to
cusps with two supercuspidal components at places that do not split. See the paired Markdown.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

local instance stableDescentNonsplitRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance stableDescentNonsplitContinuousAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance stableDescentNonsplitSmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance stableDescentNonsplitFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance stableDescentNonsplitLocalSpaceAddCommGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- **Descent of a stable cusp with two non-split supercuspidal places.** Let `E/F` be a cyclic
extension of number fields of prime degree `l` with generator `σ` (`IsCyclicAlgebra σ l`),
unramified at the infinite places, both fields in one universe and both adele quotients
compact. Let `v ≠ v'` be finite places of `F` with exactly one place `w`, respectively `w'`, of
`E` above them. Let `T` be a cuspidal operator realization of `GL_{r+1}` over `E` with unitary
central character whose class is stable under `σ`, and `P` a spectral presentation of `T` whose
local components at `w` and `w'` are supercuspidal. Then there is a cuspidal operator
realization `S` of `GL_{r+1}` over `F` with unitary central character such that the class of
`T` is a weak base change of the class of `S`. -/
def CyclicStableCuspidalDescentAtNonsplitPlacesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), l.Prime → IsCyclicAlgebra σ l →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w'' : FinitePlacesAbove E v, w'' = w) →
    ∀ (v' : Langlands.Global.FinitePlace F) (w' : FinitePlacesAbove E v'),
      v' ≠ v → (∀ w'' : FinitePlacesAbove E v', w'' = w') →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{u, uW} T),
      HasUnitaryCentralCharacter T →
      T.isoClass.IsGaloisStable σ →
      (P.localComponent w.1).IsSupercuspidal →
      (P.localComponent w'.1).IsSupercuspidal →
      ∃ S : CuspidalOperatorRealization F r,
        HasUnitaryCentralCharacter S ∧
          CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
            T.isoClass S.isoClass

/-- **The descent from the matching of cusp forms.** The matching of cusp forms for a
`σ`-stable supercuspidal representation of `GL_n` of a cyclic extension of nonarchimedean local
fields of characteristic zero implies the descent of a stable cusp with two non-split
supercuspidal places. -/
def CyclicStableCuspidalDescentAtNonsplitPlacesReductionStatement : Prop :=
  TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u} →
    CyclicStableCuspidalDescentAtNonsplitPlacesStatement.{u, uV, uW}

end Langlands.TraceFormula
