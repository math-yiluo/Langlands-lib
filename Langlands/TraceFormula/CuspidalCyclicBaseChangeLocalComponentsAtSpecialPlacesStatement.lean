import Langlands.TraceFormula.CyclicSpecialPlace
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftStatement
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.BaseChange.TwistedCharacter
import Langlands.BaseChange.EllipticSupport
import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.Norm
import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.Global.CompletionPadic
import Langlands.Global.HeckeCharacterNormKernel
import Langlands.Group.GL.LocalFieldTopology

/-!
# Local components of a cyclic base change with two special supercuspidal places

Statement only (no proof). Let `L/K` be a cyclic algebra of degree `l` with generator `σ` over
a number field, every infinite place of `K` split with cyclic shift action, and `η` a Hecke
character of `K` with kernel the norms from `L`. Let `S` be a cuspidal realization of
`GL_{r+1}` over `K` with unitary central character and `T` one over `L`, with spectral
presentations `D` and `P` whose finite local components are irreducible and admissible and whose
spectral systems are in arithmetic weak base change. Let `v₁ ≠ v₂` be special places for `σ`
and `l`, with a liftable supercuspidal component of `S` at `v₁` and a supercuspidal component of
`D` at `v₂`. Then:

* (a) at every finite place `v` split with cyclic shift action and every `w` above it, the
  component of `P` at `w`, viewed as a representation of `GL_{r+1}(K_v)`, is isomorphic to the
  component of `D` at `v`;
* (b) at every finite place `v ≠ v₁, v₂` with a single place `w` above it, the component of `P`
  at `w`, viewed as a representation of `GL_{r+1}(K_v ⊗_K L)`, is a σ-lift of the component of
  `D` at `v`;
* (c) at `v₂`, and at `v₁` when the component of `S` at `v₂` is liftable too, if a single place
  `w` lies above it: the elliptic twisted trace identity between the components at `v` and `w`,
  in the form of `CyclicBaseChangeEllipticTraceIdentityStatement`.

The argument is the comparison of the simple trace formula over `K` with the simple twisted
trace formula over `L` (Arthur–Clozel (1989), Chapter 1, §6.3, printed pp. 54–57, and
Chapter III, Theorem 5.1, printed p. 212; Henniart–Lemaire (2011), II.6.3–II.6.20, printed
pp. 119–135). The paired Markdown writes it out place by place, names the Library theorems
that carry each step and the inputs that the Library does not contain, and compares clause (c)
with `CyclicBaseChangeEllipticTraceIdentityStatement`, whose hypotheses differ.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

local instance specialLocalComponentsRationalAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance specialLocalComponentsContinuousAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance specialLocalComponentsSmoothAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance specialLocalComponentsFormsAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance specialLocalComponentsLocalSpaceAddCommGroup {F : Type u} [Field F]
    [NumberField F] {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- **Local components of a cyclic base change with two special supercuspidal places.** Let
`K` and `L` be number fields in one universe with compact adele quotients, `L` a cyclic
`K`-algebra of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`), every infinite place of
`K` split in `L` with `σ` acting as the cyclic shift, and `η` a Hecke character of `K` whose
kernel is the group of norms from the idele classes of `L`. Let `S` be a cuspidal operator
realization of `GL_{r+1}` over `K` with unitary central character and `D` a spectral
presentation of `S`, `T` a cuspidal operator realization of `GL_{r+1}` over `L` and `P` a
spectral presentation of `T`, all finite local components of `D` and `P` irreducible and
admissible, and the spectral system of `P` an arithmetic weak base change of that of `D`. Let
`v₁ ≠ v₂` be finite places of `K` special for `σ` and `l` (`IsCyclicSpecialPlace`) such that `S`
has a liftable supercuspidal component at `v₁` (`HasLiftableSupercuspidalComponent`) and the
component of `D` at `v₂` is supercuspidal. Then:

* (a) at every finite `v` split with cyclic shift action and every `w` above it, the component
  of `P` at `w` pulled back along `K_v → L_w` is isomorphic to the component of `D` at `v`;
* (b) at every finite `v` different from `v₁` and `v₂` with a single place `w` above it, the
  component `Π_w` of `P` at `w` pulled back along `K_v ⊗_K L → L_w` is a σ-lift of the component
  of `D` at `v` (`IsSigmaLift`, with admissibility of both representations, the module topology
  on `K_v ⊗_K L` and automorphism `σv = id ⊗ σ`), as in clause 5 of
  `CuspidalCyclicBaseChangeLiftAnyDegreeStatement`;
* (c) at `v = v₂`, and at `v = v₁` when `S` has a liftable supercuspidal component at `v₂` too,
  if a single place `w` lies above `v`: the component `π_v` of `D` at `v` and `Π_w` are
  admissible, and there are a σv-intertwiner `A` of `Π_w` and `c ≠ 0` such that for all Haar
  measures `μK` on `GL_{r+1}(K_v)` and `μL` on `GL_{r+1}(K_v ⊗_K L)` (Borel σ-algebras) and all
  Schwartz–Bruhat functions `φ` on `GL_{r+1}(K_v ⊗_K L)` supported in the σv-elliptic set and
  `f` on `GL_{r+1}(K_v)` supported in the regular elliptic set with `det g` a norm from
  `(K_v ⊗_K L)ˣ` whenever `f g ≠ 0`, if `φ` and `f` are concordant for `μK` and `μL`, then
  `tr (Π_w(φ) ∘ A) = c · tr π_v(f)`. This is the conclusion of
  `CyclicBaseChangeEllipticTraceIdentityStatement`. -/
def CuspidalCyclicBaseChangeLocalComponentsAtSpecialPlacesStatement : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ η : HeckeCharacter K, η.HasNormKernel L →
    ∀ (r : ℕ) (S : CuspidalOperatorRealization K r)
      (D : CuspidalSpectralPresentation.{u, uV} S)
      (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T),
      HasUnitaryCentralCharacter S →
      (∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible) →
      (∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) →
      P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicSpecialPlace σ l v₁ → IsCyclicSpecialPlace σ l v₂ →
      CuspidalOperatorRealization.HasLiftableSupercuspidalComponent.{u, u, uV} S L η v₁ →
      (D.localComponent v₂).IsSupercuspidal →
      (∀ v : Langlands.Global.FinitePlace K, IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
        ∀ w : FinitePlacesAbove L v,
          Nonempty ((completionPlaceAboveRepresentation v w
            (P.localComponent w.1).representation).Equiv (D.localComponent v).representation)) ∧
      (∀ (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v), v ≠ v₁ → v ≠ v₂ →
        (∀ w' : FinitePlacesAbove L v, w' = w) →
        letI : ValuativeRel (v.adicCompletion K) :=
          (CompletionPadic.topologicalData v).valuativeRel
        haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
          (CompletionPadic.topologicalData v).localField
        letI : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
          moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
        haveI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
        haveI : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
          IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
        haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
          (v.adicCompletion K) (r + 1)
        haveI := generalLinear_t2Space_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        let σv : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
            (v.adicCompletion K ⊗[K] L) :=
          Algebra.TensorProduct.congr AlgEquiv.refl σ
        let PiV := tensorPlaceAboveRepresentation v w (P.localComponent w.1).representation
        ∃ (hπ : IsAdmissible (D.localComponent v).representation) (hP : IsAdmissible PiV)
          (A : SigmaIntertwiner σv (r + 1) PiV) (c : ℂ),
          IsSigmaLift σv l (D.localComponent v).representation hπ PiV hP A c) ∧
      (∀ v : Langlands.Global.FinitePlace K,
        (v = v₂ ∨ (v = v₁ ∧
          CuspidalOperatorRealization.HasLiftableSupercuspidalComponent.{u, u, uV} S L η v₂)) →
        ∀ w : FinitePlacesAbove L v, (∀ w' : FinitePlacesAbove L v, w' = w) →
        letI : ValuativeRel (v.adicCompletion K) :=
          (CompletionPadic.topologicalData v).valuativeRel
        haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
          (CompletionPadic.topologicalData v).localField
        letI : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
          moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
        haveI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
        haveI : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
          IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
        haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
          (v.adicCompletion K) (r + 1)
        haveI := generalLinear_t2Space_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        let σv : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
            (v.adicCompletion K ⊗[K] L) :=
          Algebra.TensorProduct.congr AlgEquiv.refl σ
        let PiV := tensorPlaceAboveRepresentation v w (P.localComponent w.1).representation
        ∃ (hπ : IsAdmissible (D.localComponent v).representation) (hP : IsAdmissible PiV)
          (A : SigmaIntertwiner σv (r + 1) PiV) (c : ℂ),
          c ≠ 0 ∧
            letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
            haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
            letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) :=
              borel _
            haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
            ∀ (μK : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μK.IsHaarMeasure]
              (μL : Measure (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
              [μL.IsHaarMeasure]
              (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
              (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
              IsSigmaEllipticSupported σv l
                (φ : GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L) → ℂ) →
              IsEllipticSupported (f : GeneralLinear (r + 1) (v.adicCompletion K) → ℂ) →
              (∀ g : GeneralLinear (r + 1) (v.adicCompletion K), f g ≠ 0 →
                GeneralLinear.determinant g ∈
                  (Units.map (Algebra.norm (v.adicCompletion K) :
                    (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range) →
              AreConcordant σv l μK μL φ f →
                twistedDistribution μL PiV hP A.toLinearMap φ =
                  c * Character.distribution μK (D.localComponent v).representation hπ f)

end Langlands.TraceFormula
