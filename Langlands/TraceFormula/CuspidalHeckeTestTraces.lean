import Langlands.TraceFormula.HeckeTestComparison
import Langlands.TraceFormula.FactorizationCuspidalTranslate
import Langlands.TraceFormula.DivisionArchimedeanChart
import Langlands.TraceFormula.DivisionSplitLocalComparison
import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement

/-!
# The traces of `GL_n` and of a division algebra at Hecke tests with a cuspidal factor

Let `E` be a number field, `A` a central division algebra of dimension `n²` over `E` which is a
division algebra at two finite places `p₁`, `p₂` and split elsewhere, `G' = Aˣ` and `G = GL_n`.
This module applies the cuspidal trace comparison between `G'` and `G` to the restricted tensor
product test functions `heckeAdelicTest` built from Hecke elements off a finite set `T₀` of
finite places, and expands both traces over families of irreducible summands of `L²([G'])` and
of `L²([G])`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands
open Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (IsEllipticSupported HasVanishingConstantTerms)

namespace Langlands.TraceFormula

local instance cuspidalHeckeTestIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalHeckeTestSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance cuspidalHeckeTestMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance cuspidalHeckeTestBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

section SplitFamily

variable (E : Type) [Field E] [NumberField E] (n : ℕ)
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
  (U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)))
  (hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E GLₙ (.inr v))))
  (μp₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLₙ (.inr v)))
  [∀ v, (μp₂ v).IsHaarMeasure]

open Classical in
/-- The family of test functions on the matrix groups `GL_n(E_p)` equal to `floc₀ p` at the
places `p ∈ T₀` and to the function of the Hecke element `h p`, in matrix coordinates, at the
places `p ∉ T₀`. -/
def heckeMatrixTestFamily (T₀ : Finset (Langlands.Global.FinitePlace E))
    (floc₀ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
    (h : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x))
    (p : Langlands.Global.FinitePlace E) :
    SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)) :=
  if hp : p ∈ T₀ then floc₀ p else
    Hecke.TestFunction.pullback (localGLHomeomorph E n (.inr p)).symm.toHomeomorph
      (Character.cornerTestFunction (μp₂ p) (U₂ p) (hU₂ p) (h ⟨p, hp⟩))

variable {U₂ hU₂ μp₂}

omit [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))] in
theorem heckeMatrixTestFamily_of_mem (T₀ : Finset (Langlands.Global.FinitePlace E))
    (floc₀ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
    (h : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x))
    {p : Langlands.Global.FinitePlace E} (hp : p ∈ T₀) :
    heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p = floc₀ p := by
  simp only [heckeMatrixTestFamily, hp, ↓reduceDIte]

omit [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))] in
theorem heckeMatrixTestFamily_of_notMem (T₀ : Finset (Langlands.Global.FinitePlace E))
    (floc₀ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
    (h : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x))
    {p : Langlands.Global.FinitePlace E} (hp : p ∉ T₀)
    (x : PlaceGroupPoints E GLₙ (.inr p)) :
    heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p (localGLEquiv E n (.inr p) x) =
      h ⟨p, hp⟩ x := by
  simp only [heckeMatrixTestFamily, hp, ↓reduceDIte]
  change Character.cornerTestFunction (μp₂ p) (U₂ p) (hU₂ p) (h ⟨p, hp⟩)
    ((localGLHomeomorph E n (.inr p)).symm (localGLHomeomorph E n (.inr p) x)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

omit [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))] in
/-- In matrix coordinates, the family `heckeTestFamily` with factors `fs₂ p` given by
`floc₀ p` at `p ∈ T₀` is the family `heckeMatrixTestFamily`. -/
theorem heckeTestFamily_eq_heckeMatrixTestFamily
    (T₀ : Finset (Langlands.Global.FinitePlace E))
    (floc₀ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
    (fs₂ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p)))
    (hfs₂ : ∀ p ∈ T₀, ∀ x : PlaceGroupPoints E GLₙ (.inr p),
      fs₂ p x = floc₀ p (localGLEquiv E n (.inr p) x))
    (h : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x))
    (p : Langlands.Global.FinitePlace E) (x : PlaceGroupPoints E GLₙ (.inr p)) :
    heckeTestFamily U₂ hU₂ μp₂ T₀ fs₂ h p x =
      heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p (localGLEquiv E n (.inr p) x) := by
  by_cases hp : p ∈ T₀
  · rw [heckeTestFamily_of_mem T₀ fs₂ h hp, heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hp]
    exact hfs₂ p hp x
  · rw [heckeTestFamily_of_notMem T₀ fs₂ h hp, heckeMatrixTestFamily_of_notMem E n T₀ floc₀ h hp]
    rfl

end SplitFamily

section Comparison

set_option maxHeartbeats 3200000

variable (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A] (n : ℕ)

open Classical in
/-- **The cuspidal trace comparison at Hecke tests, expanded over summands.** Let `p₁ ≠ p₂` be
finite places of `E`, let `s`, `sInf` be matrix charts of `A` at the other places, `U'` a family
of subgroups of the local points of `G' = Aˣ` and `c` a real number for which the comparison
clause `hGT` of the cuspidal trace comparison holds. Let `T₀` be a finite set of finite places
containing `p₁`, `p₂` and a place `u ≠ p₁, p₂`; let `floc₀ p` be test functions on `GL_n(E_p)`,
elliptically supported at `p₁`, `p₂`, matching `f'_j` at `p_j`, with vanishing constant terms
at `u`; let `fs₂ p` on `G(E_p)` be `floc₀ p` in matrix coordinates and `fs₁ p` on `G'(E_p)` be
`f'_j ∘ t_j` at `p_j` and `floc₀ p ∘ s p` at the other `p ∈ T₀`. Off `T₀` let `e x` be
isomorphisms `G'(E_x) ≃ G(E_x)` given by the charts `s x` in matrix coordinates, preserving
Haar measures `μp₁ x`, `μp₂ x` and compact open subgroups `U₁ x`, `U₂ x` with underlying
subgroups `U' x` and `GL_n(O_x)`. Let `P₂ j` be closed subspaces of `L²([G])` over which the
traces of test functions cuspidal at one place expand (`hexp₂`) and `P₁ i` closed subspaces of
`L²([G'])` over which the traces of all trace-class operators expand (`hexp₁`).

Then for every archimedean test `finf`, every finite set `T` of places off `T₀` and all Hecke
elements `h x` of `G(E_x)`, the tests `f₁ = heckeAdelicTest … fs₁ finf T (e^* h)` on `G'(𝔸_E)`
and `f₂ = heckeAdelicTest … fs₂ finf T h` on `G(𝔸_E)` are integrable, the compressions of
`R'(f₁)` to the `P₁ i` and of `R(f₂)` to the `P₂ j` are of trace class with traces summing to
`tr R'(f₁)` and `tr R(f₂)`, and `tr R'(f₁) = c · tr R(f₂)`. -/
theorem cuspidalHeckeTestComparison
    (hD : IsConnectedReductive Gₐ) (hG : IsConnectedReductive GLₙ)
    (p₁ p₂ : Langlands.Global.FinitePlace E)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁]
    [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsTopologicalRing Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
    [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂] [IsTopologicalRing Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    [MeasurableSpace Δ₁ˣ] [BorelSpace Δ₁ˣ] [MeasurableSpace Δ₂ˣ] [BorelSpace Δ₂ˣ]
    (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁))) [μ₁.IsHaarMeasure]
    (μ'₁ : Measure Δ₁ˣ) [μ'₁.IsHaarMeasure]
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂))) [μ₂.IsHaarMeasure]
    (μ'₂ : Measure Δ₂ˣ) [μ'₂.IsHaarMeasure]
    (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)) (c : ℝ)
    (hGT : ∀ S : Finset (Langlands.Global.FinitePlace E), p₁ ∈ S → p₂ ∈ S →
      ∀ (fInf : ArchimedeanGL.SmoothCompactKernel E n)
        (floc : ∀ p : Langlands.Global.FinitePlace E,
          SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
        (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ),
        IsEllipticSupported (floc p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ) →
        IsEllipticSupported (floc p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ) →
        IsDivisionRegularSupported (FiniteCompletion E p₁) Δ₁ (f'₁ : Δ₁ˣ → ℂ) →
        IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ) →
        AreMatching μ₁ μ'₁ (floc p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ)
          (f'₁ : Δ₁ˣ → ℂ) →
        AreMatching μ₂ μ'₂ (floc p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ)
          (f'₂ : Δ₂ˣ → ℂ) →
      ∀ u ∈ S, u ≠ p₁ → u ≠ p₂ →
        HasVanishingConstantTerms (floc u : GeneralLinear n (FiniteCompletion E u) → ℂ) →
      ∀ (φ' : ∀ p : Langlands.Global.FinitePlace E, PlaceGroupPoints E Gₐ (.inr p) → ℂ),
        (∀ x : PlaceGroupPoints E Gₐ (.inr p₁), φ' p₁ x =
          f'₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₁ x))) →
        (∀ x : PlaceGroupPoints E Gₐ (.inr p₂), φ' p₂ x =
          f'₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₂ x))) →
        (∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints E Gₐ (.inr p)),
          φ' p x = floc p (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv
            (finiteAlgebraPlaceUnitEquiv E A p x))) →
      ∀ (f : AdelicGroupPoints E GLₙ → ℂ) (f' : AdelicGroupPoints E Gₐ → ℂ),
        IsAdelicInfiniteFactorization E GLₙ S
          (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteEquiv E n x))
          (fun p x => floc p (localGLEquiv E n (.inr p) x))
          (fun p => glIntegralSubgroup E n p) f →
        IsAdelicInfiniteFactorization E Gₐ S
          (fun x => fInf.1.1
            (Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)))
          φ' (fun p => U' (.inr p)) f' →
        IsAdelicTestFunction E GLₙ f ∧ IsAdelicTestFunction E Gₐ f' ∧
        ∃ (hf' : Integrable f' (Measure.haar : Measure (AdelicGroupPoints E Gₐ)))
          (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ))),
          IsTraceClass (canonicalIntegratedAction E Gₐ hD f' hf') ∧
          IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) ∧
          operatorTrace (canonicalIntegratedAction E Gₐ hD f' hf') =
            (c : ℂ) * operatorTrace (canonicalIntegratedAction E GLₙ hG f hf))
    {J : Type} (P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
    [∀ j, CompleteSpace (P₂ j)]
    (hexp₂ : ∀ (f : AdelicGroupPoints E GLₙ → ℂ), IsAdelicTestFunction E GLₙ f →
      ∀ u : Langlands.Global.FinitePlace E,
        (∀ x y : AdelicGroupPoints E GLₙ,
          HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
            f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y))) →
      ∀ hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ)),
        IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) →
        (∀ j, IsTraceClass (E := (P₂ j : Submodule ℂ _))
          ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG f hf ∘L
            (P₂ j).subtypeL)) ∧
        HasSum (fun j => operatorTrace (E := (P₂ j : Submodule ℂ _))
            ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG f hf ∘L
              (P₂ j).subtypeL))
          (operatorTrace (canonicalIntegratedAction E GLₙ hG f hf)))
    {I : Type} (P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    [∀ i, CompleteSpace (P₁ i)]
    (hexp₁ : ∀ B : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ) →L[ℂ]
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ),
      IsTraceClass B →
      (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
        ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL)) ∧
      HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL))
        (operatorTrace B))
    {U₁ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
    {hU₁ : ∀ v, IsCompact (U₁ v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
    (hU₁' : ∀ v, v ≠ p₁ → v ≠ p₂ → (U₁ v).toSubgroup = U' (.inr v))
    {μp₁ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
    [∀ v, (μp₁ v).IsHaarMeasure]
    {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v))}
    {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E GLₙ (.inr v)))}
    (hU₂' : ∀ v, (U₂ v).toSubgroup = glIntegralSubgroup E n v)
    {μp₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLₙ (.inr v))}
    [∀ v, (μp₂ v).IsHaarMeasure]
    (T₀ : Finset (Langlands.Global.FinitePlace E)) (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (e : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      PlaceGroupPoints E Gₐ (.inr x.1) ≃ₜ* PlaceGroupPoints E GLₙ (.inr x.1))
    (hes : ∀ (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀}) (h₁ : x.1 ≠ p₁)
      (h₂ : x.1 ≠ p₂) (y : PlaceGroupPoints E Gₐ (.inr x.1)),
      localGLEquiv E n (.inr x.1) (e x y) =
        Units.mapEquiv (s x.1 h₁ h₂).toRingEquiv.toMulEquiv
          (finiteAlgebraPlaceUnitEquiv E A x.1 y))
    (he : ∀ x, MeasurePreserving (e x) (μp₁ x) (μp₂ x))
    (hKL : ∀ (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀})
      (y : PlaceGroupPoints E Gₐ (.inr x.1)), y ∈ U₁ x ↔ e x y ∈ U₂ x)
    (floc₀ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (GeneralLinear n (FiniteCompletion E p)))
    (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ)
    (hell₁ : IsEllipticSupported (floc₀ p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ))
    (hell₂ : IsEllipticSupported (floc₀ p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ))
    (hreg₁ : IsDivisionRegularSupported (FiniteCompletion E p₁) Δ₁ (f'₁ : Δ₁ˣ → ℂ))
    (hreg₂ : IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ))
    (hmatch₁ : AreMatching μ₁ μ'₁ (floc₀ p₁ : GeneralLinear n (FiniteCompletion E p₁) → ℂ)
      (f'₁ : Δ₁ˣ → ℂ))
    (hmatch₂ : AreMatching μ₂ μ'₂ (floc₀ p₂ : GeneralLinear n (FiniteCompletion E p₂) → ℂ)
      (f'₂ : Δ₂ˣ → ℂ))
    (u : Langlands.Global.FinitePlace E) (hu : u ∈ T₀) (hu₁ : u ≠ p₁) (hu₂ : u ≠ p₂)
    (hcusp : HasVanishingConstantTerms
      (floc₀ u : GeneralLinear n (FiniteCompletion E u) → ℂ))
    (fs₁ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p)))
    (fs₂ : ∀ p : Langlands.Global.FinitePlace E,
      SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p)))
    (hfs₂ : ∀ p ∈ T₀, ∀ x : PlaceGroupPoints E GLₙ (.inr p),
      fs₂ p x = floc₀ p (localGLEquiv E n (.inr p) x))
    (hfs₁₁ : ∀ x : PlaceGroupPoints E Gₐ (.inr p₁), fs₁ p₁ x =
      f'₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₁ x)))
    (hfs₁₂ : ∀ x : PlaceGroupPoints E Gₐ (.inr p₂), fs₁ p₂ x =
      f'₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₂ x)))
    (hfs₁ : ∀ p ∈ T₀, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints E Gₐ (.inr p)),
      fs₁ p x = floc₀ p (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv
        (finiteAlgebraPlaceUnitEquiv E A p x)))
    (finf : SmoothCompactKernel E n)
    (T : Finset {p : Langlands.Global.FinitePlace E // p ∉ T₀})
    (h : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp₂ x) (U₂ x) (hU₂ x)) :
    ∃ (hf₁ : Integrable (heckeAdelicTest (divisionInfiniteChart E A n sInf) U₁ hU₁ μp₁ T₀ fs₁
          finf T fun x =>
            Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
              (hU₂ x) (he x) (hKL x) (h x))
          (Measure.haar : Measure (AdelicGroupPoints E Gₐ)))
      (hf₂ : Integrable (heckeAdelicTest (GeneralLinearGroupPoints.infiniteHomeomorph E n) U₂
          hU₂ μp₂ T₀ fs₂ finf T h)
        (Measure.haar : Measure (AdelicGroupPoints E GLₙ))),
      (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
        ((P₁ i).orthogonalProjectionOnto ∘L canonicalIntegratedAction E Gₐ hD _ hf₁ ∘L
          (P₁ i).subtypeL)) ∧
      HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L canonicalIntegratedAction E Gₐ hD _ hf₁ ∘L
            (P₁ i).subtypeL))
        (operatorTrace (canonicalIntegratedAction E Gₐ hD _ hf₁)) ∧
      (∀ j, IsTraceClass (E := (P₂ j : Submodule ℂ _))
        ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG _ hf₂ ∘L
          (P₂ j).subtypeL)) ∧
      HasSum (fun j => operatorTrace (E := (P₂ j : Submodule ℂ _))
          ((P₂ j).orthogonalProjectionOnto ∘L canonicalIntegratedAction E GLₙ hG _ hf₂ ∘L
            (P₂ j).subtypeL))
        (operatorTrace (canonicalIntegratedAction E GLₙ hG _ hf₂)) ∧
      operatorTrace (canonicalIntegratedAction E Gₐ hD _ hf₁) =
        (c : ℂ) * operatorTrace (canonicalIntegratedAction E GLₙ hG _ hf₂) := by
  have hne₁ : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ → p ≠ p₁ :=
    fun p hp hpp => hp (hpp ▸ hp₁)
  have hne₂ : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ → p ≠ p₂ :=
    fun p hp hpp => hp (hpp ▸ hp₂)
  have hsub : ∀ p ∈ T₀, p ∈ T₀ ∪ T.map (Function.Embedding.subtype _) :=
    fun p hp => Finset.mem_union_left _ hp
  -- the split factorization
  have hfact₂ : IsAdelicInfiniteFactorization E GLₙ (T₀ ∪ T.map (Function.Embedding.subtype _))
      (fun x => finf.1.1 (GeneralLinearGroupPoints.infiniteEquiv E n x))
      (fun p x => heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p (localGLEquiv E n (.inr p) x))
      (fun p => glIntegralSubgroup E n p)
      (heckeAdelicTest (GeneralLinearGroupPoints.infiniteHomeomorph E n) U₂ hU₂ μp₂ T₀ fs₂
        finf T h) := by
    intro x
    have hset : {y : AdelicGroupPoints E GLₙ | ∀ p ∉ T₀ ∪ T.map (Function.Embedding.subtype _),
          atPlace E GLₙ (.inr p) y ∈ U₂ p} =
        {y : AdelicGroupPoints E GLₙ | ∀ p ∉ T₀ ∪ T.map (Function.Embedding.subtype _),
          atPlace E GLₙ (.inr p) y ∈ glIntegralSubgroup E n p} := by
      ext y
      refine forall₂_congr fun p _ => ?_
      rw [← hU₂' p]
      rfl
    unfold heckeAdelicTest
    rw [hset]
    congr 1
    funext y
    congr 1
    exact Finset.prod_congr rfl fun p _ =>
      heckeTestFamily_eq_heckeMatrixTestFamily E n T₀ floc₀ fs₂ hfs₂ h p _
  -- the division factorization
  have hfact₁ : IsAdelicInfiniteFactorization E Gₐ (T₀ ∪ T.map (Function.Embedding.subtype _))
      (fun x => finf.1.1
        (Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)))
      (fun p => ⇑(heckeTestFamily U₁ hU₁ μp₁ T₀ fs₁ (fun x =>
        Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
          (hU₂ x) (he x) (hKL x) (h x)) p))
      (fun p => U' (.inr p))
      (heckeAdelicTest (divisionInfiniteChart E A n sInf) U₁ hU₁ μp₁ T₀ fs₁ finf T fun x =>
        Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
          (hU₂ x) (he x) (hKL x) (h x)) := by
    intro x
    have hset : {y : AdelicGroupPoints E Gₐ | ∀ p ∉ T₀ ∪ T.map (Function.Embedding.subtype _),
          atPlace E Gₐ (.inr p) y ∈ U₁ p} =
        {y : AdelicGroupPoints E Gₐ | ∀ p ∉ T₀ ∪ T.map (Function.Embedding.subtype _),
          atPlace E Gₐ (.inr p) y ∈ U' (.inr p)} := by
      ext y
      refine forall₂_congr fun p hp => ?_
      have hpT : p ∉ T₀ := fun h => hp (Finset.mem_union_left _ h)
      rw [← hU₁' p (hne₁ p hpT) (hne₂ p hpT)]
      rfl
    unfold heckeAdelicTest
    rw [hset]
    rfl
  obtain ⟨htest₂, -, hf₁, hf₂, htc₁, htc₂, htr⟩ :=
    hGT (T₀ ∪ T.map (Function.Embedding.subtype _)) (hsub p₁ hp₁) (hsub p₂ hp₂) finf
      (heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h) f'₁ f'₂
      (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hp₁]; exact hell₁)
      (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hp₂]; exact hell₂)
      hreg₁ hreg₂
      (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hp₁]; exact hmatch₁)
      (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hp₂]; exact hmatch₂)
      u (hsub u hu) hu₁ hu₂
      (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hu]; exact hcusp)
      (fun p => ⇑(heckeTestFamily U₁ hU₁ μp₁ T₀ fs₁ (fun x =>
        Hecke.HeckeAlgebra.Corner.pullback (e x) (μp₁ x) (μp₂ x) (U₁ x) (hU₁ x) (U₂ x)
          (hU₂ x) (he x) (hKL x) (h x)) p))
      (fun x => by rw [heckeTestFamily_of_mem T₀ fs₁ _ hp₁]; exact hfs₁₁ x)
      (fun x => by rw [heckeTestFamily_of_mem T₀ fs₁ _ hp₂]; exact hfs₁₂ x)
      (fun p _ h₁ h₂ x => by
        by_cases hp : p ∈ T₀
        · rw [heckeTestFamily_of_mem T₀ fs₁ _ hp, heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hp]
          exact hfs₁ p hp h₁ h₂ x
        · rw [heckeTestFamily_of_notMem T₀ fs₁ _ hp, ← hes ⟨p, hp⟩ h₁ h₂ x,
            heckeMatrixTestFamily_of_notMem E n T₀ floc₀ h hp]
          rfl)
      _ _ hfact₂ hfact₁
  refine ⟨hf₁, hf₂, (hexp₁ _ htc₁).1, (hexp₁ _ htc₁).2, ?_, ?_, htr⟩
  · exact (hexp₂ _ htest₂ u (fun x y =>
      hasVanishingConstantTerms_translate_of_factorization E n _ _
        (fun p => ⇑(heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p)) _ _ hfact₂ u (hsub u hu)
        (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hu]; exact hcusp) x y) hf₂ htc₂).1
  · exact (hexp₂ _ htest₂ u (fun x y =>
      hasVanishingConstantTerms_translate_of_factorization E n _ _
        (fun p => ⇑(heckeMatrixTestFamily E n U₂ hU₂ μp₂ T₀ floc₀ h p)) _ _ hfact₂ u (hsub u hu)
        (by rw [heckeMatrixTestFamily_of_mem E n T₀ floc₀ h hu]; exact hcusp) x y) hf₂ htc₂).2

end Comparison

end Langlands.TraceFormula
