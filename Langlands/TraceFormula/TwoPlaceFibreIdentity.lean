import Langlands.TraceFormula.TwoPlaceGlobalChoices

/-!
# The fibre identity of the comparison of a division algebra with `GL_n`

For the subgroups and Haar measures of `Langlands.TraceFormula.TwoPlaceGlobalChoices`, the
cuspidal trace comparison, the spectral expansions of both sides and the exact trace
factorizations of the summands give the following identity. For a summand `i₀` of `L²([G'])`,
the sum of the products of the local characters at the places of a finite set `T₀` over the
summands of `L²([G'])` with the Hecke characters and archimedean component of `i₀` equals the
same sum over the summands of `L²([GL_n])` with these Hecke characters and archimedean
component. See the paired Markdown.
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

local instance twoPlaceFibreIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance twoPlaceFibreSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance twoPlaceFibreMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance twoPlaceFibreBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance twoPlaceFibreInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance twoPlaceFibreInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)}
  {hU' : ∀ p : Langlands.Global.FinitePlace E,
    IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
      IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))}
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  {ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁))}
  {ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂))}
  [∀ v, (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure]
  {s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))}
  {hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
    U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (p.adicCompletionIntegers E).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv E A p).trans
        (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom}
  {T₀ : Finset (Langlands.Global.FinitePlace E)}

variable (U' hU' ν₁ ν₂ s) in
/-- The pullback of Hecke algebras of `GL_n(E_x)` relative to `GL_n(O_x)` to Hecke algebras of
`G'(E_x)` relative to `U' x`, along `twoPlaceLocalEquiv`, at the places `x ∉ T₀`. -/
abbrev twoPlacePullback (hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁)
      (h₂ : p ≠ p₂),
    U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (p.adicCompletionIntegers E).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv E A p).trans
        (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀) (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀}) :
    Hecke.HeckeAlgebra.Corner (splitLocalHaar E n x.1) (splitIntegralSubgroup E n x.1)
        (isCompact_splitIntegralSubgroup E n x.1) →ₐ[ℂ]
      Hecke.HeckeAlgebra.Corner (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ x.1)
        (divisionCompSubgroup E A U' hU' x.1) (hU' x.1).2 :=
  Hecke.HeckeAlgebra.Corner.pullback (twoPlaceLocalEquiv n s hp₁ hp₂ x) _ _ _ _ _ _
    (measurePreserving_twoPlaceLocalEquiv n U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x)
    (mem_iff_twoPlaceLocalEquiv n U' hU' s hU's hp₁ hp₂ x)

set_option maxHeartbeats 12800000 in
/-- **The fibre identity.** Assume the archimedean character separation and trace class
statements. Let `s`, `sInf`, `U'`, `c` be data of the cuspidal trace comparison between
`G' = Aˣ` and `GL_n` for the measures `μ_j`, `μ'_j` of `TwoPlaceGlobalChoices`, with comparison
clause `hGT` and box clause `hbox`. Let `P₂ j` and `P₁ i` be families of summands of `L²([GL_n])`
and of `L²([G'])` over which the traces expand (`hexp₂`, `hexp₁`), with factorization data
`D₂ j`, `D₁ i` for the chosen subgroups and measures. Let `T₀ ∋ p₁, p₂, u` with `u ≠ p₁, p₂`
and let `i₀` be a summand of `L²([G'])` with lines of fixed vectors off `T₀`. Then for all test
functions at the places of `T₀` as in `cuspidalHeckeTestComparison` (matching and elliptic at
`p₁`, `p₂`, cuspidal at `u`), the sum of `∏_{p ∈ T₀} Θ_{i,p}(fs₁ p)` over the summands of
`L²([G'])` with the Hecke characters and archimedean component of `i₀` equals the sum of
`∏_{p ∈ T₀} Θ_{j,p}(fs₂ p)` over the summands of `L²([GL_n])` with these Hecke characters and
archimedean component. -/
theorem twoPlaceFibreIdentity
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
    (hp : p₁ ≠ p₂)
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
    (hμ₁ : μ₁ = (splitLocalHaar E n p₁).map (splitLocalChart E n p₁))
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂))) [μ₂.IsHaarMeasure]
    (hμ₂ : μ₂ = (splitLocalHaar E n p₂).map (splitLocalChart E n p₂))
    (μ'₁ : Measure Δ₁ˣ) [μ'₁.IsHaarMeasure]
    (hμ'₁ : μ'₁ = ν₁.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
    (μ'₂ : Measure Δ₂ˣ) [μ'₂.IsHaarMeasure]
    (hμ'₂ : μ'₂ = ν₂.map (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (c : ℝ) (hc : 0 < c)
    (hbox : ∀ (μinf : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf.IsHaarMeasure]
          (W : Set (InfiniteAdelicGroupPoints E GLₙ))
          (V₁ : Set (GeneralLinear n (FiniteCompletion E p₁)))
          (V₂ : Set (GeneralLinear n (FiniteCompletion E p₂)))
          (V'₁ : Set Δ₁ˣ) (V'₂ : Set Δ₂ˣ),
        MeasurableSet W → μinf W ≠ 0 → μinf W ≠ ⊤ →
        MeasurableSet V₁ → μ₁ V₁ ≠ 0 → μ₁ V₁ ≠ ⊤ →
        MeasurableSet V₂ → μ₂ V₂ ≠ 0 → μ₂ V₂ ≠ ⊤ →
        MeasurableSet V'₁ → μ'₁ V'₁ ≠ 0 → μ'₁ V'₁ ≠ ⊤ →
        MeasurableSet V'₂ → μ'₂ V'₂ ≠ 0 → μ'₂ V'₂ ≠ ⊤ →
        ENNReal.ofReal c *
            (Measure.haar : Measure (AdelicGroupPoints E GLₙ))
              {y | infinite E GLₙ y ∈ W ∧
                localGLEquiv E n (.inr p₁) (atPlace E GLₙ (.inr p₁) y) ∈ V₁ ∧
                localGLEquiv E n (.inr p₂) (atPlace E GLₙ (.inr p₂) y) ∈ V₂ ∧
                ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
                  atPlace E GLₙ (.inr p) y ∈ glIntegralSubgroup E n p} *
            μ'₁ V'₁ * μ'₂ V'₂ =
          (Measure.haar : Measure (AdelicGroupPoints E Gₐ))
              {y | (GeneralLinearGroupPoints.infiniteEquiv E n).symm
                    (Units.mapEquiv sInf.toRingEquiv.toMulEquiv
                      (finiteAlgebraInfiniteUnitEquiv E A (infinite E Gₐ y))) ∈ W ∧
                Units.mapEquiv t₁.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv E A p₁ (atPlace E Gₐ (.inr p₁) y)) ∈ V'₁ ∧
                Units.mapEquiv t₂.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv E A p₂ (atPlace E Gₐ (.inr p₂) y)) ∈ V'₂ ∧
                ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
                  atPlace E Gₐ (.inr p) y ∈ U' (.inr p)} *
            μ₁ V₁ * μ₂ V₂)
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
    (μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf₂.IsHaarMeasure]
    (μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)) [μinf₁.IsHaarMeasure]
    (hμinf : μinf₁ = μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph E n).trans
      (divisionInfiniteChart E A n sInf).symm))
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ (P₂ j))
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (i₀ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1})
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
        (finiteAlgebraPlaceUnitEquiv E A p x))) :
    ∑' i : {i : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
            (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1} //
          (∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
            ((D₁ i.1).heckeCharacter x (i.2 x x.2)).comp
                (twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x) =
              ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
                (twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x)) ∧
          ArchimedeanUnitary.UnitarilyEquivalent
            ((D₁ i.1).archimedeanTransport (divisionInfiniteChart E A n sInf))
            ((D₁ i₀.1).archimedeanTransport (divisionInfiniteChart E A n sInf))},
        ∏ p ∈ T₀, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p)
          ((D₁ i.1.1).ρ p) ((D₁ i.1.1).admissible p) (fs₁ p) =
      ∑' j : {j : {j : J // ∀ p ∉ T₀, Module.finrank ℂ
            (fixedVectors ((D₂ j).ρ p) (splitIntegralSubgroup E n p).toSubgroup) = 1} //
          (∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
            (D₂ j.1).heckeCharacter x (j.2 x x.2) =
              ((D₁ i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
                (twoPlacePullback U' hU' ν₁ ν₂ s hU's hp₁ hp₂ x)) ∧
          ArchimedeanUnitary.UnitarilyEquivalent
            ((D₂ j.1).archimedeanTransport (GeneralLinearGroupPoints.infiniteHomeomorph E n))
            ((D₁ i₀.1).archimedeanTransport (divisionInfiniteChart E A n sInf))},
        ∏ p ∈ T₀, Character.distribution (splitLocalHaar E n p) ((D₂ j.1.1).ρ p)
          ((D₂ j.1.1).admissible p) (fs₂ p) := by
  have hne₁ : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ → p ≠ p₁ :=
    fun p hp hpp => hp (hpp ▸ hp₁)
  have hne₂ : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ → p ≠ p₂ :=
    fun p hp hpp => hp (hpp ▸ hp₂)
  have hcmp := fun finf T h => cuspidalHeckeTestComparison E A n hD hG p₁ p₂ Δ₁ t₁ Δ₂ t₂
    μ₁ μ'₁ μ₂ μ'₂ s sInf U' c hGT P₂ hexp₂ P₁ hexp₁ (U₁ := divisionCompSubgroup E A U' hU')
    (hU₁ := fun v => (hU' v).2) (fun _ _ _ => rfl) (μp₁ := divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂)
    (U₂ := splitIntegralSubgroup E n) (hU₂ := isCompact_splitIntegralSubgroup E n)
    (fun _ => rfl) (μp₂ := splitLocalHaar E n) T₀ hp₁ hp₂ (twoPlaceLocalEquiv n s hp₁ hp₂)
    (fun x _ _ y => localGLEquiv_divisionSplitLocalEquiv E A n x.1 _ y)
    (measurePreserving_twoPlaceLocalEquiv n U' hU' ν₁ ν₂ s hU's hp₁ hp₂)
    (mem_iff_twoPlaceLocalEquiv n U' hU' s hU's hp₁ hp₂) floc₀ f'₁ f'₂ hell₁ hell₂ hreg₁ hreg₂
    hmatch₁ hmatch₂ u hu hu₁ hu₂ hcusp fs₁ fs₂ hfs₂ hfs₁₁ hfs₁₂ hfs₁ finf T h
  have hμ : μinf₁.map (divisionInfiniteChart E A n sInf) =
      μinf₂.map (GeneralLinearGroupPoints.infiniteHomeomorph E n) := by
    rw [hμinf, Measure.map_map (map_continuous _).measurable (map_continuous _).measurable]
    congr 1
    ext x
    simp
  refine tsum_heckeArchimedeanFibre_eq (divisionInfiniteChart E A n sInf)
    (GeneralLinearGroupPoints.infiniteHomeomorph E n) harch htc hμ P₁ D₁ P₂ D₂ T₀
    (fun p hp => divisionLocalHaar_comp_of_ne U' hU' ν₁ ν₂ (hne₁ p hp) (hne₂ p hp))
    (fun i p hp => finrank_fixedVectors_divisionCompSubgroup n U' hU' ν₁ ν₂ s hU's p
      (hne₁ p hp) (hne₂ p hp) ((D₁ i).ρ p) ((D₁ i).admissible p) ((D₁ i).irreducible p))
    (fun p _ => splitLocalHaar_integral E n p)
    (fun j p _ => finrank_fixedVectors_splitIntegralSubgroup n E p ((D₂ j).ρ p)
      ((D₂ j).admissible p) ((D₂ j).irreducible p))
    (twoPlaceLocalEquiv n s hp₁ hp₂)
    (measurePreserving_twoPlaceLocalEquiv n U' hU' ν₁ ν₂ s hU's hp₁ hp₂)
    (mem_iff_twoPlaceLocalEquiv n U' hU' s hU's hp₁ hp₂) fs₁ fs₂ (c : ℂ) hcmp i₀
    ((D₁ i₀.1).c : ℂ) (by exact_mod_cast (D₁ i₀.1).c_pos.ne')
    (fun i => by exact_mod_cast SummandFactorization.c_eq (D₁ i) (D₁ i₀.1)) (fun j => ?_)
  have h := constant_mul_eq_of_twoPlaceChoices p₁ p₂ hp Δ₁ t₁ Δ₂ t₂ μ₁ hμ₁ μ₂ hμ₂ ν₁ ν₂
    μ'₁ hμ'₁ μ'₂ hμ'₂ sInf U' hU' c hc hbox μinf₂ μinf₁ hμinf (D₁ i₀.1) (D₂ j)
  exact_mod_cast h

end Langlands.TraceFormula
