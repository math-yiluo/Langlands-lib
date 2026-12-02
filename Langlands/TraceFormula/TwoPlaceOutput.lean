import Langlands.TraceFormula.TwoPlaceGlobalIdentity
import Langlands.TraceFormula.TwoPlaceOutputHelpers
import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceTraceReduction
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement

/-!
# The two-place trace identity from the global comparison

The identity of `Langlands.TraceFormula.TwoPlaceGlobalIdentity`, with the test at the auxiliary
place `u` chosen to isolate a supercuspidal representation, gives the conclusion of the
two-place trace identity (`Langlands.JacquetLanglands.HasTwoPlaceTraceIdentity`) at the local
model `K_{p₁}`, `Δ₁` of the division algebra. See the paired Markdown.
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

local instance twoPlaceOutputIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance twoPlaceOutputSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance twoPlaceOutputMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance twoPlaceOutputBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance twoPlaceOutputInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance twoPlaceOutputInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false

section Weight

variable {E : Type} [Field E] [NumberField E] {n : ℕ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]

/-- **The weight at the auxiliary place.** Let `φ` be a test function on `GL_n(E_u)` with trace
`1` on an irreducible admissible representation `π` with scalar character `η`, and trace `0` on
the irreducible admissible representations with scalar character `η` inequivalent to `π`. For
an irreducible admissible representation `σ` of the local points `GL_n(E_u)` on which the scalar
matrices act through `η`, the trace of `φ` in matrix coordinates is `1` (and `σ ≅ π` in matrix
coordinates) or `0`. -/
theorem auxWeight_eq_one_or_zero (u : Langlands.Global.FinitePlace E)
    [T2Space (GeneralLinear n (FiniteCompletion E u))]
    [LocallyCompactSpace (GeneralLinear n (FiniteCompletion E u))]
    [TotallyDisconnectedSpace (GeneralLinear n (FiniteCompletion E u))]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) V) (hπ : IsAdmissible π)
    (χu : (FiniteCompletion E u)ˣ →* ℂˣ)
    (φ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E u)))
    (hφ1 : Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) π hπ φ = 1)
    (hφ0 : ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible →
      (∀ t : (FiniteCompletion E u)ˣ, ρ (GeneralLinear.scalar t) = (χu t : ℂ) • 1) →
      IsEmpty (ρ.Equiv π) →
      Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) ρ hρ φ = 0)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr u)) W) (hσ : IsAdmissible σ)
    (hσirr : σ.IsIrreducible)
    (hσχ : ∀ t v, σ (splitLocalScalar E n u t) v = (χu t : ℂ) • v) :
    (Character.distribution (splitLocalHaar E n u) σ hσ
        (Hecke.TestFunction.pullback (splitLocalChart E n u).toHomeomorph φ) = 1 ∧
      Nonempty (Representation.Equiv (σ.comp (splitLocalChart E n u).symm.toMonoidHom) π)) ∨
      Character.distribution (splitLocalHaar E n u) σ hσ
        (Hecke.TestFunction.pullback (splitLocalChart E n u).toHomeomorph φ) = 0 := by
  have : ((splitLocalHaar E n u).map (splitLocalChart E n u)).IsHaarMeasure :=
    (splitLocalChart E n u).isHaarMeasure_map _
  rw [distribution_pullback_comp_symm (splitLocalChart E n u) (splitLocalHaar E n u)
    ((splitLocalHaar E n u).map (splitLocalChart E n u))
    ⟨(map_continuous _).measurable, rfl⟩ σ hσ φ]
  exact distribution_eq_one_or_zero _ π hπ φ hφ1 _ _ fun hE => hφ0 W _ _
    ((isIrreducible_comp_continuousMulEquiv_iff σ _).mpr hσirr)
    (fun t => LinearMap.ext fun v => hσχ t v) hE

/-- The weight at `u` of a split representation whose central character is `χu`. -/
theorem auxWeight_split (u : Langlands.Global.FinitePlace E)
    [T2Space (GeneralLinear n (FiniteCompletion E u))]
    [LocallyCompactSpace (GeneralLinear n (FiniteCompletion E u))]
    [TotallyDisconnectedSpace (GeneralLinear n (FiniteCompletion E u))]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) V) (hπ : IsAdmissible π)
    (χu : (FiniteCompletion E u)ˣ →* ℂˣ)
    (φ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E u)))
    (hφ1 : Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) π hπ φ = 1)
    (hφ0 : ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible →
      (∀ t : (FiniteCompletion E u)ˣ, ρ (GeneralLinear.scalar t) = (χu t : ℂ) • 1) →
      IsEmpty (ρ.Equiv π) →
      Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) ρ hρ φ = 0)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr u)) W) (hσ : IsAdmissible σ)
    (hσirr : σ.IsIrreducible) (hc : ∀ t, splitLocalCentral σ hσ hσirr t = (χu t : ℂ)) :
    Character.distribution (splitLocalHaar E n u) σ hσ
        (Hecke.TestFunction.pullback (splitLocalChart E n u).toHomeomorph φ) = 0 ∨
      Character.distribution (splitLocalHaar E n u) σ hσ
        (Hecke.TestFunction.pullback (splitLocalChart E n u).toHomeomorph φ) = 1 := by
  rcases auxWeight_eq_one_or_zero u π hπ χu φ hφ1 hφ0 σ hσ hσirr
    (fun t v => (splitLocalCentral_spec σ hσ hσirr t v).trans (by rw [hc t])) with h | h
  · exact Or.inr h.1
  · exact Or.inl h

/-- The weight at `u` of a representation whose matrix-coordinate form is `π` is `1`. -/
theorem auxWeight_eq_one (u : Langlands.Global.FinitePlace E)
    [T2Space (GeneralLinear n (FiniteCompletion E u))]
    [LocallyCompactSpace (GeneralLinear n (FiniteCompletion E u))]
    [TotallyDisconnectedSpace (GeneralLinear n (FiniteCompletion E u))]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) V) (hπ : IsAdmissible π)
    (φ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E u)))
    (hφ1 : Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) π hπ φ = 1)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr u)) W) (hσ : IsAdmissible σ)
    (he : Nonempty (Representation.Equiv (σ.comp (splitLocalChart E n u).symm.toMonoidHom) π)) :
    Character.distribution (splitLocalHaar E n u) σ hσ
      (Hecke.TestFunction.pullback (splitLocalChart E n u).toHomeomorph φ) = 1 := by
  have : ((splitLocalHaar E n u).map (splitLocalChart E n u)).IsHaarMeasure :=
    (splitLocalChart E n u).isHaarMeasure_map _
  rw [distribution_pullback_comp_symm (splitLocalChart E n u) (splitLocalHaar E n u)
    ((splitLocalHaar E n u).map (splitLocalChart E n u))
    ⟨(map_continuous _).measurable, rfl⟩ σ hσ φ,
    Character.distribution_eq_of_equiv _ _ hπ he.some]
  exact hφ1

end Weight

/-- The intertwining property of a local embedding, in matrix coordinates. -/
theorem summandLocal_intertwine {E : Type} [Field E] [NumberField E] {r : ℕ}
    (hG : IsConnectedReductive (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of E)))
    (p : Langlands.Global.FinitePlace E) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr p)) V)
    (j : V →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))))
    (hj : ∀ y x, j (ρ y x) = summandLocalAction hG p y (j x)) (g) (x : V) :
    j ((ρ.comp (splitLocalChart E (r + 1) p).symm.toMonoidHom) g x) =
      RestrictionSplitCentre.canonicalL2RightAction E _ centralSplitTorusCharacter hG
        (ofPlace E _ (.inr p) ((localGLEquiv E (r + 1) (.inr p)).symm g)) (j x) :=
  hj _ x

/-- A local representation embedded in `L²([GL_{r+1}])` at a finite place has, in matrix
coordinates, a unitary central character. -/
theorem nonempty_unitaryCentralCharacter_summandLocal {E : Type} [Field E] [NumberField E]
    {r : ℕ}
    (hG : IsConnectedReductive (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of E)))
    (p : Langlands.Global.FinitePlace E) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr p)) V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (j : V →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))))
    (hj0 : j ≠ 0) (hj : ∀ y x, j (ρ y x) = summandLocalAction hG p y (j x)) :
    Nonempty (UnitaryCentralCharacter (ρ.comp (splitLocalChart E (r + 1) p).symm.toMonoidHom)) := by
  have h1 := isAdmissible_comp_continuousMulEquiv ρ (splitLocalChart E (r + 1) p).symm hρ
  have h2 := (isIrreducible_comp_continuousMulEquiv_iff ρ (splitLocalChart E (r + 1) p).symm).mpr
    hirr
  have h3 : ∀ g x, j ((ρ.comp (splitLocalChart E (r + 1) p).symm.toMonoidHom) g x) =
      RestrictionSplitCentre.canonicalL2RightAction E _ centralSplitTorusCharacter hG
        (((ofPlace E _ (.inr p)).comp (splitLocalChart E (r + 1) p).symm.toMonoidHom) g)
        (j x) := fun g x => hj _ x
  exact nonempty_unitaryCentralCharacter_of_embedding _ h1 h2
    (RestrictionSplitCentre.canonicalL2RightAction E _ centralSplitTorusCharacter hG)
    (norm_canonicalL2RightAction hG) _ j hj0 h3

section SummandLocal

variable {E : Type} [Field E] [NumberField E] {r : ℕ}
  {hG : IsConnectedReductive (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
    (CommRingCat.of E))}
  [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace
    (PlaceGroupPoints E (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))
      (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))}
  {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))))}
  [CompleteSpace P]

set_option maxHeartbeats 3200000 in
/-- The local component of a cuspidal summand of `L²([GL_{r+1}])` at a finite place, in matrix
coordinates, is generic. -/
theorem SummandFactorization.isGeneric_local
    (hgen : Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E _ centralSplitTorusCharacter hG) P)
    (hPc : P ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E _
      centralSplitTorusCharacter parabolicDynamic hG)
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace E)
    (ψ : Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter (FiniteCompletion E p)) :
    Whittaker.IsGeneric ψ r
      ((D.ρ p).comp (splitLocalChart E (r + 1) p).symm.toMonoidHom) := by
  obtain ⟨j₀, hj₀0, hj₀P, hj₀⟩ := D.embedding p
  exact hgen E r hG P hP hPc p (D.V p)
    ((D.ρ p).comp (splitLocalChart E (r + 1) p).symm.toMonoidHom)
    ((isIrreducible_comp_continuousMulEquiv_iff (D.ρ p) (splitLocalChart E (r + 1) p).symm).mpr
      (D.irreducible p))
    (isAdmissible_comp_continuousMulEquiv (D.ρ p) (splitLocalChart E (r + 1) p).symm
      (D.admissible p)) j₀ hj₀0 hj₀P (summandLocal_intertwine hG p (D.ρ p) j₀ hj₀) ψ

set_option maxHeartbeats 3200000 in
/-- The local component of a summand of `L²([GL_{r+1}])` at a finite place, in matrix
coordinates, has a unitary central character. -/
theorem SummandFactorization.nonempty_unitaryCentralCharacter_local
    (D : SummandFactorization hG U hU μp μinf P) (p : Langlands.Global.FinitePlace E) :
    Nonempty (UnitaryCentralCharacter
      ((D.ρ p).comp (splitLocalChart E (r + 1) p).symm.toMonoidHom)) := by
  obtain ⟨j₀, hj₀0, -, hj₀⟩ := D.embedding p
  exact nonempty_unitaryCentralCharacter_summandLocal hG p (D.ρ p) (D.admissible p)
    (D.irreducible p) j₀ hj₀0 hj₀

end SummandLocal

section Output

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)}
  {hU' : ∀ p : Langlands.Global.FinitePlace E,
    IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
      IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))}
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  {ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁))}
  {ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂))}
  [hdlH : ∀ v, (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure]
  {s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))}
  {hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
    U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (p.adicCompletionIntegers E).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv E A p).trans
        (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom}
  {T₀ : Finset (Langlands.Global.FinitePlace E)}

set_option maxHeartbeats 12800000 in
open Classical in
/-- **The two-place trace identity at the local model.** In the setting of
`twoPlaceGlobalIdentity`, suppose that the division fibre of the base summand `i₀` is finite and
the split fibre has at most one element, that the split summands are cuspidal and their local
components generic (`hgen`), and that `φ` is a cuspidal test at `u` isolating a supercuspidal
representation `πu` with scalar character `χu`. Suppose finally that the local components of
`i₀` are `πu` at `u`, `B` at `p₁` and the trivial representation at `p₂`, through the charts.
Then the conclusion of the two-place trace identity holds for `K_{p₁}`, `Δ₁` and `B`. -/
theorem twoPlaceTraceIdentity_of_global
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
    (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁))) [hμ₁H : μ₁.IsHaarMeasure]
    (hμ₁ : μ₁ = (splitLocalHaar E n p₁).map (splitLocalChart E n p₁))
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂))) [hμ₂H : μ₂.IsHaarMeasure]
    (hμ₂ : μ₂ = (splitLocalHaar E n p₂).map (splitLocalChart E n p₂))
    (μ'₁ : Measure Δ₁ˣ) [hμ'₁H : μ'₁.IsHaarMeasure]
    (hμ'₁ : μ'₁ = ν₁.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
    (μ'₂ : Measure Δ₂ˣ) [hμ'₂H : μ'₂.IsHaarMeasure]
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
    [hP₂c : ∀ j, CompleteSpace (P₂ j)]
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
    [hP₁c : ∀ i, CompleteSpace (P₁ i)]
    (hexp₁ : ∀ B : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ) →L[ℂ]
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ),
      IsTraceClass B →
      (∀ i, IsTraceClass (E := (P₁ i : Submodule ℂ _))
        ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL)) ∧
      HasSum (fun i => operatorTrace (E := (P₁ i : Submodule ℂ _))
          ((P₁ i).orthogonalProjectionOnto ∘L B ∘L (P₁ i).subtypeL))
        (operatorTrace B))
    (μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)) [hμinf₂H : μinf₂.IsHaarMeasure]
    (μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)) [hμinf₁H : μinf₁.IsHaarMeasure]
    (hμinf : μinf₁ = μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph E n).trans
      (divisionInfiniteChart E A n sInf).symm))
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ (P₂ j))
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (i₀ : {i : I // ∀ p ∉ T₀, Module.finrank ℂ
      (fixedVectors ((D₁ i).ρ p) (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1})
    (u : Langlands.Global.FinitePlace E) (hu : u ∈ T₀) (hu₁ : u ≠ p₁) (hu₂ : u ≠ p₂)
    (r : ℕ) (hn : n = r + 1)
    [ValuativeRel (FiniteCompletion E p₁)] [IsNonarchimedeanLocalField (FiniteCompletion E p₁)]
    (hΔ₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = n ^ 2)
    (hirr₂ : ∀ j, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG) (P₂ j))
    (hcusp₂ : ∀ j, P₂ j ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLₙ
      centralSplitTorusCharacter parabolicDynamic hG)
    (hgen : Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (hfin₁ : Finite (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀))
    (hsub₂ : Subsingleton (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀))
    [T2Space (GeneralLinear n (FiniteCompletion E u))]
    [LocallyCompactSpace (GeneralLinear n (FiniteCompletion E u))]
    [TotallyDisconnectedSpace (GeneralLinear n (FiniteCompletion E u))]
    {Vu : Type} [AddCommGroup Vu] [Module ℂ Vu]
    (πu : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) Vu) (hπu : IsAdmissible πu)
    (χu : (FiniteCompletion E u)ˣ →* ℂˣ)
    (hπχ : ∀ t : (FiniteCompletion E u)ˣ, πu (GeneralLinear.scalar t) = (χu t : ℂ) • 1)
    (φ : SchwartzBruhat (GeneralLinear n (FiniteCompletion E u)))
    (hφ : HasVanishingConstantTerms (φ : GeneralLinear n (FiniteCompletion E u) → ℂ))
    (hφ1 : Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) πu hπu
      φ = 1)
    (hφ0 : ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n (FiniteCompletion E u)) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible →
      (∀ t : (FiniteCompletion E u)ˣ, ρ (GeneralLinear.scalar t) = (χu t : ℂ) • 1) →
      IsEmpty (ρ.Equiv πu) →
      Character.distribution ((splitLocalHaar E n u).map (splitLocalChart E n u)) ρ hρ φ = 0)
    (hbu : Nonempty (Representation.Equiv
      ((((D₁ i₀.1).ρ u).comp (divisionSplitLocalEquiv E A n u
        (s u hu₁ hu₂)).symm.toMonoidHom).comp (splitLocalChart E n u).symm.toMonoidHom) πu))
    (B : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ)
    (hb₁ : Nonempty (Representation.Equiv (((D₁ i₀.1).ρ p₁).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) B.representation))
    (hb₂ : Nonempty (Representation.Equiv (((D₁ i₀.1).ρ p₂).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom)
      (Representation.trivial ℂ Δ₂ˣ ℂ)))
    (hmeas₁ : ‹MeasurableSpace Δ₁ˣ› = borel Δ₁ˣ) (hmeas₂ : ‹MeasurableSpace Δ₂ˣ› = borel Δ₂ˣ) :
    HasTwoPlaceTraceIdentity (FiniteCompletion E p₁) Δ₁ r B := by
  classical
  subst hn
  subst hmeas₁ hmeas₂
  let : MeasurableSpace Δ₁ˣ := borel Δ₁ˣ
  let : MeasurableSpace Δ₂ˣ := borel Δ₂ˣ
  let : Fintype (twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀) :=
    Fintype.ofFinite _
  let : Fintype (twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀) :=
    Fintype.ofFinite _
  -- the central character of the base summand at `u`
  have hcent₀ : ∀ t, divisionPlaceCentral s u hu₁ hu₂ ((D₁ i₀.1).ρ u) ((D₁ i₀.1).admissible u)
      ((D₁ i₀.1).irreducible u) t = (χu t : ℂ) := by
    intro t
    obtain ⟨Eu⟩ := hbu
    let := (D₁ i₀.1).irreducible u
    have : Nontrivial ((D₁ i₀.1).V u) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (PlaceGroupPoints E Gₐ (.inr u)))
        ((D₁ i₀.1).ρ u).asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : (D₁ i₀.1).V u)
    have h1 := splitLocalCentral_spec (((D₁ i₀.1).ρ u).comp (divisionSplitLocalEquiv E A (r + 1) u
      (s u hu₁ hu₂)).symm.toMonoidHom) (isAdmissible_comp_continuousMulEquiv _ _
        ((D₁ i₀.1).admissible u))
      ((isIrreducible_comp_continuousMulEquiv_iff _ _).mpr ((D₁ i₀.1).irreducible u)) t v
    have h2 := Eu.toIntertwiningMap.isIntertwining' (GeneralLinear.scalar t)
    have h3 := LinearMap.congr_fun h2 v
    simp only [LinearMap.comp_apply] at h3
    change Eu (((D₁ i₀.1).ρ u) ((divisionSplitLocalEquiv E A (r + 1) u (s u hu₁ hu₂)).symm
      ((splitLocalChart E (r + 1) u).symm (GeneralLinear.scalar t))) v) = πu _ (Eu v) at h3
    rw [hπχ t] at h3
    change Eu ((((D₁ i₀.1).ρ u).comp (divisionSplitLocalEquiv E A (r + 1) u
      (s u hu₁ hu₂)).symm.toMonoidHom) (splitLocalScalar E (r + 1) u t) v) = _ at h3
    rw [h1, map_smul] at h3
    have hEv : Eu v ≠ 0 := fun h0 => hv (Eu.injective (h0.trans (map_zero Eu).symm))
    exact smul_left_injective ℂ hEv (h3.trans (by simp))
  -- the weights at `u` are `0` or `1` on the central-character fibres
  have hb₁01 : ∀ k : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀,
      divisionPlaceCentral s u hu₁ hu₂ ((D₁ k.1.1).ρ u) ((D₁ k.1.1).admissible u)
          ((D₁ k.1.1).irreducible u) =
        divisionPlaceCentral s u hu₁ hu₂ ((D₁ i₀.1).ρ u) ((D₁ i₀.1).admissible u)
          ((D₁ i₀.1).irreducible u) →
      (Character.distribution (splitLocalHaar E (r + 1) u)
          (((D₁ k.1.1).ρ u).comp (divisionSplitLocalEquiv E A (r + 1) u
            (s u hu₁ hu₂)).symm.toMonoidHom)
          (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ k.1.1).admissible u))
          (Hecke.TestFunction.pullback (splitLocalChart E (r + 1) u).toHomeomorph φ) = 0 ∨
        Character.distribution (splitLocalHaar E (r + 1) u)
          (((D₁ k.1.1).ρ u).comp (divisionSplitLocalEquiv E A (r + 1) u
            (s u hu₁ hu₂)).symm.toMonoidHom)
          (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ k.1.1).admissible u))
          (Hecke.TestFunction.pullback (splitLocalChart E (r + 1) u).toHomeomorph φ) = 1) := by
    intro k hk
    exact auxWeight_split u πu hπu χu φ hφ1 hφ0 _ _ _
      (fun t => (DFunLike.congr_fun hk t).trans (hcent₀ t))
  have hb₂01 : ∀ k : twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀,
      splitLocalCentral ((D₂ k.1.1).ρ u) ((D₂ k.1.1).admissible u)
          ((D₂ k.1.1).irreducible u) =
        divisionPlaceCentral s u hu₁ hu₂ ((D₁ i₀.1).ρ u) ((D₁ i₀.1).admissible u)
          ((D₁ i₀.1).irreducible u) →
      (Character.distribution (splitLocalHaar E (r + 1) u) ((D₂ k.1.1).ρ u)
          ((D₂ k.1.1).admissible u)
          (Hecke.TestFunction.pullback (splitLocalChart E (r + 1) u).toHomeomorph φ) = 0 ∨
        Character.distribution (splitLocalHaar E (r + 1) u) ((D₂ k.1.1).ρ u)
          ((D₂ k.1.1).admissible u)
          (Hecke.TestFunction.pullback (splitLocalChart E (r + 1) u).toHomeomorph φ) = 1) := by
    intro k hk
    exact auxWeight_split u πu hπu χu φ hφ1 hφ0 _ _ _
      (fun t => (DFunLike.congr_fun hk t).trans (hcent₀ t))
  -- the weight of the base summand at `u` is `1`
  have hb₀ : Character.distribution (splitLocalHaar E (r + 1) u)
      (((D₁ i₀.1).ρ u).comp (divisionSplitLocalEquiv E A (r + 1) u
        (s u hu₁ hu₂)).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ i₀.1).admissible u))
      (Hecke.TestFunction.pullback (splitLocalChart E (r + 1) u).toHomeomorph φ) = 1 :=
    auxWeight_eq_one u πu hπu φ hφ1 _ _ hbu
  -- the identity at the two ramified places, for all test data
  have H := fun (x : SchwartzBruhat (GeneralLinear (r + 1) (FiniteCompletion E p₁)) ×
      SchwartzBruhat Δ₁ˣ × SchwartzBruhat (GeneralLinear (r + 1) (FiniteCompletion E p₂)) ×
      SchwartzBruhat Δ₂ˣ)
      (hx : IsEllipticSupported (x.1 : GeneralLinear (r + 1) (FiniteCompletion E p₁) → ℂ) ∧
        IsEllipticSupported (x.2.2.1 : GeneralLinear (r + 1) (FiniteCompletion E p₂) → ℂ) ∧
        IsDivisionRegularSupported (FiniteCompletion E p₁) Δ₁ (x.2.1 : Δ₁ˣ → ℂ) ∧
        IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (x.2.2.2 : Δ₂ˣ → ℂ) ∧
        AreMatching μ₁ μ'₁ (x.1 : GeneralLinear (r + 1) (FiniteCompletion E p₁) → ℂ)
          (x.2.1 : Δ₁ˣ → ℂ) ∧
        AreMatching μ₂ μ'₂ (x.2.2.1 : GeneralLinear (r + 1) (FiniteCompletion E p₂) → ℂ)
          (x.2.2.2 : Δ₂ˣ → ℂ)) =>
    twoPlaceGlobalIdentity (hU's := hU's) harch htc hp Δ₁ t₁ Δ₂ t₂ μ₁ hμ₁ μ₂ hμ₂ μ'₁ hμ'₁ μ'₂
      hμ'₂ sInf c hc hbox hGT P₂ hexp₂ P₁ hexp₁ μinf₂ μinf₁ hμinf D₁ D₂ hp₁ hp₂ i₀ u hu hu₁ hu₂
      x.1 x.2.2.1 x.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 φ hφ
  obtain ⟨S₁, S₂, hS₁, hsum⟩ := exists_weightReindex H hb₁01 hb₂01
  -- the base summand as a member of the division fibre
  let k₀ : twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀ :=
    ⟨i₀, fun _ => rfl, (D₁ i₀.1).unitarilyEquivalent_archimedeanTransport_refl _⟩
  have hk₀ : S₁ k₀ := (hS₁ k₀).2 ⟨⟨fun _ _ => rfl, rfl⟩, hb₀⟩
  -- the local fields and their groups
  let : ValuativeRel (FiniteCompletion E p₂) := FiniteCompletion.valuativeRel p₂
  have : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
    FiniteCompletion.isNonarchimedeanLocalField p₂
  have := JacquetLanglands.generalLinear_t2Space (FiniteCompletion E p₁) (r + 1)
  have := JacquetLanglands.generalLinear_locallyCompactSpace (FiniteCompletion E p₁) (r + 1)
  have := JacquetLanglands.generalLinear_totallyDisconnectedSpace (FiniteCompletion E p₁) (r + 1)
  have := JacquetLanglands.generalLinear_t2Space (FiniteCompletion E p₂) (r + 1)
  have := JacquetLanglands.generalLinear_locallyCompactSpace (FiniteCompletion E p₂) (r + 1)
  have := JacquetLanglands.generalLinear_totallyDisconnectedSpace (FiniteCompletion E p₂) (r + 1)
  have := JacquetLanglands.units_isTopologicalGroup (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_t2Space (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_locallyCompactSpace (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_totallyDisconnectedSpace (FiniteCompletion E p₁) Δ₁
  have := JacquetLanglands.units_isTopologicalGroup (FiniteCompletion E p₂) Δ₂
  have := JacquetLanglands.units_t2Space (FiniteCompletion E p₂) Δ₂
  have := JacquetLanglands.units_locallyCompactSpace (FiniteCompletion E p₂) Δ₂
  have := JacquetLanglands.units_totallyDisconnectedSpace (FiniteCompletion E p₂) Δ₂
  obtain ⟨ψ₁⟩ := Langlands.HarmonicAnalysis.nonempty_unitaryAdditiveCharacter
    (FiniteCompletion E p₁)
  obtain ⟨ψ₂⟩ := Langlands.HarmonicAnalysis.nonempty_unitaryAdditiveCharacter
    (FiniteCompletion E p₂)
  refine ⟨FiniteCompletion E p₂, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.charZero_of_charZero E _, Δ₂, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hΔ₂, {k // S₂ k}, Fintype.ofFinite _,
    ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub₂ _ _)⟩,
    fun j => SmoothRep.of (((D₂ j.1.1.1).ρ p₁).comp
      (splitLocalChart E (r + 1) p₁).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₂ j.1.1.1).admissible p₁)).1,
    fun j => SmoothRep.of (((D₂ j.1.1.1).ρ p₂).comp
      (splitLocalChart E (r + 1) p₂).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₂ j.1.1.1).admissible p₂)).1,
    ψ₁, ψ₂,
    fun j => SummandFactorization.isGeneric_local hgen (hirr₂ j.1.1.1) (hcusp₂ j.1.1.1)
      (D₂ j.1.1.1) p₁ ψ₁,
    fun j => SummandFactorization.isGeneric_local hgen (hirr₂ j.1.1.1) (hcusp₂ j.1.1.1)
      (D₂ j.1.1.1) p₂ ψ₂,
    {k // S₁ k}, Fintype.ofFinite _,
    fun i => SmoothRep.of (((D₁ i.1.1.1).ρ p₁).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ i.1.1.1).admissible p₁)).1,
    fun i => SmoothRep.of (((D₁ i.1.1.1).ρ p₂).comp
      (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ i.1.1.1).admissible p₂)).1,
    fun i => isAdmissible_comp_continuousMulEquiv _ _ ((D₁ i.1.1.1).admissible p₁),
    fun i => isAdmissible_comp_continuousMulEquiv _ _ ((D₁ i.1.1.1).admissible p₂),
    fun _ => 1, ⟨k₀, hk₀⟩, μ₁, inferInstance, μ'₁, inferInstance, μ₂, inferInstance, μ'₂,
    inferInstance,
    fun j => SummandFactorization.nonempty_unitaryCentralCharacter_local (D₂ j.1.1.1) p₁,
    fun j => SummandFactorization.nonempty_unitaryCentralCharacter_local (D₂ j.1.1.1) p₂,
    fun i => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr ((D₁ i.1.1.1).irreducible p₁),
    fun i => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr ((D₁ i.1.1.1).irreducible p₂),
    fun _ => Nat.one_pos, hb₁, hb₂, ?_⟩
  intro f₁ f₁' f₂ f₂' he₁ hr₁ hm₁ he₂ hr₂ hm₂
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    ((hsum (f₁, f₁', f₂, f₂') ⟨he₁, he₂, hr₁, hr₂, hm₁, hm₂⟩).trans
      (Finset.sum_congr rfl fun i _ => ?_))
  · exact (congrArg₂ (· * ·)
      (distribution_pullback_comp_symm (splitLocalChart E (r + 1) p₁)
        (splitLocalHaar E (r + 1) p₁) μ₁ ⟨(map_continuous _).measurable, hμ₁.symm⟩
        ((D₂ j.1.1.1).ρ p₁) ((D₂ j.1.1.1).admissible p₁) f₁)
      (distribution_pullback_comp_symm (splitLocalChart E (r + 1) p₂)
        (splitLocalHaar E (r + 1) p₂) μ₂ ⟨(map_continuous _).measurable, hμ₂.symm⟩
        ((D₂ j.1.1.1).ρ p₂) ((D₂ j.1.1.1).admissible p₂) f₂)).symm
  · simp only [Nat.cast_one, one_mul]
    exact (congrArg₂ (· * ·)
      (distribution_pullback_comp_symm (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁)
        (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁) μ'₁
        ⟨(map_continuous _).measurable,
          (congrArg (Measure.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
            (divisionLocalHaar_left U' hU' ν₁ ν₂ hp)).trans hμ'₁.symm⟩
        ((D₁ i.1.1.1).ρ p₁) ((D₁ i.1.1.1).admissible p₁) f₁')
      (distribution_pullback_comp_symm (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂)
        (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂) μ'₂
        ⟨(map_continuous _).measurable,
          (congrArg (Measure.map (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂))
            (divisionLocalHaar_right U' hU' ν₁ ν₂)).trans hμ'₂.symm⟩
        ((D₁ i.1.1.1).ρ p₂) ((D₁ i.1.1.1).admissible p₂) f₂'))

end Output

end Langlands.TraceFormula
