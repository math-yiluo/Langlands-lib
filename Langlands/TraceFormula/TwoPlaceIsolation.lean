import Langlands.TraceFormula.TwoPlaceFibreIdentity
import Langlands.TraceFormula.ProductCharacterIsolation
import Langlands.Representation.Character.RangeLinearIndependence
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.CompactCoefficient.GroupTransport

/-!
# Isolation of the two ramified places in the comparison of a division algebra with `GL_n`

The fibre identity of `Langlands.TraceFormula.TwoPlaceFibreIdentity` holds for all test
functions at the places of a finite set `T₀ ∋ p₁, p₂, u`. Letting the tests vary at the places
of `T₀` other than `p₁`, `p₂`, `u`, and letting the test at `u` run over the central translates of
one fixed test, this module separates the summands by their local characters at these places and
by their central characters at `u`. What remains is an identity of finite sums of products of
characters at `p₁` and `p₂`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme
open Langlands.HarmonicAnalysis (SchwartzBruhat)

namespace Langlands.TraceFormula

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace H]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The character of an admissible representation `ρ` of `G` at the pullback of a test function
along a measure-preserving isomorphism `e : G ≃ H` is the character of `ρ ∘ e⁻¹` at the test
function. -/
theorem distribution_pullback_comp_symm (e : G ≃ₜ* H) (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] (he : MeasurePreserving e μG μH)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (f : SchwartzBruhat H) :
    Character.distribution μG ρ hρ (Hecke.TestFunction.pullback e.toHomeomorph f) =
      Character.distribution μH (ρ.comp e.symm.toMonoidHom)
        (isAdmissible_comp_continuousMulEquiv ρ e.symm hρ) f := by
  have hσ := isAdmissible_comp_continuousMulEquiv ρ e.symm hρ
  rw [Character.distribution_eq_of_equivariant μG ρ hρ
    ((ρ.comp e.symm.toMonoidHom).comp e.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv _ e hσ) (LinearEquiv.refl ℂ V)
    (fun g v => by
      change ρ g v = ρ (e.symm (e g)) v
      rw [ContinuousMulEquiv.symm_apply_apply])]
  exact Character.distribution_pullback e μG μH he _ hσ _ f

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- A family of central elements acts on an irreducible admissible representation through a
multiplicative character. -/
theorem exists_scalarCharacter {Z : Type} [Monoid Z] (g : Z →* G)
    (hg : ∀ z h, Commute (g z) h) (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) :
    ∃ ω : Z →* ℂ, ∀ z v, ρ (g z) v = ω z • v := by
  obtain ⟨χ, ⟨-, hχ⟩, -⟩ := admissibleSchur_centralCharacter ρ hρ hirr
  let g' : Z →* Subgroup.center G :=
    g.codRestrict _ fun z => Subgroup.mem_center_iff.mpr fun h => (hg z h).eq.symm
  exact ⟨(Units.coeHom ℂ).comp (χ.comp g'), fun z v => hχ (g' z) v⟩

end General

local instance twoPlaceIsolationIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance twoPlaceIsolationSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false

section Scalars

variable (E : Type) [Field E] [NumberField E] (n : ℕ)

/-- The scalar matrices of `GL_n(E_u)`, as elements of the local points of `GL_n`. -/
abbrev splitLocalScalar (u : Langlands.Global.FinitePlace E) :
    (FiniteCompletion E u)ˣ →* PlaceGroupPoints E GLₙ (.inr u) :=
  (splitLocalChart E n u).symm.toMonoidHom.comp GeneralLinear.scalar

theorem splitLocalScalar_commute (u : Langlands.Global.FinitePlace E)
    (z : (FiniteCompletion E u)ˣ) (h : PlaceGroupPoints E GLₙ (.inr u)) :
    Commute (splitLocalScalar E n u z) h := by
  apply (splitLocalChart E n u).injective
  change splitLocalChart E n u ((splitLocalChart E n u).symm (GeneralLinear.scalar z) * h) =
    splitLocalChart E n u (h * (splitLocalChart E n u).symm (GeneralLinear.scalar z))
  rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
  exact Matrix.GeneralLinearGroup.scalar_commute z _

variable {E n}

/-- The character of `(E_u)ˣ` by which the scalar matrices act on an irreducible admissible
representation of `GL_n(E_u)`. -/
def splitLocalCentral {u : Langlands.Global.FinitePlace E} {V : Type} [AddCommGroup V]
    [Module ℂ V] [TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr u))]
    (ρ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr u)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) : (FiniteCompletion E u)ˣ →* ℂ :=
  Classical.choose (exists_scalarCharacter (splitLocalScalar E n u)
    (splitLocalScalar_commute E n u) ρ hρ hirr)

theorem splitLocalCentral_spec {u : Langlands.Global.FinitePlace E} {V : Type}
    [AddCommGroup V] [Module ℂ V] [TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr u))]
    (ρ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr u)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) (z : (FiniteCompletion E u)ˣ) (v : V) :
    ρ (splitLocalScalar E n u z) v = splitLocalCentral ρ hρ hirr z • v :=
  Classical.choose_spec (exists_scalarCharacter (splitLocalScalar E n u)
    (splitLocalScalar_commute E n u) ρ hρ hirr) z v

end Scalars

section Tests

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}

open Classical in
/-- The finite places of a finite set `T₀` other than `p₁`, `p₂` and `u`. -/
abbrev isolationPlaces (T₀ : Finset (Langlands.Global.FinitePlace E))
    (p₁ p₂ u : Langlands.Global.FinitePlace E) : Finset (Langlands.Global.FinitePlace E) :=
  ((T₀.erase p₁).erase p₂).erase u

omit [NumberField E] in
open Classical in
theorem ne_left_of_mem_isolationPlaces {T₀ : Finset (Langlands.Global.FinitePlace E)}
    {p₁ p₂ u p : Langlands.Global.FinitePlace E} (hp : p ∈ isolationPlaces T₀ p₁ p₂ u) :
    p ≠ p₁ :=
  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))

omit [NumberField E] in
open Classical in
theorem ne_right_of_mem_isolationPlaces {T₀ : Finset (Langlands.Global.FinitePlace E)}
    {p₁ p₂ u p : Langlands.Global.FinitePlace E} (hp : p ∈ isolationPlaces T₀ p₁ p₂ u) :
    p ≠ p₂ :=
  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)

omit [NumberField E] in
open Classical in
theorem ne_aux_of_mem_isolationPlaces {T₀ : Finset (Langlands.Global.FinitePlace E)}
    {p₁ p₂ u p : Langlands.Global.FinitePlace E} (hp : p ∈ isolationPlaces T₀ p₁ p₂ u) :
    p ≠ u :=
  Finset.ne_of_mem_erase hp

variable (n)

open Classical in
/-- The test functions on the local groups `GL_n(E_p)`: `x p` at the places `p` of a finite set
`P`, the left translate of `φu` by the scalar matrix `z` at `u`, and `f₂₁`, `f₂₂` at `p₁`, `p₂`
(and `0` elsewhere). -/
def splitTestFamily (P : Finset (Langlands.Global.FinitePlace E))
    (p₁ p₂ u : Langlands.Global.FinitePlace E)
    (x : ∀ p : P, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1)))
    (φu : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr u))) (z : (FiniteCompletion E u)ˣ)
    (f₂₁ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₁)))
    (f₂₂ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₂))) :
    ∀ p : Langlands.Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p)) :=
  Function.update (Function.update (Function.update
    (fun p => if h : p ∈ P then x ⟨p, h⟩ else 0) u
    (Hecke.TestFunction.leftTranslate (splitLocalScalar E n u z) φu)) p₁ f₂₁) p₂ f₂₂

variable {n}

section SplitTests

variable (P : Finset (Langlands.Global.FinitePlace E)) {p₁ p₂ u : Langlands.Global.FinitePlace E}
  (x : ∀ p : P, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1)))
  (φu : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr u))) (z : (FiniteCompletion E u)ˣ)
  (f₂₁ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₁)))
  (f₂₂ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₂)))

theorem splitTestFamily_left (hp : p₁ ≠ p₂) :
    splitTestFamily n P p₁ p₂ u x φu z f₂₁ f₂₂ p₁ = f₂₁ := by
  classical
  unfold splitTestFamily
  rw [Function.update_of_ne hp, Function.update_self]

theorem splitTestFamily_right : splitTestFamily n P p₁ p₂ u x φu z f₂₁ f₂₂ p₂ = f₂₂ := by
  classical
  unfold splitTestFamily
  rw [Function.update_self]

theorem splitTestFamily_aux (hu₁ : u ≠ p₁) (hu₂ : u ≠ p₂) :
    splitTestFamily n P p₁ p₂ u x φu z f₂₁ f₂₂ u =
      Hecke.TestFunction.leftTranslate (splitLocalScalar E n u z) φu := by
  classical
  unfold splitTestFamily
  rw [Function.update_of_ne hu₂, Function.update_of_ne hu₁, Function.update_self]

theorem splitTestFamily_of_mem {p : Langlands.Global.FinitePlace E} (hp : p ∈ P)
    (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (hu : p ≠ u) :
    splitTestFamily n P p₁ p₂ u x φu z f₂₁ f₂₂ p = x ⟨p, hp⟩ := by
  classical
  unfold splitTestFamily
  rw [Function.update_of_ne h₂, Function.update_of_ne h₁, Function.update_of_ne hu]
  simp only [hp, ↓reduceDIte]

end SplitTests

variable (A n)

open Classical in
/-- The test functions on the local groups `G'(E_p)`: the pullbacks of `fs₂ p` along the charts
`s p` at the places `p ≠ p₁, p₂`, and `f₁₁`, `f₁₂` at `p₁`, `p₂`. -/
def divisionTestFamily {p₁ p₂ : Langlands.Global.FinitePlace E}
    (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
    (fs₂ : ∀ p : Langlands.Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p)))
    (f₁₁ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₁)))
    (f₁₂ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₂))) :
    ∀ p : Langlands.Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p)) :=
  Function.update (Function.update (fun p => if h : p ≠ p₁ ∧ p ≠ p₂ then
      Hecke.TestFunction.pullback (divisionSplitLocalEquiv E A n p (s p h.1 h.2)).toHomeomorph
        (fs₂ p) else 0) p₁ f₁₁) p₂ f₁₂

variable {A n}

section DivisionTests

variable {p₁ p₂ : Langlands.Global.FinitePlace E}
  (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
  (fs₂ : ∀ p : Langlands.Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p)))
  (f₁₁ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₁)))
  (f₁₂ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₂)))

theorem divisionTestFamily_left (hp : p₁ ≠ p₂) :
    divisionTestFamily A n s fs₂ f₁₁ f₁₂ p₁ = f₁₁ := by
  classical
  unfold divisionTestFamily
  rw [Function.update_of_ne hp, Function.update_self]

theorem divisionTestFamily_right : divisionTestFamily A n s fs₂ f₁₁ f₁₂ p₂ = f₁₂ := by
  classical
  unfold divisionTestFamily
  rw [Function.update_self]

theorem divisionTestFamily_of_ne {p : Langlands.Global.FinitePlace E} (h₁ : p ≠ p₁)
    (h₂ : p ≠ p₂) :
    divisionTestFamily A n s fs₂ f₁₁ f₁₂ p =
      Hecke.TestFunction.pullback (divisionSplitLocalEquiv E A n p (s p h₁ h₂)).toHomeomorph
        (fs₂ p) := by
  classical
  unfold divisionTestFamily
  rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
  simp only [ne_eq, h₁, not_false_eq_true, h₂, and_self, ↓reduceDIte]

end DivisionTests

end Tests

section Labels

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The character, on `GL_n(E_p)`, of a representation `ρ` of `G'(E_p)` transported through the
chart `s p`, at a finite place `p ≠ p₁, p₂`. -/
abbrev divisionPlaceLabel (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂)
    (ρ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) V) (hρ : IsAdmissible ρ) :
    Langlands.HarmonicAnalysis.Distribution (PlaceGroupPoints E GLₙ (.inr p)) :=
  Character.distribution (splitLocalHaar E n p)
    (ρ.comp (divisionSplitLocalEquiv E A n p (s p h₁ h₂)).symm.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv ρ _ hρ)

/-- The character of `(E_u)ˣ` by which the scalar matrices act on a representation `ρ` of
`G'(E_u)` transported through the chart `s u`, at a finite place `u ≠ p₁, p₂`. -/
abbrev divisionPlaceCentral (u : Langlands.Global.FinitePlace E) (h₁ : u ≠ p₁) (h₂ : u ≠ p₂)
    (ρ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr u)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) : (FiniteCompletion E u)ˣ →* ℂ :=
  splitLocalCentral (ρ.comp (divisionSplitLocalEquiv E A n u (s u h₁ h₂)).symm.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv ρ _ hρ)
    ((isIrreducible_comp_continuousMulEquiv_iff ρ _).mpr hirr)

end Labels

section Isolation

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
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
  {μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)}
  {μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)}

set_option maxHeartbeats 6400000 in
open Classical in
/-- **Isolation of the two ramified places.** Let `D₁ (ι₁ k)`, `k ∈ K₁`, and `D₂ (ι₂ k)`,
`k ∈ K₂`, be factorization data of finitely many summands of `L²([G'])` and of `L²([GL_n])`.
Suppose that for all tests `x p` at the places `p` of `T₀` other than `p₁`, `p₂`, `u` and all
scalars `z` at `u`, the sums of the products over `T₀` of the local characters at
`divisionTestFamily …` and at `splitTestFamily …` agree, the test at `u` being the left
translate of `φu` by `z`. Then for every `k₀ ∈ K₁` the sums of
`Θ_{p₁}(f₁₁) · Θ_{p₂}(f₁₂) · Θ_u(φu)` over the `k ∈ K₁`, and of
`Θ_{p₁}(f₂₁) · Θ_{p₂}(f₂₂) · Θ_u(φu)` over the `k ∈ K₂`, whose characters at the places of
`T₀ \ {p₁, p₂, u}` and whose central characters at `u` are those of `k₀`, agree. -/
theorem twoPlaceIsolation
    (hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
      U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hp : p₁ ≠ p₂)
    {I J : Type} {P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ))}
    [∀ i, CompleteSpace (P₁ i)]
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    {P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ))}
    [∀ j, CompleteSpace (P₂ j)]
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ (P₂ j))
    {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] (ι₁ : K₁ → I) (ι₂ : K₂ → J)
    (T₀ : Finset (Langlands.Global.FinitePlace E)) (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (u : Langlands.Global.FinitePlace E) (hu : u ∈ T₀) (hu₁ : u ≠ p₁) (hu₂ : u ≠ p₂)
    (f₁₁ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₁)))
    (f₁₂ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₂)))
    (f₂₁ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₁)))
    (f₂₂ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₂)))
    (φu : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr u)))
    (hfib : ∀ (x : ∀ p : isolationPlaces T₀ p₁ p₂ u,
        SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1))) (z : (FiniteCompletion E u)ˣ),
      ∑ k, ∏ p ∈ T₀, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p)
          ((D₁ (ι₁ k)).ρ p) ((D₁ (ι₁ k)).admissible p)
          (divisionTestFamily A n s
            (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z f₂₁ f₂₂) f₁₁ f₁₂ p) =
        ∑ k, ∏ p ∈ T₀, Character.distribution (splitLocalHaar E n p)
          ((D₂ (ι₂ k)).ρ p) ((D₂ (ι₂ k)).admissible p)
          (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z f₂₁ f₂₂ p))
    (k₀ : K₁) :
    ∑ k with (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ u)),
          divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k)).ρ p.1)
              ((D₁ (ι₁ k)).admissible p.1) =
            divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k₀)).ρ p.1)
              ((D₁ (ι₁ k₀)).admissible p.1)) ∧
        divisionPlaceCentral s u hu₁ hu₂ ((D₁ (ι₁ k)).ρ u) ((D₁ (ι₁ k)).admissible u)
            ((D₁ (ι₁ k)).irreducible u) =
          divisionPlaceCentral s u hu₁ hu₂ ((D₁ (ι₁ k₀)).ρ u) ((D₁ (ι₁ k₀)).admissible u)
            ((D₁ (ι₁ k₀)).irreducible u),
      Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁) ((D₁ (ι₁ k)).ρ p₁)
          ((D₁ (ι₁ k)).admissible p₁) f₁₁ *
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂) ((D₁ (ι₁ k)).ρ p₂)
          ((D₁ (ι₁ k)).admissible p₂) f₁₂ *
        Character.distribution (splitLocalHaar E n u)
          (((D₁ (ι₁ k)).ρ u).comp (divisionSplitLocalEquiv E A n u (s u hu₁ hu₂)).symm.toMonoidHom)
          (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ (ι₁ k)).admissible u)) φu =
      ∑ k with (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ u)),
          Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
              ((D₂ (ι₂ k)).admissible p.1) =
            divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k₀)).ρ p.1)
              ((D₁ (ι₁ k₀)).admissible p.1)) ∧
        splitLocalCentral ((D₂ (ι₂ k)).ρ u) ((D₂ (ι₂ k)).admissible u)
            ((D₂ (ι₂ k)).irreducible u) =
          divisionPlaceCentral s u hu₁ hu₂ ((D₁ (ι₁ k₀)).ρ u) ((D₁ (ι₁ k₀)).admissible u)
            ((D₁ (ι₁ k₀)).irreducible u),
      Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
          ((D₂ (ι₂ k)).admissible p₁) f₂₁ *
        Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
          ((D₂ (ι₂ k)).admissible p₂) f₂₂ *
        Character.distribution (splitLocalHaar E n u) ((D₂ (ι₂ k)).ρ u)
          ((D₂ (ι₂ k)).admissible u) φu := by
  have hp₂' : p₂ ∈ T₀.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hp, hp₂⟩
  have hu' : u ∈ (T₀.erase p₁).erase p₂ :=
    Finset.mem_erase.mpr ⟨hu₂, Finset.mem_erase.mpr ⟨hu₁, hu⟩⟩
  have hprod : ∀ g : Langlands.Global.FinitePlace E → ℂ, ∏ p ∈ T₀, g p =
      g p₁ * (g p₂ * (g u * ∏ p : isolationPlaces T₀ p₁ p₂ u, g p.1)) := by
    intro g
    rw [Finset.prod_coe_sort (isolationPlaces T₀ p₁ p₂ u) g,
      Finset.mul_prod_erase ((T₀.erase p₁).erase p₂) g hu',
      Finset.mul_prod_erase (T₀.erase p₁) g hp₂', Finset.mul_prod_erase T₀ g hp₁]
  convert sum_twoFamilyLabelFibre_eq
    (X := fun p : isolationPlaces T₀ p₁ p₂ u => SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1)))
    (fun p k => divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
      (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k)).ρ p.1) ((D₁ (ι₁ k)).admissible p.1))
    (fun p k => Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
      ((D₂ (ι₂ k)).admissible p.1))
    (fun _ d => ⇑d) ?_ Finset.univ
    (fun k => divisionPlaceCentral s u hu₁ hu₂ ((D₁ (ι₁ k)).ρ u) ((D₁ (ι₁ k)).admissible u)
      ((D₁ (ι₁ k)).irreducible u))
    (fun k => splitLocalCentral ((D₂ (ι₂ k)).ρ u) ((D₂ (ι₂ k)).admissible u)
      ((D₂ (ι₂ k)).irreducible u))
    (fun k => Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁)
        ((D₁ (ι₁ k)).ρ p₁) ((D₁ (ι₁ k)).admissible p₁) f₁₁ *
      Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂)
        ((D₁ (ι₁ k)).ρ p₂) ((D₁ (ι₁ k)).admissible p₂) f₁₂)
    (fun k => Character.distribution (splitLocalHaar E n u)
      (((D₁ (ι₁ k)).ρ u).comp (divisionSplitLocalEquiv E A n u (s u hu₁ hu₂)).symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ (ι₁ k)).admissible u)) φu)
    (fun k => Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
        ((D₂ (ι₂ k)).admissible p₁) f₂₁ *
      Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
        ((D₂ (ι₂ k)).admissible p₂) f₂₂)
    (fun k => Character.distribution (splitLocalHaar E n u) ((D₂ (ι₂ k)).ρ u)
      ((D₂ (ι₂ k)).admissible u) φu) ?_ k₀ using 2
  · ext k
    simp only [Finset.mem_filter]
  · ext k
    simp only [Finset.mem_filter]
  · intro p
    exact Character.linearIndependent_range_distribution_sum (splitLocalHaar E n p.1)
      (fun k => (D₁ (ι₁ k)).V p.1)
      (fun k => ((D₁ (ι₁ k)).ρ p.1).comp (divisionSplitLocalEquiv E A n p.1
        (s p.1 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2))).symm.toMonoidHom)
      (fun k => isAdmissible_comp_continuousMulEquiv _ _ ((D₁ (ι₁ k)).admissible p.1))
      (fun k => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr
        ((D₁ (ι₁ k)).irreducible p.1))
      (fun k => (D₂ (ι₂ k)).V p.1) (fun k => (D₂ (ι₂ k)).ρ p.1)
      (fun k => (D₂ (ι₂ k)).admissible p.1) (fun k => (D₂ (ι₂ k)).irreducible p.1)
  · intro z x
    have h := hfib x z
    have hd₁ : ∀ k, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁)
        ((D₁ (ι₁ k)).ρ p₁) ((D₁ (ι₁ k)).admissible p₁)
        (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z
          f₂₁ f₂₂) f₁₁ f₁₂ p₁) =
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁)
          ((D₁ (ι₁ k)).ρ p₁) ((D₁ (ι₁ k)).admissible p₁) f₁₁ := fun k => by
      rw [divisionTestFamily_left s _ f₁₁ f₁₂ hp]
    have hd₂ : ∀ k, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂)
        ((D₁ (ι₁ k)).ρ p₂) ((D₁ (ι₁ k)).admissible p₂)
        (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z
          f₂₁ f₂₂) f₁₁ f₁₂ p₂) =
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂)
          ((D₁ (ι₁ k)).ρ p₂) ((D₁ (ι₁ k)).admissible p₂) f₁₂ := fun k => by
      rw [divisionTestFamily_right s _ f₁₁ f₁₂]
    have hdu : ∀ k, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ u)
        ((D₁ (ι₁ k)).ρ u) ((D₁ (ι₁ k)).admissible u)
        (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z
          f₂₁ f₂₂) f₁₁ f₁₂ u) =
        divisionPlaceCentral s u hu₁ hu₂ ((D₁ (ι₁ k)).ρ u) ((D₁ (ι₁ k)).admissible u)
            ((D₁ (ι₁ k)).irreducible u) z *
          Character.distribution (splitLocalHaar E n u)
            (((D₁ (ι₁ k)).ρ u).comp
              (divisionSplitLocalEquiv E A n u (s u hu₁ hu₂)).symm.toMonoidHom)
            (isAdmissible_comp_continuousMulEquiv _ _ ((D₁ (ι₁ k)).admissible u)) φu := fun k => by
      rw [divisionTestFamily_of_ne s _ f₁₁ f₁₂ hu₁ hu₂,
        distribution_pullback_comp_symm _ _ _
          (measurePreserving_divisionSplitLocalEquiv n U' hU' ν₁ ν₂ s hU's u hu₁ hu₂),
        splitTestFamily_aux _ _ _ _ _ _ hu₁ hu₂]
      exact Langlands.BaseChange.distribution_leftTranslate_of_scalar (splitLocalHaar E n u) _ _
        _ _ (splitLocalCentral_spec _ _ _ z) φu
    have hdP : ∀ k (p : isolationPlaces T₀ p₁ p₂ u),
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p.1)
          ((D₁ (ι₁ k)).ρ p.1) ((D₁ (ι₁ k)).admissible p.1)
          (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu
            z f₂₁ f₂₂) f₁₁ f₁₂ p.1) =
        divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k)).ρ p.1)
          ((D₁ (ι₁ k)).admissible p.1) (x p) := fun k p => by
      rw [divisionTestFamily_of_ne s _ f₁₁ f₁₂ (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2),
        distribution_pullback_comp_symm _ _ _
          (measurePreserving_divisionSplitLocalEquiv n U' hU' ν₁ ν₂ s hU's p.1 _ _),
        splitTestFamily_of_mem _ _ _ _ _ _ p.2 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2) (ne_aux_of_mem_isolationPlaces p.2)]
    have hs₁ : ∀ k, Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
        ((D₂ (ι₂ k)).admissible p₁)
        (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z f₂₁ f₂₂ p₁) =
        Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
          ((D₂ (ι₂ k)).admissible p₁) f₂₁ := fun k => by
      rw [splitTestFamily_left _ _ _ _ _ _ hp]
    have hs₂ : ∀ k, Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
        ((D₂ (ι₂ k)).admissible p₂)
        (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z f₂₁ f₂₂ p₂) =
        Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
          ((D₂ (ι₂ k)).admissible p₂) f₂₂ := fun k => by
      rw [splitTestFamily_right]
    have hsu : ∀ k, Character.distribution (splitLocalHaar E n u) ((D₂ (ι₂ k)).ρ u)
        ((D₂ (ι₂ k)).admissible u)
        (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z f₂₁ f₂₂ u) =
        splitLocalCentral ((D₂ (ι₂ k)).ρ u) ((D₂ (ι₂ k)).admissible u)
            ((D₂ (ι₂ k)).irreducible u) z *
          Character.distribution (splitLocalHaar E n u) ((D₂ (ι₂ k)).ρ u)
            ((D₂ (ι₂ k)).admissible u) φu := fun k => by
      rw [splitTestFamily_aux _ _ _ _ _ _ hu₁ hu₂]
      exact Langlands.BaseChange.distribution_leftTranslate_of_scalar (splitLocalHaar E n u) _ _
        _ _ (splitLocalCentral_spec _ _ _ z) φu
    have hsP : ∀ k (p : isolationPlaces T₀ p₁ p₂ u),
        Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
          ((D₂ (ι₂ k)).admissible p.1)
          (splitTestFamily n (isolationPlaces T₀ p₁ p₂ u) p₁ p₂ u x φu z f₂₁ f₂₂ p.1) =
        Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
          ((D₂ (ι₂ k)).admissible p.1) (x p) := fun k p => by
      rw [splitTestFamily_of_mem _ _ _ _ _ _ p.2 (ne_left_of_mem_isolationPlaces p.2)
        (ne_right_of_mem_isolationPlaces p.2) (ne_aux_of_mem_isolationPlaces p.2)]
    rw [Finset.sum_congr rfl fun k _ => hprod _, Finset.sum_congr rfl fun k _ => hprod _] at h
    simp only [hd₁, hd₂, hdu, hdP, hs₁, hs₂, hsu, hsP] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun k _ => by ring

end Isolation

end Langlands.TraceFormula
