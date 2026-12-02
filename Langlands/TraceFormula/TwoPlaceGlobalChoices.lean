import Langlands.TraceFormula.ComparisonConstant
import Langlands.TraceFormula.CuspidalHeckeTestTraces
import Langlands.TraceFormula.DivisionComparisonFibre
import Langlands.TraceFormula.SplitFibreSubsingleton
import Langlands.TraceFormula.CyclicFiniteSpectralData
import Langlands.Representation.RankinSelberg.FieldTransport.Padic
import Langlands.JacquetLanglands.DivisionUnits
import Langlands.Global.FiniteCompletionLocalField

/-!
# Choices of subgroups and Haar measures for the comparison of a division algebra with `GL_n`

Let `E` be a number field and `A` a central simple algebra of dimension `n²` over `E` which is a
division algebra at two finite places `p₁`, `p₂` and split at all other places. This module
fixes the local data at which the cuspidal trace comparison and the trace factorizations of the
summands of `L²([Aˣ])` and of `L²([GL_n])` are compared: the topology of the local groups, the
compact open subgroups, the Haar measures and the identifications of the local groups away from
`p₁` and `p₂`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

local instance twoPlaceChoicesIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance twoPlaceChoicesSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance twoPlaceChoicesMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance twoPlaceChoicesBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false

section Topology

variable (E : Type) [Field E] [NumberField E] (n : ℕ)

/-- The local points `GL_n(E_v)` of the group scheme `GL_n` at a finite place are Hausdorff,
locally compact and totally disconnected. -/
theorem splitPlace_topology (v : Langlands.Global.FinitePlace E) :
    T2Space (PlaceGroupPoints E GLₙ (.inr v)) ∧
      LocallyCompactSpace (PlaceGroupPoints E GLₙ (.inr v)) ∧
      TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints E GLₙ (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion E) :=
    localGLHomeomorph E n (.inr v)
  let : T2Space (GeneralLinear n (v.adicCompletion E)) :=
    LocalFieldTopology.generalLinear_t2Space (v.adicCompletion E) n
  let : LocallyCompactSpace (GeneralLinear n (v.adicCompletion E)) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion E) n
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion E)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion E) n
  exact ⟨c.toHomeomorph.isEmbedding.t2Space,
    c.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance,
    c.toHomeomorph.symm.totallyDisconnectedSpace⟩

variable (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A]

/-- At a finite place where `A` is split, the local points of the unit group scheme of `A` are
Hausdorff, locally compact and totally disconnected. -/
theorem divisionPlace_topology_of_matrix (v : Langlands.Global.FinitePlace E)
    (s : FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
      Matrix (Fin n) (Fin n) (FiniteCompletion E v)) :
    T2Space (PlaceGroupPoints E Gₐ (.inr v)) ∧
      LocallyCompactSpace (PlaceGroupPoints E Gₐ (.inr v)) ∧
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v)) := by
  obtain ⟨h1, h2, h3⟩ := splitPlace_topology E n v
  let c := divisionSplitLocalEquiv E A n v s
  exact ⟨c.toHomeomorph.isEmbedding.t2Space, c.toHomeomorph.locallyCompactSpace_iff.mpr h2,
    c.toHomeomorph.symm.totallyDisconnectedSpace⟩

/-- At a finite place where `A` is a division algebra `Δ`, the local points of the unit group
scheme of `A` are Hausdorff, locally compact and totally disconnected. -/
theorem divisionPlace_topology_of_division (v : Langlands.Global.FinitePlace E)
    (Δ : Type) [DivisionRing Δ] [Algebra (FiniteCompletion E v) Δ]
    [FiniteDimensional (FiniteCompletion E v) Δ] [TopologicalSpace Δ]
    [IsModuleTopology (FiniteCompletion E v) Δ]
    (t : FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v] Δ) :
    T2Space (PlaceGroupPoints E Gₐ (.inr v)) ∧
      LocallyCompactSpace (PlaceGroupPoints E Gₐ (.inr v)) ∧
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  have := FiniteCompletion.isNonarchimedeanLocalField v
  have := JacquetLanglands.isTopologicalRing (FiniteCompletion E v) Δ
  have h1 := JacquetLanglands.units_t2Space (FiniteCompletion E v) Δ
  have h2 := JacquetLanglands.units_locallyCompactSpace (FiniteCompletion E v) Δ
  have h3 := JacquetLanglands.units_totallyDisconnectedSpace (FiniteCompletion E v) Δ
  let c := finiteAlgebraLocalChartContinuousEquiv E A v t
  exact ⟨c.toHomeomorph.isEmbedding.t2Space, c.toHomeomorph.locallyCompactSpace_iff.mpr h2,
    c.toHomeomorph.symm.totallyDisconnectedSpace⟩

end Topology

section SplitSide

variable (E : Type) [Field E] [NumberField E] (n : ℕ)

/-- The compact open subgroup `GL_n(O_v)` of `GL_n(E_v)`. -/
abbrev splitIntegralSubgroup (v : Langlands.Global.FinitePlace E) :
    OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)) :=
  ⟨glIntegralSubgroup E n v, isOpen_glIntegralSubgroup E n v⟩

theorem isCompact_splitIntegralSubgroup (v : Langlands.Global.FinitePlace E) :
    IsCompact (splitIntegralSubgroup E n v : Set (PlaceGroupPoints E GLₙ (.inr v))) :=
  isCompact_glIntegralSubgroup E n v

/-- The identification of the local points of the group scheme `GL_n` with the matrix group
`GL_n(E_v)`. -/
abbrev splitLocalChart (v : Langlands.Global.FinitePlace E) :
    PlaceGroupPoints E GLₙ (.inr v) ≃ₜ* GeneralLinear n (FiniteCompletion E v) :=
  localGLHomeomorph E n (.inr v)

/-- The Haar measure on `GL_n(E_v)` giving `GL_n(O_v)` volume one. -/
abbrev splitLocalHaar (v : Langlands.Global.FinitePlace E) :
    Measure (PlaceGroupPoints E GLₙ (.inr v)) :=
  RankinSelberg.normalizedCompactOpenHaar (splitIntegralSubgroup E n v)
    (isCompact_splitIntegralSubgroup E n v)

theorem splitLocalHaar_integral (v : Langlands.Global.FinitePlace E) :
    splitLocalHaar E n v (splitIntegralSubgroup E n v : Set (PlaceGroupPoints E GLₙ (.inr v))) =
      1 :=
  RankinSelberg.normalizedCompactOpenHaar_self _ _

/-- Every finite-place component of an adelic point of `GL_n` lies in `GL_n(O_v)` at almost all
places. -/
theorem eventually_mem_splitIntegralSubgroup (g : AdelicGroupPoints E GLₙ) :
    ∀ᶠ v : Langlands.Global.FinitePlace E in Filter.cofinite,
      atPlace E GLₙ (.inr v) g ∈ splitIntegralSubgroup E n v :=
  eventually_baseSpectralIntegral E n g

theorem isUniformlyIntegral_splitIntegralSubgroup :
    IsUniformlyIntegral E GLₙ
      (extendFinite E GLₙ fun v => (splitIntegralSubgroup E n v).toSubgroup) :=
  isUniformlyIntegral_glIntegralFamily E n

end SplitSide

section DivisionSide

variable (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A]

/-- The compact open subgroups `U' v` of the cuspidal trace comparison as open subgroups. -/
abbrev divisionCompSubgroup (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i))
    (hU' : ∀ p : Langlands.Global.FinitePlace E,
      IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
        IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))))
    (v : Langlands.Global.FinitePlace E) : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v)) :=
  ⟨U' (.inr v), (hU' v).1⟩

open Classical in
/-- The Haar measures on the local groups `G'(E_v)`: the given measures `ν₁`, `ν₂` at `p₁`,
`p₂`, and the measure giving `U' v` volume one at every other finite place. -/
def divisionLocalHaar (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i))
    (hU' : ∀ p : Langlands.Global.FinitePlace E,
      IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
        IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))))
    (p₁ p₂ : Langlands.Global.FinitePlace E)
    (ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁)))
    (ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂))) :
    ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v)) :=
  Function.update (Function.update (fun v => RankinSelberg.normalizedCompactOpenHaar
    (divisionCompSubgroup E A U' hU' v) (hU' v).2) p₁ ν₁) p₂ ν₂

variable {E A}
variable (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i))
    (hU' : ∀ p : Langlands.Global.FinitePlace E,
      IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
        IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))))
    {p₁ p₂ : Langlands.Global.FinitePlace E}
    (ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁)))
    (ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂)))

theorem divisionLocalHaar_left (hp : p₁ ≠ p₂) :
    divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁ = ν₁ := by
  classical
  unfold divisionLocalHaar
  rw [Function.update_of_ne hp, Function.update_self]

theorem divisionLocalHaar_right :
    divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂ = ν₂ := by
  classical
  unfold divisionLocalHaar
  rw [Function.update_self]

theorem divisionLocalHaar_of_ne {v : Langlands.Global.FinitePlace E} (h₁ : v ≠ p₁)
    (h₂ : v ≠ p₂) :
    divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v =
      RankinSelberg.normalizedCompactOpenHaar (divisionCompSubgroup E A U' hU' v) (hU' v).2 := by
  classical
  unfold divisionLocalHaar
  rw [Function.update_of_ne h₂, Function.update_of_ne h₁]

theorem isHaarMeasure_divisionLocalHaar (hp : p₁ ≠ p₂) [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]
    (v : Langlands.Global.FinitePlace E) :
    (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure := by
  by_cases h₁ : v = p₁
  · subst h₁
    rw [divisionLocalHaar_left U' hU' ν₁ ν₂ hp]
    infer_instance
  by_cases h₂ : v = p₂
  · subst h₂
    rw [divisionLocalHaar_right U' hU' ν₁ ν₂]
    infer_instance
  rw [divisionLocalHaar_of_ne U' hU' ν₁ ν₂ h₁ h₂]
  infer_instance

theorem regular_divisionLocalHaar_of_ne {v : Langlands.Global.FinitePlace E} (h₁ : v ≠ p₁)
    (h₂ : v ≠ p₂) : (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).Regular := by
  rw [divisionLocalHaar_of_ne U' hU' ν₁ ν₂ h₁ h₂]
  infer_instance

theorem divisionLocalHaar_comp_of_ne {v : Langlands.Global.FinitePlace E} (h₁ : v ≠ p₁)
    (h₂ : v ≠ p₂) :
    divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v
        (divisionCompSubgroup E A U' hU' v : Set (PlaceGroupPoints E Gₐ (.inr v))) = 1 := by
  rw [divisionLocalHaar_of_ne U' hU' ν₁ ν₂ h₁ h₂]
  exact RankinSelberg.normalizedCompactOpenHaar_self _ _

end DivisionSide

section Comparison

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] (n : ℕ)
  (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i))
  (hU' : ∀ p : Langlands.Global.FinitePlace E,
    IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
      IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))))
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  (ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁)))
  (ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂)))
  (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
  (hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
    U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (p.adicCompletionIntegers E).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv E A p).trans
        (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom)

include hU's in
/-- Off `p₁` and `p₂`, the identification of the local groups through the chart `s p` carries
`U' p` onto `GL_n(O_p)`. -/
theorem mem_divisionCompSubgroup_iff (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁)
    (h₂ : p ≠ p₂) (y : PlaceGroupPoints E Gₐ (.inr p)) :
    y ∈ divisionCompSubgroup E A U' hU' p ↔
      divisionSplitLocalEquiv E A n p (s p h₁ h₂) y ∈ splitIntegralSubgroup E n p := by
  change y ∈ U' (.inr p) ↔ divisionSplitLocalEquiv E A n p (s p h₁ h₂) y ∈
    glIntegralSubgroup E n p
  rw [divisionSplitLocalEquiv_mem_glIntegralSubgroup_iff, ← hU's p h₁ h₂]

include hU's in
/-- Off `p₁` and `p₂`, the identification of the local groups through the chart `s p` carries
the chosen Haar measure of `G'(E_p)` to that of `GL_n(E_p)`. -/
theorem measurePreserving_divisionSplitLocalEquiv (p : Langlands.Global.FinitePlace E)
    (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    MeasurePreserving (divisionSplitLocalEquiv E A n p (s p h₁ h₂))
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p) (splitLocalHaar E n p) := by
  rw [divisionLocalHaar_of_ne U' hU' ν₁ ν₂ h₁ h₂]
  exact ⟨(map_continuous _).measurable,
    RankinSelberg.FieldTransport.normalizedCompactOpenHaar_map _ _ _ _ _ fun g =>
      (mem_divisionCompSubgroup_iff n U' hU' s hU's p h₁ h₂ g).symm⟩

include hU's in
/-- Off `p₁` and `p₂`, the space of `U' p`-fixed vectors of an irreducible admissible
representation of `G'(E_p)` has dimension `0` or `1`. -/
theorem finrank_fixedVectors_divisionCompSubgroup (p : Langlands.Global.FinitePlace E)
    (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) [(divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p).IsHaarMeasure]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors ρ (divisionCompSubgroup E A U' hU' p).toSubgroup) = 0 ∨
      Module.finrank ℂ (fixedVectors ρ (divisionCompSubgroup E A U' hU' p).toSubgroup) = 1 :=
  finrank_fixedVectors_split_integral E A n p (s p h₁ h₂)
    (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p)
    (regular_divisionLocalHaar_of_ne U' hU' ν₁ ν₂ h₁ h₂) (divisionCompSubgroup E A U' hU' p)
    (hU' p).2 (hU's p h₁ h₂) ρ hρ hirr

/-- The space of `GL_n(O_p)`-fixed vectors of an irreducible admissible representation of
`GL_n(E_p)` has dimension `0` or `1`. -/
theorem finrank_fixedVectors_splitIntegralSubgroup (E : Type) [Field E] [NumberField E]
    (p : Langlands.Global.FinitePlace E)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E GLₙ (.inr p)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors ρ (splitIntegralSubgroup E n p).toSubgroup) = 0 ∨
      Module.finrank ℂ (fixedVectors ρ (splitIntegralSubgroup E n p).toSubgroup) = 1 :=
  finrank_fixedVectors_glIntegralSubgroup E n p (splitLocalHaar E n p) inferInstance
    (splitIntegralSubgroup E n p) (isCompact_splitIntegralSubgroup E n p) rfl ρ hρ hirr

/-- The places off a finite set `T₀ ∋ p₁, p₂` differ from `p₁`. -/
theorem ne_left_of_notMem {E : Type} [Field E] [NumberField E]
    {p₁ : Langlands.Global.FinitePlace E} {T₀ : Finset (Langlands.Global.FinitePlace E)}
    (hp₁ : p₁ ∈ T₀) (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀}) : x.1 ≠ p₁ :=
  fun h => x.2 (h ▸ hp₁)

/-- The identification `G'(E_x) ≃ GL_n(E_x)` through the chart `s x`, at the places `x` off a
finite set `T₀ ∋ p₁, p₂`. -/
abbrev twoPlaceLocalEquiv {T₀ : Finset (Langlands.Global.FinitePlace E)} (hp₁ : p₁ ∈ T₀)
    (hp₂ : p₂ ∈ T₀) (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀}) :
    PlaceGroupPoints E Gₐ (.inr x.1) ≃ₜ* PlaceGroupPoints E GLₙ (.inr x.1) :=
  divisionSplitLocalEquiv E A n x.1 (s x.1 (ne_left_of_notMem hp₁ x) (ne_left_of_notMem hp₂ x))

include hU's in
theorem measurePreserving_twoPlaceLocalEquiv {T₀ : Finset (Langlands.Global.FinitePlace E)}
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀) (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀}) :
    MeasurePreserving (twoPlaceLocalEquiv n s hp₁ hp₂ x)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ x.1) (splitLocalHaar E n x.1) :=
  measurePreserving_divisionSplitLocalEquiv n U' hU' ν₁ ν₂ s hU's x.1 _ _

include hU's in
theorem mem_iff_twoPlaceLocalEquiv {T₀ : Finset (Langlands.Global.FinitePlace E)}
    (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀) (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀})
    (y : PlaceGroupPoints E Gₐ (.inr x.1)) :
    y ∈ divisionCompSubgroup E A U' hU' x.1 ↔
      twoPlaceLocalEquiv n s hp₁ hp₂ x y ∈ splitIntegralSubgroup E n x.1 :=
  mem_divisionCompSubgroup_iff n U' hU' s hU's x.1 _ _ y

end Comparison

section Constant

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]

set_option maxHeartbeats 3200000 in
/-- **The constant of the cuspidal trace comparison for the chosen measures.** For the
subgroups and Haar measures of this module, the constant `c` of the cuspidal trace comparison
times the constant of the factorization of a summand of `L²([GL_n])` is the constant of the
factorization of a summand of `L²([G'])`. Here the comparison is taken with the measures
`μ_j = (splitLocalHaar p_j).map (localGLHomeomorph …)` on `GL_n(E_{p_j})` and
`μ'_j = ν_j.map (chart_j)` on `Δ_jˣ`, and the archimedean measure of `G'` is the image of that
of `GL_n` under the charts. -/
theorem constant_mul_eq_of_twoPlaceChoices
    (p₁ p₂ : Langlands.Global.FinitePlace E) (hp : p₁ ≠ p₂)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsTopologicalRing Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsTopologicalRing Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    [MeasurableSpace Δ₁ˣ] [BorelSpace Δ₁ˣ] [MeasurableSpace Δ₂ˣ] [BorelSpace Δ₂ˣ]
    (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁)))
    (hμ₁ : μ₁ = (splitLocalHaar E n p₁).map (splitLocalChart E n p₁))
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂)))
    (hμ₂ : μ₂ = (splitLocalHaar E n p₂).map (splitLocalChart E n p₂))
    (ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁)))
    (ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂)))
    (μ'₁ : Measure Δ₁ˣ) (hμ'₁ : μ'₁ = ν₁.map (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁))
    (μ'₂ : Measure Δ₂ˣ) (hμ'₂ : μ'₂ = ν₂.map (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i))
    (hU' : ∀ p : Langlands.Global.FinitePlace E,
      IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
        IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))))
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
    [∀ v, (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure]
    (μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf₂.IsHaarMeasure]
    (μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ))
    (hμinf : μinf₁ = μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph E n).trans
      (divisionInfiniteChart E A n sInf).symm))
    {P₁ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ))}
    [CompleteSpace P₁]
    (D₁ : SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ P₁)
    {P₂ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ))}
    [CompleteSpace P₂]
    (D₂ : SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ P₂) :
    c * D₂.c = D₁.c := by
  classical
  obtain ⟨W⟩ := (inferInstance :
    Nonempty (TopologicalSpace.PositiveCompacts (InfiniteAdelicGroupPoints E GLₙ)))
  have hWm : MeasurableSet (W : Set (InfiniteAdelicGroupPoints E GLₙ)) :=
    W.isCompact.isClosed.measurableSet
  have hW0 : μinf₂ (W : Set (InfiniteAdelicGroupPoints E GLₙ)) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior μinf₂ W.interior_nonempty).ne'
  have hWt : μinf₂ (W : Set (InfiniteAdelicGroupPoints E GLₙ)) ≠ ⊤ :=
    W.isCompact.measure_lt_top.ne
  have hV₁m : MeasurableSet ((splitLocalChart E n p₁).symm ⁻¹'
      (splitIntegralSubgroup E n p₁ : Set (PlaceGroupPoints E GLₙ (.inr p₁)))) :=
    ((splitIntegralSubgroup E n p₁).isOpen.preimage (map_continuous _)).measurableSet
  have hV₂m : MeasurableSet ((splitLocalChart E n p₂).symm ⁻¹'
      (splitIntegralSubgroup E n p₂ : Set (PlaceGroupPoints E GLₙ (.inr p₂)))) :=
    ((splitIntegralSubgroup E n p₂).isOpen.preimage (map_continuous _)).measurableSet
  have hV'₁m : MeasurableSet ((finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm ⁻¹'
      (divisionCompSubgroup E A U' hU' p₁ : Set (PlaceGroupPoints E Gₐ (.inr p₁)))) :=
    ((divisionCompSubgroup E A U' hU' p₁).isOpen.preimage (map_continuous _)).measurableSet
  have hV'₂m : MeasurableSet ((finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm ⁻¹'
      (divisionCompSubgroup E A U' hU' p₂ : Set (PlaceGroupPoints E Gₐ (.inr p₂)))) :=
    ((divisionCompSubgroup E A U' hU' p₂).isOpen.preimage (map_continuous _)).measurableSet
  have hW₁m : MeasurableSet (((divisionInfiniteChart E A n sInf).trans
      (GeneralLinearGroupPoints.infiniteHomeomorph E n).symm) ⁻¹'
        (W : Set (InfiniteAdelicGroupPoints E GLₙ))) :=
    hWm.preimage (map_continuous _).measurable
  refine constant_mul_eq_of_cuspidalComparison p₁ p₂ hp Δ₁ t₁ Δ₂ t₂ μ₁ μ'₁ μ₂ μ'₂ sInf U' c hc
    hbox (fun _ _ _ => rfl) (fun _ => rfl) D₁ D₂ _ hV₁m
    (fun y => by
      show (splitLocalChart E n p₁).symm (splitLocalChart E n p₁ y) ∈
        (splitIntegralSubgroup E n p₁ : Set (PlaceGroupPoints E GLₙ (.inr p₁))) ↔
          y ∈ splitIntegralSubgroup E n p₁
      rw [ContinuousMulEquiv.symm_apply_apply]
      rfl) ?_ _ hV₂m
    (fun y => by
      show (splitLocalChart E n p₂).symm (splitLocalChart E n p₂ y) ∈
        (splitIntegralSubgroup E n p₂ : Set (PlaceGroupPoints E GLₙ (.inr p₂))) ↔
          y ∈ splitIntegralSubgroup E n p₂
      rw [ContinuousMulEquiv.symm_apply_apply]
      rfl) ?_ _ hV'₁m
    (fun y => by
      show (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm
          (finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁ y) ∈
        (divisionCompSubgroup E A U' hU' p₁ : Set (PlaceGroupPoints E Gₐ (.inr p₁))) ↔
          y ∈ divisionCompSubgroup E A U' hU' p₁
      rw [ContinuousMulEquiv.symm_apply_apply]
      rfl) ?_ _ hV'₂m
    (fun y => by
      show (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm
          (finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂ y) ∈
        (divisionCompSubgroup E A U' hU' p₂ : Set (PlaceGroupPoints E Gₐ (.inr p₂))) ↔
          y ∈ divisionCompSubgroup E A U' hU' p₂
      rw [ContinuousMulEquiv.symm_apply_apply]
      rfl) ?_
    (W : Set (InfiniteAdelicGroupPoints E GLₙ)) hWm hW0 hWt _ hW₁m (fun x => Iff.rfl) ?_ ?_
  · rw [hμ₁, Measure.map_apply (map_continuous _).measurable hV₁m]
    congr 1
    ext y
    simp
  · rw [hμ₂, Measure.map_apply (map_continuous _).measurable hV₂m]
    congr 1
    ext y
    simp
  · rw [hμ'₁, Measure.map_apply (map_continuous _).measurable hV'₁m,
      divisionLocalHaar_left U' hU' ν₁ ν₂ hp]
    congr 1
    ext y
    simp
  · rw [hμ'₂, Measure.map_apply (map_continuous _).measurable hV'₂m,
      divisionLocalHaar_right U' hU' ν₁ ν₂]
    congr 1
    ext y
    simp
  · rw [hμinf, Measure.map_apply (map_continuous _).measurable hW₁m]
    congr 1
    ext y
    simp
  · intro p h₁ h₂
    rw [divisionLocalHaar_comp_of_ne U' hU' ν₁ ν₂ h₁ h₂, splitLocalHaar_integral]

end Constant

/-- At every finite place, the local points of the unit group scheme of `A` are Hausdorff,
locally compact and totally disconnected, when `A` is a division algebra `Δ_j` at `p₁`, `p₂`
and split at the other finite places. -/
theorem divisionPlace_topology (E : Type) [Field E] [NumberField E] (A : Type) [Ring A]
    [Algebra E A] [FiniteDimensional E A] (n : ℕ) {p₁ p₂ : Langlands.Global.FinitePlace E}
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [TopologicalSpace Δ₁]
    [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂] [TopologicalSpace Δ₂]
    [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin n) (Fin n) (FiniteCompletion E p)))
    (v : Langlands.Global.FinitePlace E) :
    T2Space (PlaceGroupPoints E Gₐ (.inr v)) ∧
      LocallyCompactSpace (PlaceGroupPoints E Gₐ (.inr v)) ∧
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v)) := by
  by_cases h₁ : v = p₁
  · subst h₁
    exact divisionPlace_topology_of_division E A v Δ₁ t₁
  by_cases h₂ : v = p₂
  · subst h₂
    exact divisionPlace_topology_of_division E A v Δ₂ t₂
  exact divisionPlace_topology_of_matrix E n A v (s v h₁ h₂)

end Langlands.TraceFormula
