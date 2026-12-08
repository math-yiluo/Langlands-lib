import Langlands.TraceFormula.GeneralLinearInductionTraceComparisonStatement
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaProof
import Langlands.TraceFormula.SingleOrbitSimpleTrace
import Langlands.TraceFormula.GeneralLinearBaseChangeCentralizerEquiv
import Langlands.TraceFormula.AdelicRegularCentralizer
import Langlands.BaseChange.CyclicInductionClassCount

/-!
# Proof of the comparison of the weighted simple trace formula for `GL_{ml}` with the simple
trace formula for `GL_m` over a cyclic extension

The simple trace formula for `H = GL_m` over `L` and the simple trace formula for
`G = GL_{ml}` over `K` weighted by `ω` express `tr R_H(f)` and `tr (R_G(φ) ∘ M)` as finite
sums over rational classes. The terms are paired through the relation
`ι_b(r') y = y q'` between matrix coordinates, with `ι_b = restrictionEmbedding b m`. Every
regular elliptic class of `GL_{ml}(K)` that meets `ι_b(GL_m(L))` contains exactly `l` classes
of `GL_m(L)` (`card_filter_restrictionEmbedding_conj`), which gives
`tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`. This is the comparison of the geometric sides in
Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)*,
Duke Math. J. 78 (1995), 7.7 (printed pp. 167–168).

The module also proves generic results used in the comparison: the `l`-to-one pairing of finite
sums `sum_eq_mul_sum_of_pairing`, the weighted terms `TwistedGeometricMeasures.weightedTerm`
for bundled measures with `bundledWeightedTraceSum`, and the passage between conjugacy of
rational norm-one points of `GL_n` and conjugacy of their matrix coordinates. See the paired
Markdown.
-/

noncomputable section

universe u uK uL

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange

namespace Langlands.TraceFormula

section Pairing

open Classical in
/-- An `l`-to-one pairing of two finite sums. Every nonzero term `TH j` is related to exactly
one index `k`, related terms satisfy `TH j = c * TG k`, and every index `k` with
`c * TG k ≠ 0` is related to exactly `l` indices `j`. Then `∑ TH = l * c * ∑ TG`. -/
theorem sum_eq_mul_sum_of_pairing {mH mG : ℕ} (TH : Fin mH → ℂ) (TG : Fin mG → ℂ) (c : ℂ)
    (l : ℕ) (P : Fin mH → Fin mG → Prop)
    (hRow : ∀ j, TH j ≠ 0 → ∃ k, P j k)
    (hUniq : ∀ j k k', P j k → P j k' → k = k')
    (hMatch : ∀ j k, P j k → TH j = c * TG k)
    (hCount : ∀ k, c * TG k ≠ 0 → (Finset.univ.filter fun j => P j k).card = l) :
    ∑ j, TH j = (l : ℂ) * c * ∑ k, TG k := by
  have hRow' (j : Fin mH) : TH j = ∑ k, if P j k then TH j else 0 := by
    by_cases h0 : TH j = 0
    · simp [h0]
    · obtain ⟨k, hk⟩ := hRow j h0
      rw [Finset.sum_eq_single k (fun k' _ hk' => ite_eq_right fun h => hk' (hUniq j k' k h hk))
        (fun h => absurd (Finset.mem_univ k) h), ite_eq_left hk]
  have hCol (k : Fin mG) : (∑ j, if P j k then TH j else 0) = (l : ℂ) * (c * TG k) := by
    have h1 : (∑ j, if P j k then TH j else 0) = ∑ j, if P j k then c * TG k else 0 :=
      Finset.sum_congr rfl fun j _ => by
        split_ifs with h
        · exact hMatch j k h
        · rfl
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases h0 : c * TG k = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hCount k h0]
  calc ∑ j, TH j = ∑ j, ∑ k, if P j k then TH j else 0 :=
        Finset.sum_congr rfl fun j _ => hRow' j
    _ = ∑ k, ∑ j, if P j k then TH j else 0 := Finset.sum_comm
    _ = ∑ k, (l : ℂ) * (c * TG k) := Finset.sum_congr rfl fun k _ => hCol k
    _ = (l : ℂ) * c * ∑ k, TG k := by
        rw [Finset.mul_sum]
        simp only [mul_assoc]

end Pairing

section Weighted

variable {G : Type*} [Group G]

/-- A weighted orbital integral is zero unless the function is nonzero somewhere on the
conjugacy class. -/
theorem exists_ne_zero_of_weightedOrbitalIntegral_ne_zero (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ)
    (hn : weightedOrbitalIntegral ω δ hω ν f ≠ 0) : ∃ x : G, f (x⁻¹ * δ * x) ≠ 0 := by
  by_contra! h
  apply hn
  have h0 : weightedOrbitFunction ω δ hω f = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [weightedOrbitFunction_mk, h x, mul_zero]
  rw [weightedOrbitalIntegral, h0, integral_zero]

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open Classical in
/-- The term of the weighted simple trace formula for a choice of bundled measures: the
rational covolume times the orbital integral weighted by `ω` when `ω` is trivial on the
centralizer, and zero otherwise. -/
def TwistedGeometricMeasures.weightedTerm {R : Subgroup G} {δ : G} {μG : Measure G}
    (d : TwistedGeometricMeasures R (MonoidHom.id G) δ μG) (ω : G →* Circle) (f : G → ℂ) : ℂ :=
  if hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1 then
    ((d.rational Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω δ hω d.orbital f
  else 0

/-- A nonzero weighted term has a conjugate of `δ` at which `f` does not vanish. -/
theorem TwistedGeometricMeasures.exists_ne_zero_of_weightedTerm_ne_zero {R : Subgroup G}
    {δ : G} {μG : Measure G} (d : TwistedGeometricMeasures R (MonoidHom.id G) δ μG)
    (ω : G →* Circle) (f : G → ℂ) (h : d.weightedTerm ω f ≠ 0) :
    ∃ x : G, f (x⁻¹ * δ * x) ≠ 0 := by
  unfold TwistedGeometricMeasures.weightedTerm at h
  split_ifs at h with hω
  · exact exists_ne_zero_of_weightedOrbitalIntegral_ne_zero ω δ hω _ f (right_ne_zero_of_mul h)
  · exact absurd rfl h

/-- A nonzero term of the simple trace formula has a conjugate of `δ` at which `f` does not
vanish. -/
theorem TwistedGeometricMeasures.exists_ne_zero_of_term_ne_zero {R : Subgroup G}
    {δ : G} {μG : Measure G} (d : TwistedGeometricMeasures R (MonoidHom.id G) δ μG)
    (f : G → ℂ) (h : d.term f ≠ 0) : ∃ x : G, f (x⁻¹ * δ * x) ≠ 0 :=
  exists_twistedOrbit_ne_zero_of_twistedOrbitalIntegral_ne_zero _ f (right_ne_zero_of_mul h)

/-- The term of the simple trace formula vanishes when `f` vanishes on the conjugacy class. -/
theorem TwistedGeometricMeasures.term_eq_zero {R : Subgroup G}
    {δ : G} {μG : Measure G} (d : TwistedGeometricMeasures R (MonoidHom.id G) δ μG)
    (f : G → ℂ) (h : ∀ x : G, f (x⁻¹ * δ * x) = 0) : d.term f = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := d.exists_ne_zero_of_term_ne_zero f hne
  exact hx (h x)

open Classical in
/-- The measure quantification in the geometric side of the weighted simple trace formula. -/
def SimpleWeightedGeometricExpansion (R : Subgroup G) (ω : G →* Circle) (μG : Measure G)
    (f : G → ℂ) (t : ℂ) {m : ℕ} (r : Fin m → R) : Prop :=
  ∀ [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (r j : G)))]
    [∀ j, BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (r j : G)))]
    [∀ j, MeasurableSpace (LeftQuotient (R.subgroupOf
      (twistedCentralizer (MonoidHom.id G) (r j : G))))]
    [∀ j, BorelSpace (LeftQuotient (R.subgroupOf
      (twistedCentralizer (MonoidHom.id G) (r j : G))))]
    (μC : ∀ j, Measure (twistedCentralizer (MonoidHom.id G) (r j : G)))
    [∀ j, (μC j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μC j)]
    [∀ j, (μC j).IsOpenPosMeasure]
    (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) (r j : G))))
    (νD : ∀ j, Measure (LeftQuotient (R.subgroupOf
      (twistedCentralizer (MonoidHom.id G) (r j : G))))),
    (∀ j, IsCompatible (twistedCentralizer (MonoidHom.id G) (r j : G)) μG (μC j) (νC j)) →
    (∀ j, IsCompatible (R.subgroupOf (twistedCentralizer (MonoidHom.id G) (r j : G)))
      (μC j) Measure.count (νD j)) →
    (∀ j, νD j Set.univ ≠ ⊤) ∧
    (∀ j, Integrable (twistedOrbitFunction (MonoidHom.id G) (r j : G) f) (νC j)) ∧
    t = ∑ j, if hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (r j : G), ω c = 1 then
      ((νD j Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω (r j : G) hω (νC j) f
    else 0

set_option backward.isDefEq.respectTransparency.types false in
/-- A weighted geometric expansion supplies its value for each family of bundled measures. -/
theorem bundledWeightedTraceSum (R : Subgroup G) (ω : G →* Circle) (μG : Measure G)
    (f : G → ℂ) (t : ℂ) {m : ℕ} (r : Fin m → R)
    (h : SimpleWeightedGeometricExpansion R ω μG f t r)
    (d : ∀ j, TwistedGeometricMeasures R (MonoidHom.id G) (r j : G) μG) :
    t = ∑ j, (d j).weightedTerm ω f := by
  let C (j : Fin m) := twistedCentralizer (MonoidHom.id G) (r j : G)
  let D (j : Fin m) := R.subgroupOf (C j)
  let mC : ∀ j, MeasurableSpace (LeftQuotient (C j)) :=
    fun j => leftQuotientMeasurableSpace (C j)
  let : ∀ j, BorelSpace (LeftQuotient (C j)) := fun j => leftQuotient_borelSpace (C j)
  let mD : ∀ j, MeasurableSpace (LeftQuotient (D j)) :=
    fun j => leftQuotientMeasurableSpace (D j)
  let : ∀ j, BorelSpace (LeftQuotient (D j)) := fun j => leftQuotient_borelSpace (D j)
  let μC : ∀ j, Measure (C j) := fun j => (d j).centralizer
  let : ∀ j, (μC j).IsMulRightInvariant := fun j => (d j).rightInvariant
  let : ∀ j, IsFiniteMeasureOnCompacts (μC j) := fun j => (d j).finiteOnCompacts
  let : ∀ j, (μC j).IsOpenPosMeasure := fun j => (d j).openPos
  have hh := h μC (fun j => (d j).orbital) (fun j => (d j).rational)
    (fun j => (d j).orbital_compatible) (fun j => (d j).rational_compatible)
  exact hh.2.2

variable {GH : Type*} [Group GH] [TopologicalSpace GH] [IsTopologicalGroup GH]
  [MeasurableSpace GH] [BorelSpace GH]

open Classical in
set_option backward.isDefEq.respectTransparency.types false in
/-- A term comparison quantified over all compatible measures, as in the comparison of the
simple and the weighted simple trace formulas, for bundled measures. -/
theorem term_eq_mul_weightedTerm (RH : Subgroup GH) (RG : Subgroup G) (μH : Measure GH)
    (μG : Measure G) (x : GH) (y : G) (fH : GH → ℂ) (fG : G → ℂ) (ω : G →* Circle) (c : ℂ)
    (h : ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id GH) x))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id GH) x))]
        [MeasurableSpace (LeftQuotient (RH.subgroupOf (twistedCentralizer (MonoidHom.id GH) x)))]
        [BorelSpace (LeftQuotient (RH.subgroupOf (twistedCentralizer (MonoidHom.id GH) x)))]
        (μr : Measure (twistedCentralizer (MonoidHom.id GH) x))
        [μr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μr] [μr.IsOpenPosMeasure]
        (νr : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id GH) x)))
        (νΓr : Measure (LeftQuotient (RH.subgroupOf (twistedCentralizer (MonoidHom.id GH) x)))),
        IsCompatible (twistedCentralizer (MonoidHom.id GH) x) μH μr νr →
        IsCompatible (RH.subgroupOf (twistedCentralizer (MonoidHom.id GH) x))
          μr Measure.count νΓr →
      ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) y))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) y))]
        [MeasurableSpace (LeftQuotient (RG.subgroupOf (twistedCentralizer (MonoidHom.id G) y)))]
        [BorelSpace (LeftQuotient (RG.subgroupOf (twistedCentralizer (MonoidHom.id G) y)))]
        (μq : Measure (twistedCentralizer (MonoidHom.id G) y))
        [μq.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μq] [μq.IsOpenPosMeasure]
        (νq : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) y)))
        (νΓq : Measure (LeftQuotient (RG.subgroupOf (twistedCentralizer (MonoidHom.id G) y)))),
        IsCompatible (twistedCentralizer (MonoidHom.id G) y) μG μq νq →
        IsCompatible (RG.subgroupOf (twistedCentralizer (MonoidHom.id G) y))
          μq Measure.count νΓq →
        ((νΓr Set.univ).toReal : ℂ) * orbitalIntegral x νr fH =
          c * if hω : ∀ z ∈ twistedCentralizer (MonoidHom.id G) y, ω z = 1 then
            ((νΓq Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω y hω νq fG
          else 0)
    (d : TwistedGeometricMeasures RH (MonoidHom.id GH) x μH)
    (e : TwistedGeometricMeasures RG (MonoidHom.id G) y μG) :
    d.term fH = c * e.weightedTerm ω fG := by
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.openPos
  let := e.rightInvariant
  let := e.finiteOnCompacts
  let := e.openPos
  exact h d.centralizer d.orbital d.rational d.orbital_compatible d.rational_compatible
    e.centralizer e.orbital e.rational e.orbital_compatible e.rational_compatible

set_option backward.isDefEq.respectTransparency.types false in
/-- A vanishing of weighted orbital integrals quantified over all compatible measures gives
the vanishing of the weighted term for bundled measures. -/
theorem weightedTerm_eq_zero (RG : Subgroup G) (μG : Measure G) (y : G) (fG : G → ℂ)
    (ω : G →* Circle)
    (h : ∀ (hω : ∀ z ∈ twistedCentralizer (MonoidHom.id G) y, ω z = 1)
        [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) y))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) y))]
        (μq : Measure (twistedCentralizer (MonoidHom.id G) y))
        [μq.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μq] [μq.IsOpenPosMeasure]
        (νq : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) y))),
        IsCompatible (twistedCentralizer (MonoidHom.id G) y) μG μq νq →
        weightedOrbitalIntegral ω y hω νq fG = 0)
    (e : TwistedGeometricMeasures RG (MonoidHom.id G) y μG) :
    e.weightedTerm ω fG = 0 := by
  let := e.rightInvariant
  let := e.finiteOnCompacts
  let := e.openPos
  unfold TwistedGeometricMeasures.weightedTerm
  split_ifs with hω
  · rw [h hω e.centralizer e.orbital e.orbital_compatible, mul_zero]
  · rfl

end Weighted

local instance inductionComparisonProofIsAffine (K : Type*) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance inductionComparisonProofSmooth (K : Type*) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

section Coordinates

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

/-- Norm-one points of `GL_n` whose rational matrix coordinates are conjugate in `GL_n(K)` are
rationally conjugate. -/
theorem isTwistedConjugate_of_conj_coordinates (x y : normOneSubgroup K GLₙ)
    {a b z : GeneralLinear n K}
    (ha : GeneralLinearGroupPoints.adelicHomeomorph K n (x : AdelicGroupPoints K GLₙ) =
      AdelicGL.rational K n a)
    (hb : GeneralLinearGroupPoints.adelicHomeomorph K n (y : AdelicGroupPoints K GLₙ) =
      AdelicGL.rational K n b)
    (hz : z⁻¹ * a * z = b) :
    IsTwistedConjugate (rationalNormOneSubgroup K GLₙ) (MonoidHom.id (normOneSubgroup K GLₙ))
      x y := by
  obtain ⟨g, hg⟩ := exists_rationalNormOne_gl (K := K) (n := n) z
  refine ⟨g, g.2, normOne_gl_ext ?_⟩
  change GeneralLinearGroupPoints.adelicHomeomorph K n
    (((g : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)⁻¹ * (x : AdelicGroupPoints K GLₙ) *
      ((g : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)) = _
  rw [map_mul, map_mul, map_inv, hg, ha, hb, ← hz, map_mul, map_mul, map_inv]

/-- Rationally conjugate norm-one points of `GL_n` have matrix coordinates conjugate in
`GL_n(K)`. -/
theorem exists_conj_coordinates_of_isTwistedConjugate {x y : normOneSubgroup K GLₙ}
    {a b : GeneralLinear n K}
    (ha : GeneralLinearGroupPoints.adelicHomeomorph K n (x : AdelicGroupPoints K GLₙ) =
      AdelicGL.rational K n a)
    (hb : GeneralLinearGroupPoints.adelicHomeomorph K n (y : AdelicGroupPoints K GLₙ) =
      AdelicGL.rational K n b)
    (h : IsTwistedConjugate (rationalNormOneSubgroup K GLₙ)
      (MonoidHom.id (normOneSubgroup K GLₙ)) x y) :
    ∃ z : GeneralLinear n K, z⁻¹ * a * z = b := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨z, hz⟩ := (mem_rationalNormOneSubgroup_gl_iff g).mp hg
  refine ⟨z, AdelicGL.rational_injective K n ?_⟩
  rw [← hb, map_mul, map_mul, map_inv, hz, ← ha]
  change _ = GeneralLinearGroupPoints.adelicHomeomorph K n
    (((g : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)⁻¹ * (x : AdelicGroupPoints K GLₙ) *
      ((g : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ))
  rw [map_mul, map_mul, map_inv]

/-- A rational matrix whose image at a finite place is regular elliptic is regular elliptic
over `K`. -/
theorem isRegularElliptic_of_localProjection_rational (v : Langlands.Global.FinitePlace K)
    (g₀ : GeneralLinear n K)
    (hg₀ : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (AdelicGL.rational K n g₀)))) : IsRegularElliptic g₀ := by
  refine ⟨isRegularSemisimple_of_localProjection_rational K n v g₀ hg₀, ?_⟩
  have h := hg₀.2
  change Irreducible (g₀.val.map (algebraMap K (Langlands.Global.FiniteCompletion K v))).charpoly
    at h
  rw [Matrix.charpoly_map] at h
  exact (Matrix.charpoly_monic _).irreducible_of_irreducible_map _ _ h

/-- Both compatible measures exist for the centralizer of a norm-one point of `GL_n` with
regular semisimple rational matrix coordinate. -/
theorem nonempty_geometricMeasures_of_isRegularSemisimple
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    (x : normOneSubgroup K GLₙ) {a : GeneralLinear n K}
    (ha : GeneralLinearGroupPoints.adelicHomeomorph K n (x : AdelicGroupPoints K GLₙ) =
      AdelicGL.rational K n a)
    (hreg : IsRegularSemisimple a) :
    Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup K GLₙ)
      (MonoidHom.id (normOneSubgroup K GLₙ)) x Measure.haar) :=
  nonempty_twistedGeometricMeasures_of_commutative (isDiscrete_rationalNormOneSubgroup K GLₙ)
    continuous_id (centralizer_commutative_of_isRegularSemisimple x ha hreg)

end Coordinates

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

attribute [local irreducible] normOneSubgroup rationalNormOneSubgroup twistedCentralizer
  Global.AdelicGroupPoints.topologicalSpace haarQuotientL2IntegratedAction
  fullAEL2CuspidalIntegratedAction

/-- The representatives of a geometric expansion at `v` are distinct rational conjugacy
classes, regular elliptic at `v`, and cover every rational class whose orbit meets the nonzero
set of `f`. The condition `E` supplies the expansion for the representatives. -/
def GeneralLinearGeometricExpansionAt (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (v : Langlands.Global.FinitePlace K) (f : normOneSubgroup K GLₙ → ℂ)
    (E : ∀ {a : ℕ}, (Fin a → rationalNormOneSubgroup K GLₙ) → Prop) : Prop :=
  ∃ (a : ℕ) (r : Fin a → rationalNormOneSubgroup K GLₙ),
    (∀ j k, IsTwistedConjugate (rationalNormOneSubgroup K GLₙ)
      (MonoidHom.id (normOneSubgroup K GLₙ)) (r j : normOneSubgroup K GLₙ)
      (r k : normOneSubgroup K GLₙ) → j = k) ∧
    (∀ j, IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
        ((r j : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ))))) ∧
    (∀ q ∈ rationalNormOneSubgroup K GLₙ,
      (∃ x : normOneSubgroup K GLₙ, f (x⁻¹ * q * x) ≠ 0) →
      ∃ j, IsTwistedConjugate (rationalNormOneSubgroup K GLₙ)
        (MonoidHom.id (normOneSubgroup K GLₙ)) (r j : normOneSubgroup K GLₙ) q) ∧
    E r

set_option hygiene false in
local notation "H₁" => normOneSubgroup L Hₘ

set_option hygiene false in
local notation "G₁" => normOneSubgroup K Gₘₗ

set_option hygiene false in
local notation "RH" => rationalNormOneSubgroup L Hₘ

set_option hygiene false in
local notation "RG" => rationalNormOneSubgroup K Gₘₗ

/-- Comparison of ordinary and weighted geometric expansions for cyclic induction. It
uses the local ellipticity of their representatives and the matching and vanishing
conditions on the rational terms. -/
def GeneralLinearInductionFromGeometricExpansionsStatement : Prop :=
  ∀ (K : Type uK) [Field K] [NumberField K] (L : Type uL) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
  ∀ (b : Module.Basis (Fin l) K L) (m : ℕ)
    [(Measure.haar : Measure H₁).IsMulRightInvariant]
    [(Measure.haar : Measure G₁).IsMulRightInvariant]
    (w : Langlands.Global.FinitePlace L) (v : Langlands.Global.FinitePlace K)
    (fOne : H₁ → ℂ) (φOne : G₁ → ℂ) (ωOne : G₁ →* Circle) (c tH tG : ℂ),
    GeneralLinearGeometricExpansionAt L m w fOne (fun r =>
      SimpleTraceGeometricExpansion RH (MonoidHom.id H₁) Measure.haar fOne tH r) →
    GeneralLinearGeometricExpansionAt K (m * l) v φOne (fun q =>
      SimpleWeightedGeometricExpansion RG ωOne Measure.haar φOne tG q) →
    (∀ r ∈ RH, ∀ q ∈ RG, ∀ (r' : GeneralLinear m L) (q' y : GeneralLinear (m * l) K),
      GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
        AdelicGL.rational L m r' →
      GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (q : AdelicGroupPoints K Gₘₗ) =
        AdelicGL.rational K (m * l) q' →
      restrictionEmbedding b m r' * y = y * q' →
      (IsRegularElliptic (FiniteAdelicGL.localProjection L m w
          (AdelicGL.finite L m (AdelicGL.rational L m r'))) ∨
        IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
          (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) q')))) →
      ∀ (d : TwistedGeometricMeasures RH (MonoidHom.id H₁) r Measure.haar)
        (e : TwistedGeometricMeasures RG (MonoidHom.id G₁) q Measure.haar),
        d.term fOne = c * e.weightedTerm ωOne φOne) →
    (∀ q ∈ RG, ∀ q' : GeneralLinear (m * l) K,
      GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (q : AdelicGroupPoints K Gₘₗ) =
        AdelicGL.rational K (m * l) q' →
      IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
        (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) q'))) →
      (∀ (s : GeneralLinear m L) (y : GeneralLinear (m * l) K),
        restrictionEmbedding b m s * y ≠ y * q') →
      ∀ e : TwistedGeometricMeasures RG (MonoidHom.id G₁) q Measure.haar,
        e.weightedTerm ωOne φOne = 0) →
    (∀ r ∈ RH, ∀ r' : GeneralLinear m L,
      GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
        AdelicGL.rational L m r' →
      ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
      ∀ x : H₁, fOne (x⁻¹ * r * x) = 0) →
    tH = (l : ℂ) * c * tG

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem generalLinearInductionFromGeometricExpansions :
    GeneralLinearInductionFromGeometricExpansionsStatement.{uK, uL} := by
  intro K _ _ L _ _ _ _ σ l hσ b m _ _ w v fOne φOne ωOne c tH tG
    hH hG hMatch hOff hZero
  obtain ⟨mH, r, hrD, hrReg, hrC, hrSum⟩ := hH
  obtain ⟨mG, q, hqD, hqReg, hqC, hqSum⟩ := hG
  -- matrix coordinates of the representatives
  have hrCoord (j : Fin mH) : ∃ a : GeneralLinear m L,
      GeneralLinearGroupPoints.adelicHomeomorph L m
        (((r j : rationalNormOneSubgroup L Hₘ) : normOneSubgroup L Hₘ) :
          AdelicGroupPoints L Hₘ) = AdelicGL.rational L m a := by
    obtain ⟨a, ha⟩ := (mem_rationalNormOneSubgroup_gl_iff _).mp (r j).2
    exact ⟨a, ha.symm⟩
  choose rc hrc using hrCoord
  have hqCoord (k : Fin mG) : ∃ a : GeneralLinear (m * l) K,
      GeneralLinearGroupPoints.adelicHomeomorph K (m * l)
        (((q k : rationalNormOneSubgroup K Gₘₗ) : normOneSubgroup K Gₘₗ) :
          AdelicGroupPoints K Gₘₗ) = AdelicGL.rational K (m * l) a := by
    obtain ⟨a, ha⟩ := (mem_rationalNormOneSubgroup_gl_iff _).mp (q k).2
    exact ⟨a, ha.symm⟩
  choose qc hqc using hqCoord
  have hrEll (j : Fin mH) : IsRegularElliptic (FiniteAdelicGL.localProjection L m w
      (AdelicGL.finite L m (AdelicGL.rational L m (rc j)))) := by
    rw [← hrc j]
    exact hrReg j
  have hqEll (k : Fin mG) : IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
      (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) (qc k)))) := by
    rw [← hqc k]
    exact hqReg k
  -- measures at the representatives
  have hdH (j : Fin mH) : Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup L Hₘ)
      (MonoidHom.id (normOneSubgroup L Hₘ))
      ((r j : rationalNormOneSubgroup L Hₘ) : normOneSubgroup L Hₘ) Measure.haar) :=
    nonempty_geometricMeasures_of_isRegularSemisimple _ (hrc j)
      (isRegularSemisimple_of_localProjection_rational L m w (rc j) (hrEll j))
  have hdG (k : Fin mG) : Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup K Gₘₗ)
      (MonoidHom.id (normOneSubgroup K Gₘₗ))
      ((q k : rationalNormOneSubgroup K Gₘₗ) : normOneSubgroup K Gₘₗ) Measure.haar) :=
    nonempty_geometricMeasures_of_isRegularSemisimple _ (hqc k)
      (isRegularSemisimple_of_localProjection_rational K (m * l) v (qc k) (hqEll k))
  let dH := fun j => (hdH j).some
  let dG := fun k => (hdG k).some
  rw [(bundledGeometricTraceSum _ _ _ _ _ r hrSum dH).2,
    bundledWeightedTraceSum _ _ _ _ _ q hqSum dG]
  refine sum_eq_mul_sum_of_pairing (fun j => (dH j).term fOne)
    (fun k => (dG k).weightedTerm ωOne φOne) c l
    (fun j k => ∃ y : GeneralLinear (m * l) K, restrictionEmbedding b m (rc j) * y = y * qc k)
    ?_ ?_ ?_ ?_
  · -- a nonzero term of `H` is related to a representative of `G`
    intro j hj
    by_cases hreg : IsRegularSemisimple (restrictionEmbedding b m (rc j))
    · obtain ⟨ρ, hρ⟩ := exists_rationalNormOne_gl (K := K) (n := m * l)
        (restrictionEmbedding b m (rc j))
      obtain ⟨e⟩ := nonempty_geometricMeasures_of_isRegularSemisimple _ hρ hreg
      have h1 := hMatch _ (r j).2 _ ρ.2 (rc j) _ 1 (hrc j) hρ (by rw [mul_one, one_mul])
        (Or.inl (hrEll j)) (dH j) e
      have h2 : e.weightedTerm ωOne φOne ≠ 0 := fun h0 => hj (by
        rw [h1, h0, mul_zero])
      obtain ⟨x, hx⟩ := e.exists_ne_zero_of_weightedTerm_ne_zero ωOne φOne h2
      obtain ⟨k, hk⟩ := hqC _ ρ.2 ⟨x, hx⟩
      obtain ⟨z, hz⟩ := exists_conj_coordinates_of_isTwistedConjugate (hqc k) hρ hk
      refine ⟨k, z⁻¹, ?_⟩
      rw [← hz]
      group
    · exact absurd ((dH j).term_eq_zero fOne (hZero _ (r j).2 (rc j) (hrc j) hreg)) hj
  · -- a representative of `H` is related to at most one representative of `G`
    rintro j k k' ⟨y, hy⟩ ⟨y', hy'⟩
    apply hqD
    refine isTwistedConjugate_of_conj_coordinates _ _ (hqc k) (hqc k') (z := y⁻¹ * y') ?_
    have e1 : qc k = y⁻¹ * restrictionEmbedding b m (rc j) * y := by
      rw [mul_assoc, hy, inv_mul_cancel_left]
    have e2 : qc k' = y'⁻¹ * restrictionEmbedding b m (rc j) * y' := by
      rw [mul_assoc, hy', inv_mul_cancel_left]
    rw [e1, e2]
    group
  · -- related terms match
    rintro j k ⟨y, hy⟩
    exact hMatch _ (r j).2 _ (q k).2 (rc j) (qc k) y (hrc j) (hqc k) hy
      (Or.inl (hrEll j)) (dH j) (dG k)
  · -- a representative of `G` with nonzero term is related to exactly `l` representatives
    intro k hk
    have hQ : IsRegularElliptic (qc k) :=
      isRegularElliptic_of_localProjection_rational v _ (hqEll k)
    have hex : ∃ (s : GeneralLinear m L) (y : GeneralLinear (m * l) K),
        restrictionEmbedding b m s * y = y * qc k := by
      by_contra hne
      push Not at hne
      exact right_ne_zero_of_mul hk (hOff _ (q k).2 (qc k) (hqc k) (hqEll k) hne (dG k))
    obtain ⟨s₀, y₀, h₀⟩ := hex
    refine card_filter_restrictionEmbedding_conj hσ b rc ?_ hQ ?_ h₀
    · intro j j' z hz
      exact hrD j j' (isTwistedConjugate_of_conj_coordinates _ _ (hrc j) (hrc j') hz)
    · intro s y hy
      have hsreg : IsRegularSemisimple (restrictionEmbedding b m s) := by
        have hs : restrictionEmbedding b m s = (y⁻¹)⁻¹ * qc k * y⁻¹ := by
          rw [inv_inv, ← hy, mul_inv_cancel_right]
        change (restrictionEmbedding b m s :
          Matrix (Fin (m * l)) (Fin (m * l)) K).charpoly.Separable
        rw [hs, charpoly_glConj]
        exact hQ.1
      obtain ⟨ρ, hρ⟩ := exists_rationalNormOne_gl (K := L) (n := m) s
      obtain ⟨e⟩ := nonempty_geometricMeasures_of_isRegularSemisimple _ hρ
        (isRegularSemisimple_of_restrictionEmbedding hσ b hsreg)
      have h1 := hMatch _ ρ.2 _ (q k).2 s (qc k) y hρ (hqc k) hy
        (Or.inr (hqEll k)) e (dG k)
      have h2 : e.term fOne ≠ 0 := by
        rw [h1]
        exact hk
      obtain ⟨x, hx⟩ := e.exists_ne_zero_of_term_ne_zero fOne h2
      obtain ⟨j, hj⟩ := hrC _ ρ.2 ⟨x, hx⟩
      obtain ⟨z, hz⟩ := exists_conj_coordinates_of_isTwistedConjugate (hrc j) hρ hj
      exact ⟨j, z, hz⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The comparison of the weighted simple trace formula for `GL_{ml}` over `K` with the simple
trace formula for `GL_m` over `L`: `tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`. -/
theorem generalLinearInductionTraceComparison :
    GeneralLinearInductionTraceComparisonStatement.{uK, uL} := by
  intro K _ _ L _ _ _ _ σ l hσ b m hPDL hPDK hH TH iH hiH _ IH _ eH hcH _
    hG TG iG hiG _ IG _ eG hcG _ μH μG ω hωc hω1 ωQ hωQ M hM
    f₁ f₂ hf₁ hf₂ hfP f w hfEll φ₁ φ₂ hφ₁ hφ₂ hφP φ v hφEll fOne φOne ωOne c
    hMatch hOff hZero
  dsimp only [μH] at hf₁ hf₂
  dsimp only [μG] at hφ₁ hφ₂
  obtain ⟨hf, hClassH, mH, r, hrD, hrReg, hrC, hrSum⟩ :=
    generalLinearSimpleTraceFormula L m hPDL hH TH iH hiH IH eH hcH f₁ f₂
      (by with_reducible exact hf₁) (by with_reducible exact hf₂) (fun P x y => hfP P x y) w
      (by with_reducible exact hfEll)
  obtain ⟨hφ, hClassG, mG, q, hqD, hqReg, hqC, hqSum⟩ :=
    generalLinearSimpleWeightedTraceFormula K (m * l) hPDK hG TG iG hiG IG eG hcG ω hωc hω1
      ωQ hωQ M hM φ₁ φ₂ (by with_reducible exact hφ₁) (by with_reducible exact hφ₂)
      (fun P x y => hφP P x y) v (by with_reducible exact hφEll)
  refine ⟨hf, hφ, hClassH, hClassG,
    generalLinearInductionFromGeometricExpansions K L σ l hσ b m w v fOne φOne ωOne c _ _
      ⟨mH, r, hrD, hrReg, hrC, hrSum⟩ ⟨mG, q, hqD, hqReg, hqC, hqSum⟩ ?_ ?_ hZero⟩
  · intro r hr q hq r' q' y hr' hq' hy hell d e
    exact term_eq_mul_weightedTerm _ _ _ _ _ _ fOne φOne ωOne c
      (hMatch r hr q hq r' q' y hr' hq' hy hell) d e
  · intro q hq q' hq' hell hnone d
    exact weightedTerm_eq_zero _ _ _ φOne ωOne (hOff q hq q' hq' hell hnone) d

end Langlands.TraceFormula
