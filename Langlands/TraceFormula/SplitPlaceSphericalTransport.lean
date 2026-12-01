import Langlands.Automorphic.LocalSphericalHecke
import Langlands.Global.FiniteAdelicGL.SphericalArithmeticTransport
import Langlands.Global.FiniteAdelicGL.BlockInductionNormalization
import Langlands.Global.AdelicFunctoriality.CompletedRamification
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftStatement

/-!
# Spherical Hecke spectra along isomorphisms of local general linear groups

An isomorphism `f` between the groups `GL_{r+1}` of two finite completions of number fields
that matches the spherical subgroups, the standard spherical double cosets and the normalized
spherical Haar measures, between completions with the same residue cardinality, carries the
spherical Hecke spectrum of a local realization to that of any local realization intertwined
with it through `f`. At a place `v` of `K` and a place `w` of `L` above it at which the completed
embedding `K_v → L_w` is bijective, the entrywise embedding has these properties; hence the
spherical spectrum of a local component over `L` at `w` whose pullback to `GL_{r+1}(K_v)` is
isomorphic to a local component over `K` at `v` is that of the latter. See the paired Markdown.
-/

noncomputable section

universe u uK uL uG uH uV uW

set_option autoImplicit false

namespace Langlands.TraceFormula.SplitSphericalTransport

open Langlands.Global AdelicFunctoriality AdelicGLTransport FiniteAdelicGL Unramified
open Langlands.Automorphic
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (SchwartzBruhat)
open HarmonicAnalysis.AlgebraicIntegral

private theorem integratedAction_changeVariables
    {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {ν : Measure H} [IsFiniteMeasureOnCompacts ν]
    {f : G → H} (hf : MeasurePreserving f μ ν)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (σ : Representation ℂ H W) (hσ : IsSmooth σ)
    (φ : SchwartzBruhat G) (ψ : SchwartzBruhat H)
    (hφψ : ∀ g, φ g = ψ (f g)) (T : V →ₗ[ℂ] W) (x : V)
    (hT : ∀ g, T (ρ g x) = σ (f g) (T x)) :
    T (Hecke.integratedAction μ ρ hρ φ x) = Hecke.integratedAction ν σ hσ ψ (T x) := by
  simp only [Hecke.integratedAction_apply]
  rw [← integral_linearMap _ (Hecke.actionIntegrand_finMeasSupp μ ρ hρ φ x) T,
    ← integral_comp_measurePreserving (Hecke.actionIntegrand σ hσ ψ (T x)) f hf]
  congr 1
  ext g
  simp only [SimpleFunc.map_apply, SimpleFunc.coe_comp, Function.comp_apply, Hecke.actionIntegrand_apply,
    map_smul, hφψ g, hT g]


local instance splitSphericalRationalGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance splitSphericalContinuousGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance splitSphericalSmoothGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance splitSphericalFormsGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance splitSphericalSpaceGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} (S : LocalRealization F n v) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

section Generic

variable {F₁ : Type uK} {F₂ : Type uL} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
  {v₁ : FinitePlace F₁} {v₂ : FinitePlace F₂} {r : ℕ}
  (f : FiniteLocalGL F₁ (r + 1) v₁ ≃* FiniteLocalGL F₂ (r + 1) v₂)
  (hsph : ∀ g, f g ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r ↔
    g ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r)
  {S : LocalRealization F₁ (r + 1) v₁} {T : LocalRealization F₂ (r + 1) v₂}
  (B : S.Space ≃ₗ[ℂ] T.Space)
  (hB : ∀ (g : FiniteLocalGL F₁ (r + 1) v₁) (x : S.Space),
    B (S.representation g x) = T.representation (f g) (B x))

/-- Restrict the equivalence of transported representations to spherical fixed vectors. -/
def sphericalVectorsTransportEquiv : S.SphericalVectors ≃ₗ[ℂ] T.SphericalVectors := by
  refine B.ofSubmodules S.SphericalVectors T.SphericalVectors (le_antisymm ?_ ?_)
  · rintro y ⟨x, hx, rfl⟩ g
    let k := f.symm (g : FiniteLocalGL F₂ (r + 1) v₂)
    have hk : f k = (g : FiniteLocalGL F₂ (r + 1) v₂) := f.apply_symm_apply g
    have hg : f k ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r :=
      hk.symm ▸ g.property
    have hmem := (hsph k).mp hg
    calc
      T.representation (g : FiniteLocalGL F₂ (r + 1) v₂) (B x) =
          T.representation (f k) (B x) :=
        congrArg (fun t : FiniteLocalGL F₂ (r + 1) v₂ => T.representation t (B x)) hk.symm
      _ = B (S.representation k x) := (hB k x).symm
      _ = B x := congrArg B (hx ⟨k, hmem⟩)
  · intro y hy
    refine ⟨B.symm y, ?_, B.apply_symm_apply y⟩
    intro g
    let k := f (g : FiniteLocalGL F₁ (r + 1) v₁)
    have hk := (hsph g).mpr g.property
    apply B.injective
    calc
      B (S.representation (g : FiniteLocalGL F₁ (r + 1) v₁) (B.symm y)) =
          T.representation k (B (B.symm y)) := hB g (B.symm y)
      _ = T.representation k y := congrArg (T.representation k) (B.apply_symm_apply y)
      _ = y := hy ⟨k, hk⟩
      _ = B (B.symm y) := (B.apply_symm_apply y).symm

@[simp] theorem sphericalVectorsTransportEquiv_apply (x : S.SphericalVectors) :
    (sphericalVectorsTransportEquiv f hsph B hB x : T.Space) = B (x : S.Space) := rfl

section CanonicalHecke

local instance splitSphericalTopology {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} : TopologicalSpace (FiniteLocalGL F n v) :=
  (CompletionPadic.padicField v).canonicalGeneralLinearTopology n
local instance splitSphericalTopologicalGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} : IsTopologicalGroup (FiniteLocalGL F n v) :=
  (CompletionPadic.padicField v).canonicalGeneralLinearTopologicalGroup n
local instance splitSphericalT2 {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} : T2Space (FiniteLocalGL F n v) :=
  (CompletionPadic.padicField v).canonicalGeneralLinearT2Space n
local instance splitSphericalMeasurable {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} : MeasurableSpace (FiniteLocalGL F n v) := borel _
local instance splitSphericalBorel {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} : BorelSpace (FiniteLocalGL F n v) := ⟨rfl⟩

local instance splitSphericalHaar {F : Type*} [Field F] [NumberField F]
    {v : FinitePlace F} {r : ℕ} : (sphericalHaar (CompletionPadic.padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (CompletionPadic.padicField v) r

variable (hcos : ∀ (i : Fin (r + 2)) (g : FiniteLocalGL F₁ (r + 1) v₁),
    f g ∈ DoubleCoset.doubleCoset (standardDiagonal (CompletionPadic.padicField v₂) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r) ↔
      g ∈ DoubleCoset.doubleCoset (standardDiagonal (CompletionPadic.padicField v₁) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r))
  (hmeas : MeasurePreserving (fun g : FiniteLocalGL F₁ (r + 1) v₁ => f g)
    (sphericalHaar (CompletionPadic.padicField v₁) r) (sphericalHaar (CompletionPadic.padicField v₂) r))
  (hq : (CompletionPadic.padicField v₁).canonicalTopologicalData.residueCardinality =
    (CompletionPadic.padicField v₂).canonicalTopologicalData.residueCardinality)

include hsph hcos hmeas in
/-- The transported spherical vectors intertwine the standard spherical Hecke operators. -/
theorem standardHeckeOperator_transport
    (i : Fin (r + 2)) (x : S.SphericalVectors) :
    sphericalVectorsTransportEquiv f hsph B hB (S.standardHeckeOperator i x) =
      T.standardHeckeOperator i (sphericalVectorsTransportEquiv f hsph B hB x) := by
  apply Subtype.ext
  simp only [sphericalVectorsTransportEquiv_apply, LocalRealization.standardHeckeOperator,
    LocalRealization.sphericalHeckeAction]
  refine integratedAction_changeVariables hmeas
    _ _ _ _ _ _ ?_ B.toLinearMap (x : S.Space) ?_
  · intro g
    change standardHeckeElement (CompletionPadic.padicField v₁) r i g =
      standardHeckeElement (CompletionPadic.padicField v₂) r i (f g)
    refine (standardHeckeElement_apply (CompletionPadic.padicField v₁) r i g).trans
      (Eq.trans ?_ (standardHeckeElement_apply (CompletionPadic.padicField v₂) r i
        (f g)).symm)
    simp only [Hecke.TestFunction.doubleCosetSet, ← OpenSubgroup.coe_toSubgroup,
      sphericalOpenSubgroup_toSubgroup]
    have hc := hcos i g
    by_cases hg : g ∈ DoubleCoset.doubleCoset
        (standardDiagonal (CompletionPadic.padicField v₁) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hc.mpr hg)]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun h => hg (hc.mp h))]
  · exact fun g => hB g x

include hsph hB hcos hmeas hq in
/-- The spherical spectrum passes across the transport. -/
theorem hasSphericalHeckeSpectrum_transport
    (s : Eigenvalues (r + 1)) (hs : S.HasSphericalHeckeSpectrum s) :
    T.HasSphericalHeckeSpectrum s := by
  let U := sphericalVectorsTransportEquiv f hsph B hB
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ := S.SphericalVectors.ne_bot_iff.mp hs.1
    refine T.SphericalVectors.ne_bot_iff.mpr ⟨_, (U ⟨x, hx⟩).property, ?_⟩
    intro hz
    have h0 : U ⟨x, hx⟩ = 0 := Subtype.ext hz
    exact hx0 (congrArg Subtype.val (U.injective (h0.trans U.map_zero.symm)))
  · intro i y
    let x : S.SphericalVectors := U.symm y
    have hx : U x = y := U.apply_symm_apply y
    let sourceScalar := standardHeckeScalar (CompletionPadic.padicField v₁) s i
    let targetScalar := standardHeckeScalar (CompletionPadic.padicField v₂) s i
    have hscalar : sourceScalar = targetScalar := by
      simp only [sourceScalar, targetScalar, standardHeckeScalar, hq]
    calc
      T.standardHeckeOperator i y = T.standardHeckeOperator i (U x) :=
        congrArg (T.standardHeckeOperator i) hx.symm
      _ = U (S.standardHeckeOperator i x) := (standardHeckeOperator_transport f hsph B hB hcos hmeas i x).symm
      _ = U (sourceScalar • x) := congrArg U (hs.2 i x)
      _ = sourceScalar • U x := U.map_smul sourceScalar x
      _ = targetScalar • y := congrArg₂ (fun (c : ℂ) (z : T.SphericalVectors) => c • z) hscalar hx

end CanonicalHecke

include hsph in
/-- A group isomorphism matching the spherical subgroups and sending each standard diagonal
element into the corresponding standard double coset matches the standard double cosets. -/
theorem mem_standardDoubleCoset_iff
    (hdiag : ∀ i : Fin (r + 2), f (standardDiagonal (CompletionPadic.padicField v₁) r i) ∈
      DoubleCoset.doubleCoset (standardDiagonal (CompletionPadic.padicField v₂) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r))
    (i : Fin (r + 2)) (g : FiniteLocalGL F₁ (r + 1) v₁) :
    f g ∈ DoubleCoset.doubleCoset (standardDiagonal (CompletionPadic.padicField v₂) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₂) r) ↔
      g ∈ DoubleCoset.doubleCoset (standardDiagonal (CompletionPadic.padicField v₁) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField v₁) r) := by
  rw [← DoubleCoset.doubleCoset_eq_of_mem (hdiag i)]
  simp only [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    exact ⟨x, (hsph x).mp hx, y, (hsph y).mp hy, f.injective (by
      simpa only [map_mul] using h)⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨f x, (hsph x).mpr hx, f y, (hsph y).mpr hy, by
      simp only [map_mul]⟩

end Generic

section Split

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField WithZero Langlands.Global.AdelicFunctoriality.FiniteExtension

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : FinitePlace K) (w : FinitePlacesAbove L v)
  (hw : Function.Bijective (FiniteExtension.completionMap v w.1))

include hw in
/-- A bijective completed embedding has local degree one. -/
theorem finrank_eq_one_of_bijective :
    Module.finrank (v.adicCompletion K) (w.1.adicCompletion L) = 1 :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw

include hw in
/-- A bijective completed embedding has ramification index one. -/
theorem ramificationIdx_eq_one_of_bijective : w.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have h := (localDegree_eq v w.1).symm.trans (finrank_eq_one_of_bijective v w hw)
  exact Nat.eq_one_of_mul_eq_one_right h

include hw in
/-- A bijective completed embedding has inertia degree one. -/
theorem inertiaDeg_eq_one_of_bijective : w.1.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have h := (localDegree_eq v w.1).symm.trans (finrank_eq_one_of_bijective v w hw)
  exact Nat.eq_one_of_mul_eq_one_left h

include hw in
/-- A bijective completed embedding preserves valuations. -/
theorem valuation_completionMap_of_bijective (x : v.adicCompletion K) :
    (Valued.v (FiniteExtension.completionMap v w.1 x) : ℤᵐ⁰) = Valued.v x := by
  rw [FiniteExtension.valuation_completionMap, ramificationIdx_eq_one_of_bijective v w hw, pow_one]

include hw in
/-- A bijective completed embedding preserves and reflects integrality. -/
theorem completionMap_mem_integers_iff (x : v.adicCompletion K) :
    FiniteExtension.completionMap v w.1 x ∈ w.1.adicCompletionIntegers L ↔
      x ∈ v.adicCompletionIntegers K := by
  rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers,
    valuation_completionMap_of_bijective v w hw]

/-- The completed embedding at a place with bijective completed embedding, as a ring
isomorphism. -/
def splitCompletionEquiv : v.adicCompletion K ≃+* w.1.adicCompletion L :=
  (BaseChange.degreeOneCompletionEquiv v w (finrank_eq_one_of_bijective v w hw)).toRingEquiv

theorem splitCompletionEquiv_apply (x : v.adicCompletion K) :
    splitCompletionEquiv v w hw x = FiniteExtension.completionMap v w.1 x := rfl

/-- Entrywise transport along `splitCompletionEquiv`. -/
def splitGeneralLinearEquiv (n : ℕ) :
    FiniteLocalGL K n v ≃* FiniteLocalGL L n w.1 :=
  (GeneralLinear.fieldEquiv n (splitCompletionEquiv v w hw)
    (BaseChange.degreeOneCompletionEquiv_bicontinuous v w (finrank_eq_one_of_bijective v w hw)).1
    (BaseChange.degreeOneCompletionEquiv_bicontinuous v w
      (finrank_eq_one_of_bijective v w hw)).2).toMulEquiv

theorem splitGeneralLinearEquiv_apply (n : ℕ) (g : FiniteLocalGL K n v) :
    splitGeneralLinearEquiv v w hw n g =
      Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w.1) g := rfl

/-- The entrywise transport matches the spherical subgroups. -/
theorem splitGeneralLinearEquiv_mem_sphericalSubgroup_iff (r : ℕ) (g : FiniteLocalGL K (r + 1) v) :
    splitGeneralLinearEquiv v w hw (r + 1) g ∈
        Correspondence.sphericalSubgroup (CompletionPadic.padicField w.1) r ↔
      g ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField v) r := by
  rw [← localIntegral_eq_sphericalSubgroup L w.1 r, ← localIntegral_eq_sphericalSubgroup K v r]
  change splitGeneralLinearEquiv v w hw (r + 1) g ∈ localIntegral L (r + 1) w.1 ↔
    g ∈ localIntegral K (r + 1) v
  rw [mem_localIntegral, mem_localIntegral, ← map_inv]
  change ((∀ i j, FiniteExtension.completionMap v w.1 (g i j) ∈ w.1.adicCompletionIntegers L) ∧
      (∀ i j, FiniteExtension.completionMap v w.1 (g⁻¹ i j) ∈ w.1.adicCompletionIntegers L)) ↔ _
  simp only [completionMap_mem_integers_iff v w hw]

include hw in
/-- The two completions have the same residue cardinality. -/
theorem residueCardinality_eq_of_bijective :
    (CompletionPadic.padicField v).canonicalTopologicalData.residueCardinality =
      (CompletionPadic.padicField w.1).canonicalTopologicalData.residueCardinality := by
  rw [CompletionPadic.canonicalResidueCardinality_eq_absNorm,
    CompletionPadic.canonicalResidueCardinality_eq_absNorm,
    ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal, inertiaDeg_eq_one_of_bijective v w hw,
    pow_one]

private theorem splitGeneralLinearEquiv_diagonalUnits (n : ℕ)
    (d : Fin n → (FiniteCompletion K v)ˣ) :
    splitGeneralLinearEquiv v w hw n (GeneralLinear.Iwasawa.diagonalUnits d) =
      GeneralLinear.Iwasawa.diagonalUnits
        (fun j => Units.map (splitCompletionEquiv v w hw).toMonoidHom (d j)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change splitCompletionEquiv v w hw ((GeneralLinear.Iwasawa.diagonalUnits d).val i j) = _
  simp only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The entrywise transport sends each standard diagonal element into the corresponding
standard spherical double coset. -/
theorem splitGeneralLinearEquiv_standardDiagonal_mem (r : ℕ) (i : Fin (r + 2)) :
    splitGeneralLinearEquiv v w hw (r + 1) (standardDiagonal (CompletionPadic.padicField v) r i) ∈
      DoubleCoset.doubleCoset (standardDiagonal (CompletionPadic.padicField w.1) r i)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField w.1) r)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField w.1) r) := by
  let e := splitCompletionEquiv v w hw
  let sourceUniformizer := (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit
  let targetUniformizer := (CompletionPadic.padicField w.1).canonicalTopologicalData.uniformizerUnit
  let ratio := Units.map e.toMonoidHom sourceUniformizer * targetUniformizer⁻¹
  have hratio : (Valued.v : Valuation (FiniteCompletion L w.1) ℤᵐ⁰)
      (ratio : FiniteCompletion L w.1) = 1 := by
    change Valued.v (FiniteExtension.completionMap v w.1 (sourceUniformizer : FiniteCompletion K v) *
      ((targetUniformizer⁻¹ : (FiniteCompletion L w.1)ˣ) : FiniteCompletion L w.1)) = 1
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, valuation_completionMap_of_bijective v w hw,
      completion_uniformizer_value, completion_uniformizer_value]
    exact mul_inv_cancel₀ WithZero.exp_ne_zero
  let d : Fin (r + 1) → (FiniteCompletion L w.1)ˣ :=
    fun j => if j.val < i.val then ratio else 1
  have hd : GeneralLinear.Iwasawa.diagonalUnits d ∈
      Correspondence.sphericalSubgroup (CompletionPadic.padicField w.1) r := by
    let := (CompletionPadic.padicField w.1).canonicalTopologicalData.valuativeRel
    change GeneralLinear.Iwasawa.diagonalUnits d ∈
      Conductor.integralSubgroup (ValuativeRel.valuation (FiniteCompletion L w.1)).integer r
    apply GeneralLinear.Iwasawa.diagonalUnits_mem
    intro j
    have he := valuativeRel_valuation_isEquiv
      (CompletionPadic.padicField w.1).canonicalTopologicalData Valued.v
      (CompletionPadic.topologicalData_vle w.1)
    rw [he.eq_one_iff_eq_one]
    by_cases hj : j.val < i.val
    · simpa only [d, ite_eq_left hj] using hratio
    · simp [d, hj]
  rw [DoubleCoset.mem_doubleCoset]
  refine ⟨GeneralLinear.Iwasawa.diagonalUnits d, hd, 1, one_mem _, ?_⟩
  rw [mul_one]
  unfold standardDiagonal
  rw [splitGeneralLinearEquiv_diagonalUnits, ← map_mul]
  congr 1
  funext j
  by_cases hj : j.val < i.val <;> simp [d, ratio, hj, Pi.mul_apply, e, sourceUniformizer,
    targetUniformizer]

section Haar

open MeasureTheory

private def splitGeneralLinearCanonical (n : ℕ) :
    @ContinuousMulEquiv (FiniteLocalGL K n v)
      ((CompletionPadic.padicField v).canonicalGeneralLinearTopology n)
      (FiniteLocalGL L n w.1)
      ((CompletionPadic.padicField w.1).canonicalGeneralLinearTopology n) _ _ := by
  let f := GeneralLinear.fieldEquiv n (splitCompletionEquiv v w hw)
    (BaseChange.degreeOneCompletionEquiv_bicontinuous v w (finrank_eq_one_of_bijective v w hw)).1
    (BaseChange.degreeOneCompletionEquiv_bicontinuous v w (finrank_eq_one_of_bijective v w hw)).2
  refine @ContinuousMulEquiv.mk (FiniteLocalGL K n v)
    ((CompletionPadic.padicField v).canonicalGeneralLinearTopology n)
    (FiniteLocalGL L n w.1) ((CompletionPadic.padicField w.1).canonicalGeneralLinearTopology n) _ _
    f.toMulEquiv ?_ ?_
  · change @Continuous _ _
      ((CompletionPadic.padicField v).canonicalGeneralLinearTopology n)
      ((CompletionPadic.padicField w.1).canonicalGeneralLinearTopology n) (fun g => f g)
    rw [← localGL_topology_eq K v n, ← localGL_topology_eq L w.1 n]
    exact f.continuous
  · change @Continuous _ _
      ((CompletionPadic.padicField w.1).canonicalGeneralLinearTopology n)
      ((CompletionPadic.padicField v).canonicalGeneralLinearTopology n) (fun g => f.symm g)
    rw [← localGL_topology_eq L w.1 n, ← localGL_topology_eq K v n]
    exact f.symm.continuous

local instance splitHaarTopology {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) (n : ℕ) : TopologicalSpace (FiniteLocalGL F n v) :=
  (CompletionPadic.padicField v).canonicalGeneralLinearTopology n

local instance splitHaarTopologicalGroup {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) (n : ℕ) : IsTopologicalGroup (FiniteLocalGL F n v) :=
  (CompletionPadic.padicField v).canonicalGeneralLinearTopologicalGroup n

local instance splitHaarMeasurable {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) (n : ℕ) : MeasurableSpace (FiniteLocalGL F n v) :=
  borel _

local instance splitHaarBorel {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) (n : ℕ) : BorelSpace (FiniteLocalGL F n v) :=
  ⟨rfl⟩

/-- The entrywise transport preserves the Haar measures normalized on the spherical
subgroups. -/
theorem measurePreserving_splitGeneralLinearEquiv (r : ℕ) :
    MeasurePreserving (fun g : FiniteLocalGL K (r + 1) v => splitGeneralLinearEquiv v w hw (r + 1) g)
      (sphericalHaar (CompletionPadic.padicField v) r)
      (sphericalHaar (CompletionPadic.padicField w.1) r) := by
  let f := splitGeneralLinearCanonical v w hw (r + 1)
  refine ⟨f.continuous.measurable, ?_⟩
  exact RankinSelberg.FieldTransport.normalizedCompactOpenHaar_map f
    (sphericalOpenSubgroup (CompletionPadic.padicField v) r)
    (sphericalOpenSubgroup_isCompact (CompletionPadic.padicField v) r)
    (sphericalOpenSubgroup (CompletionPadic.padicField w.1) r)
    (sphericalOpenSubgroup_isCompact (CompletionPadic.padicField w.1) r)
    (splitGeneralLinearEquiv_mem_sphericalSubgroup_iff v w hw r)

end Haar

include hw in
/-- **Spherical spectra at a place with bijective completed embedding.** Let `w` be a place of
`L` above `v` whose completed embedding `K_v → L_w` is bijective, `A` a local realization of
`GL_{r+1}` over `L` at `w` and `B` one over `K` at `v`. If the pullback of `A` to
`GL_{r+1}(K_v)` along the completed embedding is isomorphic to `B`, then every spherical Hecke
spectrum of `B` is a spherical Hecke spectrum of `A`. -/
theorem hasSphericalHeckeSpectrum_of_completionPlaceAbove_equiv {r : ℕ}
    (A : LocalRealization L (r + 1) w.1) (B : LocalRealization K (r + 1) v)
    (e : (completionPlaceAboveRepresentation v w A.representation).Equiv B.representation)
    (s : Eigenvalues (r + 1)) (hs : B.HasSphericalHeckeSpectrum s) :
    A.HasSphericalHeckeSpectrum s :=
  hasSphericalHeckeSpectrum_transport (splitGeneralLinearEquiv v w hw (r + 1))
    (splitGeneralLinearEquiv_mem_sphericalSubgroup_iff v w hw r) e.symm.toLinearEquiv
    (fun g x => LinearMap.congr_fun (e.symm.isIntertwining' g) x)
    (mem_standardDoubleCoset_iff _ (splitGeneralLinearEquiv_mem_sphericalSubgroup_iff v w hw r)
      (splitGeneralLinearEquiv_standardDiagonal_mem v w hw r))
    (measurePreserving_splitGeneralLinearEquiv v w hw r)
    (residueCardinality_eq_of_bijective v w hw) s hs

include hw in
/-- The same conclusion with the spectrum raised to the residue degree of `w`, which is one. -/
theorem hasSphericalHeckeSpectrum_power_of_completionPlaceAbove_equiv {r : ℕ}
    (A : LocalRealization L (r + 1) w.1) (B : LocalRealization K (r + 1) v)
    (e : (completionPlaceAboveRepresentation v w A.representation).Equiv B.representation)
    (s : Eigenvalues (r + 1)) (hs : B.HasSphericalHeckeSpectrum s) :
    A.HasSphericalHeckeSpectrum (s.power (w.1.asIdeal.inertiaDeg (𝓞 K))) := by
  rw [inertiaDeg_eq_one_of_bijective v w hw, Eigenvalues.power_one]
  exact hasSphericalHeckeSpectrum_of_completionPlaceAbove_equiv v w hw A B e s hs

end Split

/-- **Spherical spectra along the completed embedding at a degree-one place.** For number
fields `K`, `L` with `L` a `K`-algebra, a finite place `v` of `K` and a place `w` of `L` above
`v` whose completed embedding `K_v → L_w` is bijective, local realizations `A` of `GL_{r+1}`
over `L` at `w` and `B` over `K` at `v` such that the pullback of `A` to `GL_{r+1}(K_v)` along
the completed embedding is isomorphic to `B`: every spherical Hecke spectrum of `B` is a
spherical Hecke spectrum of `A`. -/
def SplitPlaceSphericalTransportStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : FinitePlace K) (w : FinitePlacesAbove L v),
    Function.Bijective (FiniteExtension.completionMap v w.1) →
    ∀ (r : ℕ) (A : LocalRealization L (r + 1) w.1) (B : LocalRealization K (r + 1) v),
      Nonempty ((completionPlaceAboveRepresentation v w A.representation).Equiv
        B.representation) →
      ∀ s : Eigenvalues (r + 1), B.HasSphericalHeckeSpectrum s → A.HasSphericalHeckeSpectrum s

/-- Proof of `SplitPlaceSphericalTransportStatement`. -/
theorem splitPlaceSphericalTransport : SplitPlaceSphericalTransportStatement.{u} := by
  intro K L _ _ _ _ _ v w hw r A B he s hs
  obtain ⟨e⟩ := he
  exact hasSphericalHeckeSpectrum_of_completionPlaceAbove_equiv v w hw A B e s hs

end Langlands.TraceFormula.SplitSphericalTransport
