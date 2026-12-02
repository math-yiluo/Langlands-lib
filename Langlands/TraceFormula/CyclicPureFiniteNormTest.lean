import Langlands.TraceFormula.RegularMatchedFiniteTensor
import Langlands.BaseChange.CyclicProductConcordance
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.RegularNormTraceNonvanishing
import Langlands.Representation.Hecke.NormalizedIndicator

/-! # Pure finite norm tests detected by an ordinary character -/

noncomputable section

universe u uV

open MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Hecke
open Langlands.GeneralLinear
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- An algebra equivalence between products of fields permutes the factors and acts on
 each factor by a field isomorphism over the base field. -/
private theorem exists_productFieldCoordinates {F A : Type*} [Field F] [Field A] [Algebra F A]
    {I J : Type*} [Fintype I] [Fintype J] {B : J → Type*} [∀ j, Field (B j)]
    [∀ j, Algebra F (B j)] (g : (I → A) ≃ₐ[F] (∀ j, B j)) :
    ∃ (i : J ≃ I) (e : ∀ j, A ≃ₐ[F] B j), ∀ (x : I → A) j, g x j = e j (x (i j)) := by
  classical
  let δ (i : I) : I → A := Pi.single i 1
  have hsum : (∑ i, δ i) = 1 := by
    funext i
    simp [δ, Finset.sum_apply, Pi.single_apply]
  have hid (i : I) : δ i * δ i = δ i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ]
    · simp [δ, Pi.single_eq_of_ne h]
  have hδx (i : I) (x : I → A) : δ i * x = δ i * Function.const I (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ]
    · simp [δ, Pi.single_eq_of_ne h]
  have hex (j : J) : ∃ i, g (δ i) j ≠ 0 := by
    by_contra! h
    have he := congrArg (fun y => y j) (congrArg g hsum)
    simp only [map_sum, Finset.sum_apply, h, Finset.sum_const_zero, map_one, Pi.one_apply] at he
    exact zero_ne_one he
  choose t ht using hex
  have hone (j : J) : g (δ (t j)) j = 1 := by
    have h := congrArg (fun y => y j) (map_mul g (δ (t j)) (δ (t j)))
    simp only [hid, Pi.mul_apply] at h
    exact (mul_left_cancel₀ (ht j) (by rw [← h, mul_one])).symm
  let φ (j : J) : A →ₐ[F] B j :=
    (Pi.evalAlgHom F B j).comp (g.toAlgHom.comp (Pi.constAlgHom F I A))
  have hform (j : J) (x : I → A) : g x j = φ j (x (t j)) := by
    have h := congrArg (fun y => y j) (congrArg g (hδx (t j) x))
    change g x j = g (Function.const I (x (t j))) j
    simpa only [map_mul, Pi.mul_apply, hone, one_mul] using h
  have hφ (j : J) : Function.Surjective (φ j) := by
    intro b
    obtain ⟨x, hx⟩ := g.surjective (Pi.single j b)
    exact ⟨x (t j), (hform j x).symm.trans (by rw [hx, Pi.single_eq_same])⟩
  have hinj : Function.Injective t := by
    intro j j' hjj'
    by_contra hne
    let x := g.symm (Pi.single j 1)
    have h1 : g x j = 1 := by simp [x]
    have h0 : g x j' = 0 := by simp [x, Pi.single_eq_of_ne' hne]
    rw [hform] at h1 h0
    rw [← hjj'] at h0
    have h1' : x (t j) = 1 := (φ j).injective (h1.trans (map_one (φ j)).symm)
    have h0' : x (t j) = 0 := (φ j').injective (h0.trans (map_zero (φ j')).symm)
    exact one_ne_zero (h1'.symm.trans h0')
  have hsurj : Function.Surjective t := by
    intro i
    by_contra! h
    have hzero : g (δ i) = 0 := by
      funext j
      rw [hform, Pi.zero_apply]
      simp [δ, Pi.single_eq_of_ne (h j)]
    have : δ i = 0 := g.injective (by rw [hzero, map_zero])
    have hi := congrFun this i
    simp [δ] at hi
  exact ⟨Equiv.ofBijective t ⟨hinj, hsurj⟩,
    fun j => AlgEquiv.ofBijective (φ j) ⟨(φ j).injective, hφ j⟩, fun x j => hform j x⟩

private theorem piTensor_unitPadding {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {m : ℕ} (μ : Measure G) [μ.IsHaarMeasure]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (φ : SchwartzBruhat G) :
    (SchwartzBruhat.piTensor (Fin.lastCases φ (fun _ : Fin m =>
      (HeckeAlgebra.normalizedIndicator μ J hJ : SchwartzBruhat G))) : (Fin (m + 1) → G) → ℂ) =
      splitUnitTensor μ (J : Set G) φ := by
  classical
  funext x
  rw [SchwartzBruhat.piTensor_apply, Fin.prod_univ_castSucc, splitUnitTensor]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, HeckeAlgebra.normalizedIndicator_apply]
  by_cases hx : Fin.init x ∈ Set.pi Set.univ (fun _ : Fin m => (J : Set G))
  · have hj (i : Fin m) : x i.castSucc ∈ J := hx i (Set.mem_univ _)
    simp only [Set.indicator_of_mem (hj _), mul_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Set.indicator_of_mem hx, Complex.ofReal_pow, Complex.ofReal_inv,
      measureReal_def]
  · have hh : ∃ i : Fin m, x i.castSucc ∉ J := by
      by_contra! h
      exact hx (fun i _ => h i)
    obtain ⟨i, hi⟩ := hh
    rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
    have hp : (∏ j : Fin m, (↑(μ.real (J : Set G)) : ℂ)⁻¹ *
        (J : Set G).indicator (fun _ => (1 : ℂ)) (x j.castSucc)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Set.indicator_of_notMem hi, mul_zero])
    rw [hp, zero_mul]

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (v : FinitePlace K)

local notation "Fv" => v.adicCompletion K
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Q" => FinitePlacesAbove L v
local notation "GF" => GeneralLinear n Fv
local notation "GE" => GeneralLinear n Ev

private local instance : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (σ : L ≃ₐ[K] L) (l : ℕ)
local notation "σv" => (localGalois K L σ (Sum.inr v) : Ev ≃ₐ[Fv] Ev)

/-- A regularly supported ordinary test with zero orbital integrals at the non-norms
has a concordant upper test that is a pure tensor over the actual places above `v`. -/
theorem exists_pureFiniteTest_of_regular (hσ : IsCyclicAlgebra σ l)
    (μF : Measure GF) [μF.IsHaarMeasure] (μE : Measure GE) [μE.IsHaarMeasure]
    (f : SchwartzBruhat GF) (hf : IsRegularSupported f) (hn : VanishesOffNorms (F := Fv) σv l μF f) :
    ∃ a : ∀ q : Q, SchwartzBruhat (FiniteLocalGL L n q.1),
      AreConcordant (F := Fv) σv l μF μE (finiteWeilProductTest K L n v a) f := by
  classical
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  have hσv : IsCyclicAlgebra (F := Fv) σv l := isCyclicAlgebra_localGalois K L σ l (.inr v) hσ
  obtain ⟨A, _, _, m, d, τ, c, hl, hτ, hshift, hwrap⟩ := exists_cyclicAlgebraFieldCoordinates hσv
  let : TopologicalSpace A := moduleTopology Fv A
  let : IsModuleTopology Fv A := ⟨rfl⟩
  let : Module.Finite Fv A := hτ.1
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing Fv A
  let : T2Space Fv := LocalFieldTopology.t2Space Fv
  let : SecondCountableTopology Fv := LocalFieldTopology.secondCountableTopology Fv
  let : TotallyDisconnectedSpace Fv := LocalFieldTopology.totallyDisconnectedSpace Fv
  have htop : Langlands.Topology.IsLocallyProfinite (GeneralLinear n A) :=
    generalLinear_isLocallyProfinite_of_finiteAlgebra (F := Fv) (E := A) n
  let : T2Space (GeneralLinear n A) := htop.t2Space
  let : LocallyCompactSpace (GeneralLinear n A) := htop.locallyCompactSpace
  let : TotallyDisconnectedSpace (GeneralLinear n A) := htop.totallyDisconnectedSpace
  let : SecondCountableTopology (GeneralLinear n A) :=
    generalLinear_secondCountable_of_finiteAlgebra (F := Fv) (E := A) n
  have hc : Continuous c := IsModuleTopology.continuous_of_linearMap c.toLinearMap
  have hc' : Continuous c.symm := IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap
  let κ := cyclicProductGLCoordinates (n := n) c hc hc'
  obtain ⟨μ, hμ, hκ⟩ := exists_isHaarMeasure_measurePreserving_pi κ μE
  let : μ.IsHaarMeasure := hμ
  have hpow : σv ^ ((m + 1) * d) = 1 := hl ▸ hσv.pow_eq_one
  have hn' : VanishesOffNorms τ d μF f :=
    (vanishesOffNorms_cyclicProduct_iff c hc hc' hshift hwrap hpow μF f).mp (hl ▸ hn)
  obtain ⟨φ, -, hφ⟩ := (regularTransfer Fv A τ d n hτ μF μ).2 f hf hn'
  obtain ⟨J, -, hJ, hJφ⟩ := TestFunction.commonCompactOpenBiInvariance (GeneralLinear n A) {φ} ⊤
  let ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear n A) :=
    Fin.lastCases φ (fun _ => HeckeAlgebra.normalizedIndicator μ J hJ)
  let Φ := SchwartzBruhat.piTensor ψ
  have hΦ : splitFiberIntegral μ Φ = φ := by
    rw [show (Φ : (Fin (m + 1) → GeneralLinear n A) → ℂ) = _ from piTensor_unitPadding μ J hJ φ]
    exact splitFiberIntegral_splitUnitTensor μ J.toSubgroup J.isOpen.measurableSet
      (J.isOpen.measure_ne_zero μ ⟨1, J.one_mem⟩) hJ.measure_lt_top.ne φ
      (fun k hk x => (hJφ φ (Finset.mem_singleton_self φ)).1 ⟨k, hk⟩ x)
  have hmatch : AreConcordant (F := Fv) σv l μF μE (fun x => Φ (κ x)) f := by
    rw [hl]
    apply areConcordant_cyclicProduct_of_splitFiberIntegral c hc hc' hshift hwrap hpow hτ
      μF μ μE hκ Φ Φ.continuous Φ.hasCompactSupport
    rw [hΦ]
    exact hφ
  let b : Ev ≃ₐ[Fv] ∀ q : Q, q.1.adicCompletion L :=
    AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  obtain ⟨idx, e, he⟩ := exists_productFieldCoordinates (c.symm.trans b)
  have hcoord (x : Ev) (q : Q) : b x q = e q (c x (idx q)) := by
    simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] using he (c x) q
  let eGL (q : Q) : GeneralLinear n A ≃ₜ* FiniteLocalGL L n q.1 := by
    have := q.2
    let : NontriviallyNormedField Fv := AdelicSpaceLocalFields.normedField (𝓞 K) K v
    let : FiniteDimensional Fv (q.1.adicCompletion L) := FiniteExtension.local_finite v q.1
    let : ContinuousSMul Fv (q.1.adicCompletion L) :=
      continuousSMul_of_algebraMap _ _ (FiniteExtension.continuous_completionMap v q.1)
    let : IsModuleTopology Fv (q.1.adicCompletion L) := isModuleTopologyOfFiniteDimensional
    exact generalLinearRingEquiv (n := n) (e q).toRingEquiv
      (IsModuleTopology.continuous_of_linearMap (e q).toLinearMap)
      (IsModuleTopology.continuous_of_linearMap (e q).symm.toLinearMap)
  have hGL (x : GE) (q : Q) : finiteTensorGLCoordinates K L v n x q = eGL q (κ x (idx q)) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change b (x i j) q = e q ((κ x (idx q)) i j)
    rw [cyclicProductGLCoordinates_apply_apply]
    exact hcoord _ q
  let a (q : Q) : SchwartzBruhat (FiniteLocalGL L n q.1) :=
    TestFunction.pullback (eGL q).symm.toHomeomorph (ψ (idx q))
  have heq : (finiteWeilProductTest K L n v a : GE → ℂ) = fun x => Φ (κ x) := by
    funext x
    change (∏ q : Q, a q (finiteTensorGLCoordinates K L v n x q)) = ∏ i, ψ i (κ x i)
    refine Fintype.prod_equiv idx _ _ fun q => ?_
    rw [hGL]
    exact congrArg (ψ (idx q)) ((eGL q).symm_apply_apply _)
  exact ⟨a, heq ▸ hmatch⟩

section Character

private local instance : ValuativeRel Fv := FiniteCompletion.valuativeRel v
private local instance : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
private local instance : T2Space GF := LocalFieldTopology.generalLinear_t2Space Fv n
private local instance : LocallyCompactSpace GF := LocalFieldTopology.generalLinear_locallyCompactSpace Fv n
private local instance : TotallyDisconnectedSpace GF :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv n

/-- At every finite place of a cyclic extension, an irreducible admissible lower
representation has nonzero trace on a regularly supported norm-determinant test whose
concordant upper test is a pure tensor over the places above that place. -/
def CyclicPureFiniteNormTestStatement : Prop :=
  IsCyclicAlgebra σ l → 0 < n →
  ∀ (μF : Measure GF) [μF.IsHaarMeasure] (μE : Measure GE) [μE.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ GF V)
    (hπ : IsAdmissible π), π.IsIrreducible →
    ∃ (f : SchwartzBruhat GF) (a : ∀ q : Q, SchwartzBruhat (FiniteLocalGL L n q.1)),
      IsRegularSupported f ∧
      AreConcordant (F := Fv) σv l μF μE (finiteWeilProductTest K L n v a) f ∧
      (∀ g, f g ≠ 0 → GeneralLinear.determinant g ∈ (Units.map (Algebra.norm Fv : Ev →* Fv)).range) ∧
      Character.distribution μF π hπ f ≠ 0

theorem cyclicPureFiniteNormTest : CyclicPureFiniteNormTestStatement.{u, uV} K L n v σ l := by
  intro hσ hn μF _ μE _ V _ _ π hπ hirr
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  have hσv : IsCyclicAlgebra (F := Fv) σv l := isCyclicAlgebra_localGalois K L σ l (.inr v) hσ
  obtain ⟨f, hf, hfn, hdet, htr⟩ :=
    regularNormTraceNonvanishing Fv Ev σv l n hσv hn π hπ hirr μF
  obtain ⟨a, ha⟩ := exists_pureFiniteTest_of_regular K L n v σ l hσ μF μE f hf hfn
  exact ⟨f, a, hf, ha, hdet, htr⟩

end Character
end Langlands.TraceFormula
