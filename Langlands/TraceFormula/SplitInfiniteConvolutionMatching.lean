import Langlands.TraceFormula.UnramifiedInfiniteSmoothTransport
import Langlands.TraceFormula.InfiniteWeilFactorSmoothing

/-! # Ordered smooth convolution matching arbitrary upper factors at infinity -/

noncomputable section

open MeasureTheory
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Hecke
open Langlands.Archimedean
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator NumberField.LiesOver

namespace Langlands.TraceFormula

universe u v

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → a.Completion))
  infer_instance

private local instance {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n a.Completion) := by
  let : SecondCountableTopology a.Completion := infiniteCompletion_secondCountableTopology F a
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) a.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → a.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) a.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

private theorem smooth_convolution_comp
    {M : Type v} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    [LocallyCompactSpace Mˣ] [MeasurableSpace Mˣ] [BorelSpace Mˣ]
    {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D] (e : Mˣ ≃ₜ* D)
    (m : Measure D) [m.IsHaarMeasure] (b c : C_c(D, ℂ))
    (hb : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (b ∘ e))
    (hc : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (c ∘ e)) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (convolutionIntegral m b c ∘ e) := by
  let m' := m.map e.symm
  let : m'.IsHaarMeasure := e.symm.isHaarMeasure_map m
  have hm : m'.map e = m := MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv
  let b' : smoothCompactKernels M Mˣ :=
    ⟨b ∘ e, hb, b.hasCompactSupport.comp_homeomorph e.toHomeomorph⟩
  let c' : smoothCompactKernels M Mˣ :=
    ⟨c ∘ e, hc, c.hasCompactSupport.comp_homeomorph e.toHomeomorph⟩
  apply (gardingKernelConvolution m' b' c').property.1.congr
  intro x
  change convolutionIntegral m b c (e x) = convolutionIntegral m' (b ∘ e) (c ∘ e) x
  rw [convolutionIntegral_comp_continuousMulEquiv e, hm]

section SmoothOrder

variable {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ)

local notation "D" => GeneralLinear n a.Completion

/-- Convolving two compact smooth local tests on an infinite completion preserves
smoothness in its real or complex chart. -/
theorem isSmoothInfiniteLocalTest_convolution (m : Measure D) [m.IsHaarMeasure]
    (b c : C_c(D, ℂ)) (hb : IsSmoothInfiniteLocalTest a b) (hc : IsSmoothInfiniteLocalTest a c) :
    IsSmoothInfiniteLocalTest a (convolutionIntegral m b c) := by
  constructor
  · intro ha
    let e := generalLinearRingEquiv (n := n) (ringEquivRealOfIsReal ha).symm
      (isometryEquivRealOfIsReal ha).symm.continuous (isometryEquivRealOfIsReal ha).continuous
    exact smooth_convolution_comp e m b c (hb.1 ha) (hc.1 ha)
  · intro ha
    let e := generalLinearRingEquiv (n := n) (ringEquivComplexOfIsComplex ha).symm
      (isometryEquivComplexOfIsComplex ha).symm.continuous
      (isometryEquivComplexOfIsComplex ha).continuous
    exact smooth_convolution_comp e m b c (hb.2 ha) (hc.2 ha)

private def orderedInfiniteConvolution (m : Measure D) [m.IsHaarMeasure] {k : ℕ}
    (b : Fin (k + 1) → C_c(D, ℂ)) : C_c(D, ℂ) :=
  let f := splitFiberConvolution m (fun i => b i)
  let h := splitFiberConvolution_continuous_hasCompactSupport m (fun i => b i)
    (fun i => (b i).continuous) (fun i => (b i).hasCompactSupport)
  ⟨⟨f, h.1⟩, h.2⟩

private theorem orderedInfiniteConvolution_succ (m : Measure D) [m.IsHaarMeasure] {k : ℕ}
    (b : Fin (k + 2) → C_c(D, ℂ)) :
    (orderedInfiniteConvolution a n m b : D → ℂ) =
      convolutionIntegral m (b 0) (orderedInfiniteConvolution a n m (Fin.tail b)) := by
  funext x
  exact splitFiberConvolution_succ m (fun i => b i) (fun i => (b i).continuous)
    (fun i => (b i).hasCompactSupport) x

private theorem smooth_orderedInfiniteConvolution (m : Measure D) [m.IsHaarMeasure] {k : ℕ}
    (b : Fin (k + 1) → C_c(D, ℂ)) (hb : ∀ i, IsSmoothInfiniteLocalTest a (b i)) :
    IsSmoothInfiniteLocalTest a (orderedInfiniteConvolution a n m b) := by
  induction k with
  | zero =>
    have he : (orderedInfiniteConvolution a n m b : D → ℂ) = b 0 :=
      funext fun x => splitFiberConvolution_zero m (fun i => b i) x
    exact he ▸ hb 0
  | succ k ih =>
    rw [orderedInfiniteConvolution_succ]
    exact isSmoothInfiniteLocalTest_convolution a n m _ _ (hb 0) (ih (Fin.tail b) fun i => hb i.succ)

end SmoothOrder

private theorem smooth_coordinateRingHom (n : ℕ) {R : Type*} [NormedCommRing R] [CompleteSpace R]
    [NormedAlgebra ℝ R] (e : R →+* R) (he : Continuous e) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) R) 𝓘(ℝ, Matrix (Fin n) (Fin n) R) ∞
      (Matrix.GeneralLinearGroup.map e : GL (Fin n) R → GL (Fin n) R) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let f : Matrix (Fin n) (Fin n) R →L[ℝ] Matrix (Fin n) (Fin n) R :=
    e.mapMatrix.toAddMonoidHom.toRealLinearMap
      (continuous_matrix fun i j => he.comp (continuous_apply_apply i j))
  exact f.contDiff.contMDiff.comp Units.contMDiff_val

private theorem smooth_from_upper {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : InfinitePlace K) (b : InfinitePlace L) [b.LiesOver a] (hb : b.IsUnramified K) (n : ℕ)
    (f : GeneralLinear n b.Completion → ℂ) (hf : IsSmoothInfiniteLocalTest b f) :
    IsSmoothInfiniteLocalTest a (f ∘ infiniteUnramifiedGL a b hb n) := by
  let e := infiniteUnramifiedCompletionEquiv a b hb
  have he : Continuous e := by
    change Continuous (NumberField.LiesOver.completionMap a b)
    unfold NumberField.LiesOver.completionMap
    exact ((isometryEquivCompletion b).symm.isometry.comp
      ((UniformSpace.Completion.isometry_mapRingHom (LiesOver.isometry_algebraMap b a)).comp
        (isometryEquivCompletion a).isometry)).continuous
  constructor
  · intro har
    have hbr := IsUnramified.liesOver_isReal_over b a hb har
    let p := ringEquivRealOfIsReal har
    let q := ringEquivRealOfIsReal hbr
    let t := q.toRingHom.comp (e.toRingHom.comp p.symm.toRingHom)
    have ht : Continuous t := (isometryEquivRealOfIsReal hbr).continuous.comp
      (he.comp (isometryEquivRealOfIsReal har).symm.continuous)
    apply ((hf.1 hbr).comp (smooth_coordinateRingHom n t ht)).congr
    intro x
    apply congrArg f
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (q.symm_apply_apply (e (p.symm (x.val i j)))).symm
  · intro hac
    have hbc : b.IsComplex := not_isReal_iff_isComplex.mp
      (fun hbr => (not_isReal_iff_isComplex.mpr hac) (LiesOver.isReal_of_isReal_over b hbr))
    let p := ringEquivComplexOfIsComplex hac
    let q := ringEquivComplexOfIsComplex hbc
    let t := q.toRingHom.comp (e.toRingHom.comp p.symm.toRingHom)
    have ht : Continuous t := (isometryEquivComplexOfIsComplex hbc).continuous.comp
      (he.comp (isometryEquivComplexOfIsComplex hac).symm.continuous)
    apply ((hf.2 hbc).comp (smooth_coordinateRingHom n t ht)).congr
    intro x
    apply congrArg f
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (q.symm_apply_apply (e (p.symm (x.val i j)))).symm

private theorem select_coordinate {R : Type u} [Field R] {I : Type*} [Fintype I]
    (f : (I → R) →ₐ[R] R) : ∃ i, ∀ x, f x = x i := by
  classical
  have hs : (∑ i : I, Pi.single i (1 : R)) = 1 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  obtain ⟨i, hi⟩ : ∃ i : I, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have h' := congrArg f hs
    rw [map_sum, map_one, Finset.sum_eq_zero (fun j _ => h j)] at h'
    exact zero_ne_one h'
  refine ⟨i, fun x => ?_⟩
  let p : I → R := Pi.single i 1
  have h (x : I → R) : p * x = algebraMap R (I → R) (x i) * p := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [p]
    · simp [p, Pi.single_eq_of_ne hj]
  have h' := congrArg f (h x)
  rw [map_mul, map_mul, f.commutes, Algebra.algebraMap_self_apply, mul_comm (x i)] at h'
  exact mul_left_cancel₀ hi h'

private theorem reindex_coordinates {R : Type u} [Field R] {I J : Type*}
    [Fintype I] [Fintype J] (c : (I → R) ≃ₐ[R] (J → R)) :
    ∃ p : J ≃ I, ∀ x j, c x j = x (p j) := by
  classical
  choose p hp using fun j : J => select_coordinate ((Pi.evalAlgHom R (fun _ : J => R) j).comp c.toAlgHom)
  choose q hq using fun i : I => select_coordinate ((Pi.evalAlgHom R (fun _ : I => R) i).comp c.symm.toAlgHom)
  change ∀ j x, c x j = x (p j) at hp
  change ∀ i y, c.symm y i = y (q i) at hq
  have hqp (j : J) : q (p j) = j := by
    by_contra hn
    have h := congrFun (c.apply_symm_apply (Pi.single j 1)) j
    rw [hp, hq] at h
    exact zero_ne_one (by simpa only [Pi.single_eq_of_ne hn, Pi.single_eq_same] using h)
  have hpq (i : I) : p (q i) = i := by
    by_contra hn
    have h := congrFun (c.symm_apply_apply (Pi.single i 1)) i
    rw [hq, hp] at h
    exact zero_ne_one (by simpa only [Pi.single_eq_of_ne hn, Pi.single_eq_same] using h)
  exact ⟨⟨p, q, hqp, hpq⟩, fun x j => hp j x⟩

section Matching

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsUnramifiedAtInfinitePlaces K L]
  (a : InfinitePlace K) (n k : ℕ) (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "F∞" => a.Completion
set_option hygiene false in
local notation "E∞" => LocalBaseChangeAlgebra K L (.inl a)
set_option hygiene false in
local notation "Q" => InfinitePlacesAbove L a

private local instance splitConvolutionAlgebra : Algebra F∞ E∞ :=
  LocalBaseChangeAlgebra.algebra K L (.inl a)
private local instance splitConvolutionBaseField : Field (placeCompletion K (.inl a)) :=
  inferInstanceAs (Field F∞)
private local instance splitConvolutionBaseDivisionRing :
    IsTopologicalDivisionRing (placeCompletion K (.inl a)) :=
  inferInstanceAs (IsTopologicalDivisionRing F∞)

variable (mF : Measure (GeneralLinear n F∞)) [mF.IsHaarMeasure]

/-- Any pure smooth tensor on the actual upper completions has a matching smooth
single convolution on the lower completion when the cyclic degree is at least two. -/
def SplitInfiniteConvolutionMatchingStatement : Prop :=
  have := ‹IsUnramifiedAtInfinitePlaces K L›;
  have := ‹mF.IsHaarMeasure›;
  IsCyclicAlgebra σ (k + 2) →
    ∀ (b : ∀ q : Q, C_c(GeneralLinear n q.1.Completion, ℂ)),
    (∀ q, IsSmoothInfiniteLocalTest q.1 (b q)) →
    ∃ (mE : Measure (GeneralLinear n E∞)), mE.IsHaarMeasure ∧
    ∃ f f₁ f₂ : C_c(GeneralLinear n F∞, ℂ),
      IsSmoothInfiniteLocalTest a f ∧ IsSmoothInfiniteLocalTest a f₁ ∧
      IsSmoothInfiniteLocalTest a f₂ ∧ convolutionIntegral mF f₁ f₂ = f ∧
      AreConcordant (localGalois K L σ (.inl a)) (k + 2) mF mE
        (fun x => ∏ q : Q, b q (infiniteWeilMatrixCoordinates K L a n x q)) f

theorem splitInfiniteConvolutionMatching : SplitInfiniteConvolutionMatchingStatement K L a n k σ mF := by
  intro hσ b hb
  obtain ⟨s₀, hshift₀⟩ := unramifiedInfiniteCyclicSplit K L σ (k + 2) hσ a
  let s : E∞ ≃ₐ[F∞] (Fin (k + 2) → F∞) := s₀
  have hshift (x : E∞) : s (localGalois K L σ (.inl a) x) =
      fun i => s x (finRotate (k + 2) i) := hshift₀ x
  let hRam (q : Q) := NumberField.InfinitePlace.isUnramified K q.1
  let e (q : Q) := infiniteUnramifiedCompletionEquiv a q.1 (hRam q)
  let eGL (q : Q) := infiniteUnramifiedGL a q.1 (hRam q) n
  let t : E∞ ≃ₐ[F∞] (Q → F∞) :=
    (infiniteTensorEquiv (L := L) a).trans (AlgEquiv.piCongrRight (fun q : Q => (e q).symm))
  obtain ⟨p, hp⟩ := reindex_coordinates (s.symm.trans t)
  have ht (x : E∞) (q : Q) : t x q = s x (p q) := by
    have h := hp (s x) q
    change t (s.symm (s x)) q = s x (p q) at h
    rwa [s.symm_apply_apply] at h
  let b' (q : Q) : C_c(GeneralLinear n F∞, ℂ) :=
    ⟨⟨b q ∘ eGL q, (b q).continuous.comp (eGL q).continuous⟩,
      (b q).hasCompactSupport.comp_homeomorph (eGL q).toHomeomorph⟩
  let ψ (i : Fin (k + 2)) := b' (p.symm i)
  have hψ (i : Fin (k + 2)) : IsSmoothInfiniteLocalTest a (ψ i) :=
    smooth_from_upper a (p.symm i).1 (hRam (p.symm i)) n _ (hb (p.symm i))
  let ρ := generalLinearRingEquiv (n := n) s.toRingEquiv
    (IsModuleTopology.continuous_of_linearMap s.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap s.symm.toLinearMap)
  let split := splitGLCoordinates F∞ n (k + 2)
  let mS : Measure (GeneralLinear n (Fin (k + 2) → F∞)) := splitContinuousHaar (m := k + 1) mF
  let : mS.IsHaarMeasure := splitContinuousHaar_isHaar mF
  let mE := mS.map ρ.symm
  have hE : mE.IsHaarMeasure := ρ.symm.isHaarMeasure_map mS
  have hmap : mE.map ρ = mS := MeasurableEquiv.map_map_symm ρ.toHomeomorph.toMeasurableEquiv
  let f := orderedInfiniteConvolution a n mF ψ
  let f₂ := orderedInfiniteConvolution a n mF (Fin.tail ψ)
  refine ⟨mE, hE, f, ψ 0, f₂, smooth_orderedInfiniteConvolution a n mF ψ hψ, hψ 0,
    smooth_orderedInfiniteConvolution a n mF (Fin.tail ψ) (fun i => hψ i.succ),
    (orderedInfiniteConvolution_succ a n mF ψ).symm, ?_⟩
  let φS : GeneralLinear n (Fin (k + 2) → F∞) → ℂ := fun x => ∏ i, ψ i (split x i)
  have hcoord (x : GeneralLinear n E∞) (q : Q) :
      infiniteWeilMatrixCoordinates K L a n x q = eGL q (split (ρ x) (p q)) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply (e q).symm.injective
    change t (x i j) q = (e q).symm (e q (s (x i j) (p q)))
    rw [AlgEquiv.symm_apply_apply, ht]
  have htest : (fun x => ∏ q : Q, b q (infiniteWeilMatrixCoordinates K L a n x q)) = φS ∘ ρ := by
    funext x
    change (∏ q : Q, b q (infiniteWeilMatrixCoordinates K L a n x q)) = ∏ i, ψ i (split (ρ x) i)
    apply Fintype.prod_equiv p
    intro q
    rw [hcoord]
    change b q (eGL q (split (ρ x) (p q))) = b' (p.symm (p q)) (split (ρ x) (p q))
    rw [p.symm_apply_apply]
    rfl
  rw [htest]
  have hMatch := (splitContinuousMatching F∞ n (k + 1) mF (fun i => ψ i)
    (fun i => (ψ i).continuous) (fun i => (ψ i).hasCompactSupport)).2.2.2
  have hMatch' : AreConcordant (splitCyclicShift F∞ (k + 2)) (k + 2)
      (Measure.map (generalLinearRingEquiv (n := n) (RingEquiv.refl F∞) continuous_id continuous_id) mF)
      (Measure.map ρ mE) φS f := by
    rw [hmap, show Measure.map
      (generalLinearRingEquiv (n := n) (RingEquiv.refl F∞) continuous_id continuous_id) mF =
      mF from Measure.map_id]
    exact hMatch
  exact areConcordant_pullback_ringEquiv (F := F∞) (E := E∞) (σ := localGalois K L σ (.inl a))
    (RingEquiv.refl F∞) s.toRingEquiv continuous_id continuous_id
    (IsModuleTopology.continuous_of_linearMap s.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap s.symm.toLinearMap)
    (fun x => s.commutes x) hshift
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F∞ E∞))
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F∞ (Fin (k + 2) → F∞)))
    mF mE φS f hMatch'

end Matching

end Langlands.TraceFormula
