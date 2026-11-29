import Langlands.TraceFormula.ArchimedeanTensorSmooth
import Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit
import Langlands.BaseChange.ConcordanceRingEquiv
import Mathlib.Topology.Instances.RealVectorSpace

/-! # Smooth transport between unramified infinite completions -/

noncomputable section

universe u v

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.BaseChange
open scoped ContDiff Manifold Matrix.Norms.Operator NumberField.LiesOver

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  (a : NumberField.InfinitePlace K) (b : NumberField.InfinitePlace L) [b.LiesOver a]
  (hb : b.IsUnramified K) (n : ℕ)

private theorem isometry_infiniteUnramifiedCompletionEquiv :
    Isometry (infiniteUnramifiedCompletionEquiv a b hb) := by
  change Isometry (NumberField.LiesOver.completionMap a b)
  unfold NumberField.LiesOver.completionMap
  exact (isometryEquivCompletion b).symm.isometry.comp
    ((UniformSpace.Completion.isometry_mapRingHom (LiesOver.isometry_algebraMap b a)).comp
      (isometryEquivCompletion a).isometry)

/-- The canonical algebra equivalence at an unramified infinite completion gives a
homeomorphism of the matrix groups. -/
def infiniteUnramifiedGL : GL (Fin n) a.Completion ≃ₜ* GL (Fin n) b.Completion :=
  let e := infiniteUnramifiedCompletionEquiv a b hb
  let i : a.Completion ≃ᵢ b.Completion := ⟨e.toEquiv, isometry_infiniteUnramifiedCompletionEquiv a b hb⟩
  generalLinearRingEquiv e.toRingEquiv i.continuous i.symm.continuous

private theorem contMDiff_generalLinearRingHom {R : Type*} [NormedCommRing R] [CompleteSpace R]
    [NormedAlgebra ℝ R] (e : R →+* R) (he : Continuous e) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) R) 𝓘(ℝ, Matrix (Fin n) (Fin n) R) ∞
      (Matrix.GeneralLinearGroup.map e : GL (Fin n) R → GL (Fin n) R) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let f : Matrix (Fin n) (Fin n) R →L[ℝ] Matrix (Fin n) (Fin n) R :=
    e.mapMatrix.toAddMonoidHom.toRealLinearMap
      (continuous_matrix fun i j => he.comp (continuous_apply_apply i j))
  exact f.contDiff.contMDiff.comp Units.contMDiff_val

/-- Pulling a test from the base completion to the upper completion by the
inverse of the canonical equivalence preserves real smoothness. -/
theorem isSmoothInfiniteLocalTest_unramified
    {f : GL (Fin n) a.Completion → ℂ} (hf : IsSmoothInfiniteLocalTest a f) :
    IsSmoothInfiniteLocalTest b (f ∘ (infiniteUnramifiedGL a b hb n).symm) := by
  let e := infiniteUnramifiedCompletionEquiv a b hb
  have he : Continuous e.symm := by
    let i : a.Completion ≃ᵢ b.Completion := ⟨e.toEquiv, isometry_infiniteUnramifiedCompletionEquiv a b hb⟩
    exact i.symm.continuous
  constructor
  · intro hbr
    have har : a.IsReal := LiesOver.isReal_of_isReal_over b hbr
    let r := ringEquivRealOfIsReal har
    let s := ringEquivRealOfIsReal hbr
    let g := r.toRingHom.comp (e.symm.toRingHom.comp s.symm.toRingHom)
    have hg : Continuous g := (isometryEquivRealOfIsReal har).continuous.comp
      (he.comp (isometryEquivRealOfIsReal hbr).symm.continuous)
    apply ((hf.1 har).comp (contMDiff_generalLinearRingHom n g hg)).congr
    intro x
    apply congrArg f
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (r.symm_apply_apply (e.symm (s.symm (x.val i j)))).symm
  · intro hbc
    have hac : a.IsComplex := not_isReal_iff_isComplex.mp
      (fun har => (not_isComplex_iff_isReal.mpr (IsUnramified.liesOver_isReal_over b a hb har)) hbc)
    let r := ringEquivComplexOfIsComplex hac
    let s := ringEquivComplexOfIsComplex hbc
    let g := r.toRingHom.comp (e.symm.toRingHom.comp s.symm.toRingHom)
    have hg : Continuous g := (isometryEquivComplexOfIsComplex hac).continuous.comp
      (he.comp (isometryEquivComplexOfIsComplex hbc).symm.continuous)
    apply ((hf.2 hac).comp (contMDiff_generalLinearRingHom n g hg)).congr
    intro x
    apply congrArg f
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (r.symm_apply_apply (e.symm (s.symm (x.val i j)))).symm

/-- Unramified completion transport preserves the smoothness of local tests on
the actual matrix groups. -/
def UnramifiedInfiniteSmoothTransportStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (a : NumberField.InfinitePlace K) (b : NumberField.InfinitePlace L) [b.LiesOver a]
    (hb : b.IsUnramified K) (n : ℕ) (f : GL (Fin n) a.Completion → ℂ),
    IsSmoothInfiniteLocalTest a f →
    IsSmoothInfiniteLocalTest b (f ∘ (infiniteUnramifiedGL a b hb n).symm)

theorem unramifiedInfiniteSmoothTransport : UnramifiedInfiniteSmoothTransportStatement.{u, v} := by
  intro K L _ _ _ a b _ hb n f hf
  exact isSmoothInfiniteLocalTest_unramified a b hb n hf

end Langlands.TraceFormula
