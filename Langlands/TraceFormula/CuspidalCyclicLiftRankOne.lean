import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.DistinguishedTensorLiftTransport
import Langlands.BaseChange.RankOneNormCompTrace
import Langlands.Global.AdelicFunctoriality.AlmostEverywhereSplitNormProof
import Langlands.Representation.Character.SeparationProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.TraceFormula.CuspidalCyclicLiftRankOneLocalComparisonStatement

/-! # Local comparisons for the rank-one cyclic lift -/

noncomputable section

open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension TensorProduct NumberField

namespace Langlands.TraceFormula

open Langlands.Automorphic Langlands.BaseChange Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u uV uW

local instance rankOneLiftRationalGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance rankOneLiftContinuousGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance rankOneLiftSmoothGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance rankOneLiftFormsGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance rankOneLiftLocalGroup {F : Type u} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} (A : LocalRealization F n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

section Local

variable {F : Type u} [Field F] [NumberField F] {v : FinitePlace F}

/-- At rank one every matrix acts by its determinant's central-character value. -/
private theorem rankOne_action (A : LocalRealization F 1 v) (χ : HeckeCharacter F)
    (hχ : A.HasCentralCharacter χ) (g : GeneralLinear 1 (v.adicCompletion F)) (x : A.Space) :
    A.representation g x = (χ.finiteComponent v (determinant g) : ℂ) • x :=
  (congrArg (fun g => A.representation g x) (RankinSelberg.scalar_determinant_rankOne g).symm).trans
    (A.representation_scalar_of_hasCentralCharacter χ hχ (determinant g) x)

/-- A nonzero irreducible scalar action is one-dimensional. -/
private theorem rankOne_finrank (A : LocalRealization F 1 v) (hA : A.IsIrreducible)
    (χ : HeckeCharacter F) (hχ : A.HasCentralCharacter χ) : Module.finrank ℂ A.Space = 1 := by
  let : Nontrivial A.Space := CharacterSeparation.nontrivial_of_isIrreducible hA
  obtain ⟨x, hx⟩ := exists_ne (0 : A.Space)
  let S : Subrepresentation A.representation :=
    { toSubmodule := ℂ ∙ x
      apply_mem_toSubmodule := fun g y hy => by
        rw [rankOne_action A χ hχ]
        exact Submodule.smul_mem _ _ hy }
  have hS : S.toSubmodule = ⊤ := by
    rcases hA.eq_bot_or_eq_top S with hbot | htop
    · exact (hx (Submodule.span_singleton_eq_bot.mp (congrArg Subrepresentation.toSubmodule hbot))).elim
    · exact congrArg Subrepresentation.toSubmodule htop
  rw [← finrank_top, ← hS]
  exact finrank_span_singleton hx

end Local

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

set_option maxHeartbeats 1600000 in
private theorem rankOne_eq_at_split
    {v : FinitePlace K} {w : FinitePlacesAbove L v}
    {σ : L ≃ₐ[K] L} {l : ℕ} (h : IsCyclicShiftSplit K L (v.adicCompletion K) σ l)
    (A : LocalRealization K 1 v) (B : LocalRealization L 1 w.1)
    (hA : A.IsIrreducible) (hB : B.IsIrreducible) (χ : HeckeCharacter K)
    (hχ : A.HasCentralCharacter χ) (hχ' : B.HasCentralCharacter (χ.normComp (L := L))) :
    Nonempty ((completionPlaceAboveRepresentation v w B.representation).Equiv A.representation) := by
  let : Module.Free ℂ A.Space := Module.Free.of_divisionRing _ _
  let : Module.Free ℂ B.Space := Module.Free.of_divisionRing _ _
  let : Module.Finite ℂ A.Space := Module.finite_of_finrank_pos (by rw [rankOne_finrank A hA χ hχ]; decide)
  let : Module.Finite ℂ B.Space := Module.finite_of_finrank_pos
    (by rw [rankOne_finrank B hB _ hχ']; decide)
  let e : B.Space ≃ₗ[ℂ] A.Space := LinearEquiv.ofFinrankEq _ _
    ((rankOne_finrank B hB _ hχ').trans (rankOne_finrank A hA χ hχ).symm)
  have hd : Module.finrank (v.adicCompletion K) (w.1.adicCompletion L) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      (completionMap_bijective_of_cyclicShiftSplit v σ l h w)
  refine ⟨Representation.Equiv.mk e fun g => LinearMap.ext fun x => ?_⟩
  change e (B.representation ((Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w.1)) g) x) =
    A.representation g (e x)
  rw [rankOne_action B _ hχ', rankOne_action A χ hχ, e.map_smul,
    HeckeCharacter.normComp_finiteComponent, Matrix.GeneralLinearGroup.map_det]
  exact congrArg (fun z : (v.adicCompletion K)ˣ => (χ.finiteComponent v z : ℂ) • e x)
    (localNorm_units_completionMap_of_finrank_eq_one v w.1 hd (determinant g))

set_option maxHeartbeats 400000 in
private theorem rankOne_lift_at_unique
    {v : FinitePlace K} (w : FinitePlacesAbove L v)
    (hw : ∀ w' : FinitePlacesAbove L v, w' = w)
    (σ : L ≃ₐ[K] L) (l : ℕ) (hcyc : IsCyclicAlgebra σ l)
    (A : LocalRealization K 1 v) (B : LocalRealization L 1 w.1)
    (hAI : A.IsIrreducible) (hAA : A.IsAdmissible)
    (hBI : B.IsIrreducible) (hBA : B.IsAdmissible) (χ : HeckeCharacter K)
    (hχ : A.HasCentralCharacter χ) (hχ' : B.HasCentralCharacter (χ.normComp (L := L))) :
    IsLiftAtDistinguishedTensor (r := 0) w hw σ l A B := by
  let F := v.adicCompletion K
  let E := F ⊗[K] L
  let : ValuativeRel F := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField F := (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace E := moduleTopology F E
  let : IsModuleTopology F E := ⟨rfl⟩
  let : IsTopologicalRing E := IsModuleTopology.isTopologicalRing F E
  let τ : E ≃ₐ[F] E := Algebra.TensorProduct.congr AlgEquiv.refl σ
  let e := tensorUniqueCompletion v w hw
  obtain ⟨he, he'⟩ := tensorUniqueCompletion_bicontinuous v w hw
  let eG : GeneralLinear 1 E ≃ₜ* GeneralLinear 1 (w.1.adicCompletion L) :=
    generalLinearRingEquiv e.toRingEquiv he he'
  let ρ := B.representation.comp eG.toMonoidHom
  have hρ : IsAdmissible ρ := isAdmissible_comp_continuousMulEquiv B.representation eG hBA
  have hτ : IsCyclicAlgebra τ l := cyclicAlgebraBaseChange K L F σ l hcyc
  have hscalar (g : GeneralLinear 1 E) (x : B.Space) :
      ρ g x = (χ.finiteComponent v (Units.map (Algebra.norm F : E →* F) (determinant g)) : ℂ) • x := by
    change B.representation ((Matrix.GeneralLinearGroup.map e.toRingHom) g) x = _
    rw [rankOne_action B _ hχ', HeckeCharacter.normComp_finiteComponent,
      Matrix.GeneralLinearGroup.map_det]
    have hn : FiniteExtension.localUnitNorm v w.1
        (Units.map e.toRingHom.toMonoidHom (determinant g)) =
        Units.map (Algebra.norm F : E →* F) (determinant g) := by
      apply Units.ext
      exact Algebra.norm_eq_of_algEquiv e (determinant g : E)
    exact congrArg (fun z : Fˣ => (χ.finiteComponent v z : ℂ) • x) hn
  obtain ⟨I, -, hI⟩ := isSigmaLift_normComp_of_scalar F E τ l 1 hτ A.representation hAA ρ hρ
    (χ.finiteComponent v).toMonoidHom (rankOne_finrank A hAI χ hχ)
    (rankOne_finrank B hBI _ hχ') (rankOne_action A χ hχ) hscalar
  unfold IsLiftAtDistinguishedTensor
  exact ⟨hAA, hρ, I, 1, hI⟩

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

private theorem rankOne_normComp_local
    (σ : L ≃ₐ[K] L) (l : ℕ) (hcyc : IsCyclicAlgebra σ l)
    {S : CuspidalOperatorRealization K 0} {T : CuspidalOperatorRealization L 0}
    (D : CuspidalSpectralPresentation.{u, uV} S) (P : CuspidalSpectralPresentation.{u, uW} T)
    (hD : ∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible)
    (hP : ∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible)
    (χ : HeckeCharacter K) (hχ : S.HasCentralCharacter χ)
    (hχ' : T.HasCentralCharacter (χ.normComp (L := L))) :
    (∀ v : FinitePlace K, IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
      ∀ w : FinitePlacesAbove L v,
        Nonempty ((completionPlaceAboveRepresentation v w
          (P.localComponent w.1).representation).Equiv (D.localComponent v).representation)) ∧
    (∀ (v : FinitePlace K) (w : FinitePlacesAbove L v)
      (hw : ∀ w' : FinitePlacesAbove L v, w' = w),
      IsLiftAtDistinguishedTensor (r := 0) w hw σ l (D.localComponent v) (P.localComponent w.1)) := by
  have hχA (v : FinitePlace K) : (D.localComponent v).HasCentralCharacter χ :=
    D.localComponent_hasCentralCharacter v χ hχ
  have hχB (w : FinitePlace L) : (P.localComponent w).HasCentralCharacter (χ.normComp (L := L)) :=
    P.localComponent_hasCentralCharacter w _ hχ'
  constructor
  · intro v hv w
    exact rankOne_eq_at_split hv (D.localComponent v) (P.localComponent w.1) (hD v).1 (hP w.1).1 χ
      (hχA v) (hχB w.1)
  · intro v w hw
    exact rankOne_lift_at_unique w hw σ l hcyc (D.localComponent v) (P.localComponent w.1)
      (hD v).1 (hD v).2 (hP w.1).1 (hP w.1).2 χ (hχA v) (hχB w.1)

/-- Proof of the local comparisons for rank-one cuspidal norm pullback. -/
theorem cuspidalCyclicLiftRankOneLocalComparison :
    CuspidalCyclicLiftRankOneLocalComparisonStatement.{u, uV, uW} := by
  unfold CuspidalCyclicLiftRankOneLocalComparisonStatement
  intro K L _ _ _ _ _ _ _ σ l hcyc S T D P hD hP χ hχ hχ'
  exact rankOne_normComp_local σ l hcyc D P hD hP χ hχ hχ'

end Langlands.TraceFormula
