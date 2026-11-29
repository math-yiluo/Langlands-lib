import Langlands.TraceFormula.RestrictedTensor.Archimedean
import Langlands.TraceFormula.RestrictedTensor.Split
import Langlands.TraceFormula.RestrictedTensor.LocalTrace
import Langlands.Representation.Character.Basic
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof

/-!
# Trace factorization with unit tails

Let `G` be an affine group scheme locally of finite type over a number field `F` whose groups
`G(F_p)` at the finite places are locally compact and totally disconnected.
Let `π` be an isometric action of `G(𝔸_F)` with continuous orbit maps on a complex Hilbert space
`E`, and let `Q`, `M₀` and `σ` be the unit projection, its fixed space and the archimedean
factor of the module `Archimedean`, under the hypotheses made there on the `ρ p` (irreducible,
admissible, separating occurrences) and on the rank-one endomorphisms `ψ p ⊗ w p`. Assume that the `U v` are compact and uniformly integral,
that every adelic point has its `v`-component in `U v` for all but finitely many `v`, that
`μp p (U p) = 1` for `p ∉ Ebad`, and that `μinf` and `ν` are Haar measures. Then there is a
constant `κ > 0`, independent of `Σ`, such that for every `ν`-integrable test function
`f = finf ⊗ (⊗_{p ∈ Σ} fs p) ⊗ (⊗_{p ∉ Σ} 1_{U p})` with `Σ ⊇ Ebad`, `finf` `μinf`-integrable
with `σ(finf)` trace class, and Schwartz–Bruhat `fs p`, the integrated operator `π(f)` is
trace class with trace `κ · tr σ(finf) · ∏_{p ∈ Σ} tr ρ p (fs p)`
(`exists_unitTrace_factorization`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe u uE uV uG uM

section Local

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] (μv : Measure Gv) [μv.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}

/-- For a smooth representation of a locally profinite group, the Hecke action of a test
function satisfies `IsSmoothFiniteRank`: it is right invariant
under, and has values in the fixed vectors of, a compact open subgroup under which the test
function is bi-invariant. Finite algebraic rank is not claimed here; it follows when `ρ` is
admissible. -/
theorem isSmoothFiniteRank_integratedAction (hρ : IsSmooth ρ) (f : SchwartzBruhat Gv) :
    IsSmoothFiniteRank ρ (Hecke.integratedAction μv ρ hρ f) := by
  obtain ⟨K, -, hK, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance Gv {f} ⊤
  have hf := hKf f (Finset.mem_singleton_self f)
  refine ⟨K, hK, fun k hk => ?_, fun v => Hecke.integratedAction_mem_fixedVectors μv ρ hρ hf v⟩
  let F : Hecke.HeckeAlgebra μv := (Hecke.HeckeAlgebra.toTestFunction μv).symm f
  have hF : F * Hecke.HeckeAlgebra.normalizedIndicator μv K hK = F :=
    Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μv K hK F hf.2
  have _ := nonarchimedeanGroup_of_locallyProfinite (Gv := Gv)
  ext v
  change Hecke.heckeAction μv ρ hρ F (ρ k v) = Hecke.heckeAction μv ρ hρ F v
  rw [← hF, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μv ρ hρ K hK hk v]

end Local

section Integrated

variable {M : Type uM} [Group M] [MeasurableSpace M] (μM : Measure M)
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (σ : M →* (E →L[ℂ] E)) (hn : ∀ g x, ‖σ g x‖ = ‖x‖)
  (hmeas : ∀ x, AEStronglyMeasurable (fun g => σ g x) μM)

/-- An operator commuting with an isometric action with almost everywhere strongly measurable
orbit maps commutes with the integrated operators of integrable functions. -/
theorem integratedIsometricAction_comm (f : M → ℂ) (hf : Integrable f μM) (B : E →L[ℂ] E)
    (hB : ∀ g, B ∘L σ g = σ g ∘L B) :
    B ∘L Langlands.Analysis.integratedIsometricAction μM σ hn hmeas f hf =
      Langlands.Analysis.integratedIsometricAction μM σ hn hmeas f hf ∘L B := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Langlands.Analysis.integratedIsometricAction_apply,
    Langlands.Analysis.integratedIsometricAction_apply,
    ← B.integral_comp_comm (Langlands.Analysis.isometricActionIntegrand_integrable μM σ hn hmeas f
      hf x)]
  congr 1
  funext g
  rw [map_smul, ← ContinuousLinearMap.comp_apply, hB, ContinuousLinearMap.comp_apply]

/-- On a complete invariant subspace on which the restricted action has almost everywhere
strongly measurable orbit maps, the integrated operator of the restricted action is the
restriction of the integrated operator. -/
theorem integratedIsometricAction_restrict (P : Submodule ℂ E) [CompleteSpace P]
    (hP : ∀ g, ∀ x ∈ P, σ g x ∈ P)
    (hPn : ∀ g (x : P), ‖IsotypicTrace.restrictAction σ P hP g x‖ = ‖x‖)
    (hPmeas : ∀ x : P, AEStronglyMeasurable (fun g => IsotypicTrace.restrictAction σ P hP g x) μM)
    (f : M → ℂ) (hf : Integrable f μM) (x : P) :
    ((Langlands.Analysis.integratedIsometricAction μM (IsotypicTrace.restrictAction σ P hP) hPn
        hPmeas f hf x : P) : E) =
      Langlands.Analysis.integratedIsometricAction μM σ hn hmeas f hf (x : E) := by
  have hint := Langlands.Analysis.isometricActionIntegrand_integrable μM
    (IsotypicTrace.restrictAction σ P hP) hPn hPmeas f hf x
  rw [Langlands.Analysis.integratedIsometricAction_apply,
    Langlands.Analysis.integratedIsometricAction_apply]
  rw [show ((∫ g, f g • IsotypicTrace.restrictAction σ P hP g x ∂μM : P) : E) =
    P.subtypeL (∫ g, f g • IsotypicTrace.restrictAction σ P hP g x ∂μM) from rfl,
    ← P.subtypeL.integral_comp_comm hint]
  rfl

end Integrated

section Trace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
  (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
variable {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsAdmissible (ρ p))
variable (Ebad : Finset (Langlands.Global.FinitePlace F)) (ψ : ∀ p, Module.Dual ℂ (V p))
  (w : ∀ p, V p)
variable (hirr : ∀ p, (ρ p).IsIrreducible)
  (hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p))
  (hψw : ∀ p, ψ p (w p) = 1)
  (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p)))
  (hunit : ∀ p, p ∉ Ebad → (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
    (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)))

local notation "Adeles" => AdelicGroupPoints F G
local notation "ιp" => fun p : Langlands.Global.FinitePlace F => ofPlace F G (Sum.inr p)

/-- The archimedean integrated operator `σ(finf)` on `M₀`. -/
def unitIntegrated (μinf : Measure (InfiniteAdelicGroupPoints F G))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf) :
    unitSpace U μp π hπn hπc hρ Ebad ψ w →L[ℂ] unitSpace U μp π hπn hπc hρ Ebad ψ w :=
  Langlands.Analysis.integratedIsometricAction μinf
    (unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he)
    (unitAction_norm U μp π hπn hπc hρ Ebad ψ w hirr hsep he)
    (fun x => (unitAction_continuous U μp π hπn hπc hρ Ebad ψ w hirr hsep he x).aestronglyMeasurable)
    finf hfinf

/-- The integrated operator `π(finf)` on `E` of the archimedean action `π ∘ ofInfinite`. -/
def archIntegrated (μinf : Measure (InfiniteAdelicGroupPoints F G))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf) : E →L[ℂ] E :=
  Langlands.Analysis.integratedIsometricAction μinf (π.comp (ofInfinite F G).toMonoidHom)
    (fun _ x => hπn _ x) (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable)
    finf hfinf

omit [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- `π(finf)` commutes with the action of every finite place. -/
theorem archIntegrated_ofPlace (μinf : Measure (InfiniteAdelicGroupPoints F G))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (p : Langlands.Global.FinitePlace F) (g : PlaceGroupPoints F G (.inr p)) :
    archIntegrated π hπn hπc μinf finf hfinf ∘L π (ofPlace F G (.inr p) g) =
      π (ofPlace F G (.inr p) g) ∘L archIntegrated π hπn hπc μinf finf hfinf :=
  (integratedIsometricAction_comm μinf _ _ _ finf hfinf _
    fun h => (act_ofInfinite_comm π p g h).symm).symm

/-- An operator `B` on `E` with `Q ∘ B = B`, with its codomain restricted to `M₀`. -/
def unitCodRestrict (B : E →L[ℂ] E)
    (hB : unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L B = B) :
    E →L[ℂ] unitSpace U μp π hπn hπc hρ Ebad ψ w :=
  B.codRestrict _ fun x => by
    rw [← hB]
    exact unitProjection_mem U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he (B x)

/-- The compression `M₀ → M₀` of an operator `B` on `E` with `Q ∘ B = B`. -/
def unitCompress (B : E →L[ℂ] E)
    (hB : unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L B = B) :
    unitSpace U μp π hπn hπc hρ Ebad ψ w →L[ℂ] unitSpace U μp π hπn hπc hρ Ebad ψ w :=
  unitCodRestrict U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he B hB ∘L
    (unitSpace U μp π hπn hπc hρ Ebad ψ w).subtypeL

omit [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem unitCompress_apply (B : E →L[ℂ] E)
    (hB : unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L B = B)
    (m : unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    (unitCompress U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he B hB m : E) = B m := rfl

omit [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- **Archimedean trace.** If `σ(finf)` is trace class and `Q ∘ B = B`, then `π(finf) ∘ B` is
trace class with trace `tr (σ(finf) ∘ B|_{M₀})`. -/
theorem trace_archIntegrated_comp (μinf : Measure (InfiniteAdelicGroupPoints F G))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : IsTraceClass (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf))
    (B : E →L[ℂ] E) (hB : unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L B = B) :
    IsTraceClass (archIntegrated π hπn hπc μinf finf hfinf ∘L B) ∧
      operatorTrace (archIntegrated π hπn hπc μinf finf hfinf ∘L B) =
        operatorTrace (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf ∘L
          unitCompress U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he B hB) := by
  let incl := (unitSpace U μp π hπn hπc hρ Ebad ψ w).subtypeL
  let B' := unitCodRestrict U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he B hB
  have hXB : archIntegrated π hπn hπc μinf finf hfinf ∘L B =
      (incl ∘L unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) ∘L B' := by
    ext x
    change archIntegrated π hπn hπc μinf finf hfinf (B' x : E) =
      ((unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf (B' x) :
        unitSpace U μp π hπn hπc hρ Ebad ψ w) : E)
    exact (integratedIsometricAction_restrict μinf (π.comp (ofInfinite F G).toMonoidHom)
      (fun _ x => hπn _ x)
      (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable) _
      (unitSpace_invariant U μp π hπn hπc hρ Ebad ψ w hirr hsep he) _ _ finf hfinf (B' x)).symm
  obtain ⟨hTC1, -, htr1⟩ := operatorTraceCyclicity _ E
    (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) incl B' hσf
  refine ⟨hXB ▸ hTC1, ?_⟩
  rw [hXB, htr1]
  rfl

omit [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
open scoped Classical in
include hψw hunit in
/-- **Trace class.** If `σ(finf)` is trace class, `Σ ⊇ Ebad`, and `z p` are smooth of finite
rank with `(ψ p ⊗ w p) ∘ z p = z p` for `p ∈ Σ`, then `(∏_{p ∈ Σ} Y_p (z p)) ∘ π(finf) ∘ E_Σ` is
trace class. -/
theorem isTraceClass_localProd_comp (μinf : Measure (InfiniteAdelicGroupPoints F G))
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (hσf : IsTraceClass (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf))
    {places : Finset (Langlands.Global.FinitePlace F)} (hsub : Ebad ⊆ places)
    (z : ∀ p, Module.End ℂ (V p))
    (hz : ∀ p ∈ places.toList, IsSmoothFiniteRank (ρ p) (z p) ∧
      (ψ p).smulRight (w p) ∘ₗ z p = z p) :
    IsTraceClass (localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
      places.toList z ∘L (archIntegrated π hπn hπc μinf finf hfinf ∘L tailProjection U π places)) := by
  have hcont := continuous_ofPlace_orbit (F := F) (G := G) hπc
  have hcomm := ofPlace_act_comm (F := F) (G := G) (π := π)
  have hρs : ∀ p, IsSmooth (ρ p) := fun p => (hρ p).1
  have hH : ∀ p {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μp p) (ρ p) (hρs p) z := fun p _ hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz
  have hl : places.toList.Nodup := Finset.nodup_toList places
  have hz' : ∀ p ∈ places.toList, IsSmoothFiniteRank (ρ p) (z p) := fun p hp => (hz p hp).1
  let e : ∀ p, Module.End ℂ (V p) := fun p => (ψ p).smulRight (w p)
  have hXQtc := (trace_archIntegrated_comp U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he μinf finf
    hfinf hσf _ (unitProjection_idem U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he)).1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = unitProjection U μp π hπn hπc hρ Ebad ψ w := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = archIntegrated π hπn hπc μinf finf hfinf := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = tailProjection U π places := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = localProd μp π ιp hπn hcont hρs places.toList z := ⟨_, rfl⟩
  obtain ⟨Le, hLe⟩ : ∃ Le, Le = localProd μp π ιp hπn hcont hρs places.toList e := ⟨_, rfl⟩
  rw [← hQ, ← hX] at hXQtc
  show IsTraceClass (localProd μp π ιp hπn hcont hρs places.toList z ∘L
    (archIntegrated π hπn hπc μinf finf hfinf ∘L tailProjection U π places))
  rw [← hZ, ← hX, ← hEp]
  have hEpp : ∀ p ∈ places.toList, ∀ g : PlaceGroupPoints F G (.inr p),
      Ep ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) g) ∘L Ep := fun p hp g => by
    rw [hEp]
    exact (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm
  have h1 : X ∘L Z = Z ∘L X := by
    rw [hZ, hX]
    exact localProd_commute_of_commute μp π ιp hπn hcont hρs hsep (fun p hp => hH p (hz' p hp)) _
      fun p _ g => archIntegrated_ofPlace π hπn hπc μinf finf hfinf p g
  have h2 : Ep ∘L Z = Z ∘L Ep := by
    rw [hZ]
    exact localProd_commute_of_commute μp π ιp hπn hcont hρs hsep (fun p hp => hH p (hz' p hp)) Ep
      hEpp
  have h3 : Le ∘L Z = Z := by
    rw [hZ, hLe, localProd_comp_localProd μp π ιp hπn hcont hρs hsep hcomm hl
      (fun p _ => hH p (he p)) (fun p hp => hH p (hz' p hp))]
    exact localProd_congr μp π ιp hπn hcont hρs fun p hp => (hz p hp).2
  have h4 : Le ∘L Ep = Q := by
    rw [hLe, hEp, hQ]
    exact unitProjection_eq_of_subset U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hsub
  have hEE : Ep ∘L Ep = Ep := by rw [hEp]; exact tailProjection_idem U places
  have h5 : Z ∘L (Ep ∘L Ep) = Ep ∘L (Z ∘L Ep) := by
    simpa only [ContinuousLinearMap.comp_assoc] using (congrArg (· ∘L Ep) h2).symm
  have heq : Z ∘L (X ∘L Ep) = (X ∘L Q) ∘L (Z ∘L Ep) := by
    rw [← h4]
    calc Z ∘L (X ∘L Ep) = X ∘L (Le ∘L (Z ∘L (Ep ∘L Ep))) := by
          rw [hEE, ← ContinuousLinearMap.comp_assoc Le Z Ep, h3,
            ← ContinuousLinearMap.comp_assoc Z X Ep, ← ContinuousLinearMap.comp_assoc X Z Ep, h1]
      _ = X ∘L (Le ∘L (Ep ∘L (Z ∘L Ep))) := by rw [h5]
      _ = (X ∘L (Le ∘L Ep)) ∘L (Z ∘L Ep) := by simp only [ContinuousLinearMap.comp_assoc]
  rw [heq]
  exact isTraceClass_precomp _ _ hXQtc

open scoped Classical in
include hUc hsep in
omit [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- **Operator splitting.** Assume the `U v` are compact and uniformly integral, every adelic
point has its `v`-component in `U v` for all but finitely many `v`, `μp p (U p) = 1` for
`p ∉ Ebad`, and `μinf`, `ν` are Haar measures. Then there is `κ > 0` such that for all finite
sets `places ⊇ Ebad`, every integrable `finf` and all test functions `fs p` for which the
following function is `ν`-integrable, the integrated operator on `E` of
`g ↦ finf (g_∞) · ∏_{p ∈ places} fs p (g_p) · 1[g_v ∈ U v for v ∉ places]` is
`κ • (∏_{p ∈ places} Y_p (ρ p (fs p))) ∘ π(finf) ∘ E_places`. -/
theorem exists_localProd_split
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure Adeles) [ν.IsHaarMeasure] (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ places →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (fs : ∀ p : Langlands.Global.FinitePlace F,
            SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, fs p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
        Langlands.Analysis.integratedIsometricAction ν π hπn
            (fun x => (hπc x).aestronglyMeasurable) _ hf =
          (κ : ℂ) • (localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
            places.toList (fun p => Hecke.integratedAction (μp p) (ρ p) (hρ p).1 (fs p)) ∘L
            (archIntegrated π hπn hπc μinf finf hfinf ∘L tailProjection U π places)) := by
  obtain ⟨κ, hκ, hsplit⟩ := exists_uniformTailSplit U hUc hint hev μp μinf ν Ebad hμU
  refine ⟨κ, hκ, fun places hsub finf hfinf fs hf => ?_⟩
  have hop := hsplit places hsub E π hπn hπc finf hfinf fs hf
  have hprod : (places.toList.map fun p => heckeOperator (μp p) π (ofPlace F G (.inr p)) hπn
      (fun x => (hπc x).comp (continuous_ofPlace F G _)) (fs p)).prod =
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) places.toList
        (fun p => Hecke.integratedAction (μp p) (ρ p) (hρ p).1 (fs p)) := by
    unfold localProd
    congr 1
    refine List.map_congr_left fun p _ => ?_
    exact (localOperator_integratedAction (μp p) π (ofPlace F G (.inr p)) hπn
      (continuous_ofPlace_orbit hπc p) (hρ p).1 (hsep p) (fs p)).symm
  rw [hprod, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul] at hop
  exact hop

open scoped Classical in
include hψw hunit in
/-- **Trace factorization with unit tails.** Under the hypotheses of `exists_localProd_split`
(compact uniformly integral `U` with cofinite membership of adelic points, `μp p (U p) = 1` for
`p ∉ Ebad`, Haar measures `μinf` and `ν`), there is `κ > 0` such that for all finite sets
`places ⊇ Ebad`, all integrable `finf` with `σ(finf)` trace class and all test functions `fs p`
for which the following function is `ν`-integrable, the integrated operator on `E` of
`g ↦ finf (g_∞) · ∏_{p ∈ places} fs p (g_p) · 1[g_v ∈ U v for v ∉ places]` is trace class with
trace `κ · tr σ(finf) · ∏_{p ∈ places} tr ρ p (fs p)`. -/
theorem exists_unitTrace_factorization
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure Adeles) [ν.IsHaarMeasure] (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ places →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
        IsTraceClass (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) →
        ∀ (fs : ∀ p : Langlands.Global.FinitePlace F,
            SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
          (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, fs p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
          IsTraceClass (Langlands.Analysis.integratedIsometricAction ν π hπn
            (fun x => (hπc x).aestronglyMeasurable) _ hf) ∧
          operatorTrace (Langlands.Analysis.integratedIsometricAction ν π hπn
              (fun x => (hπc x).aestronglyMeasurable) _ hf) =
            (κ : ℂ) * operatorTrace
                (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) *
              ∏ p ∈ places, Character.distribution (μp p) (ρ p) (hρ p) (fs p) := by
  obtain ⟨κ, hκ, hsplit⟩ := exists_localProd_split U hUc μp π hπn hπc hρ Ebad hsep hint hev μinf ν
    hμU
  refine ⟨κ, hκ, fun places hsub finf hfinf hσf fs hf => ?_⟩
  have hop := hsplit places hsub finf hfinf fs hf
  have hcont := continuous_ofPlace_orbit (F := F) (G := G) hπc
  have hcomm := ofPlace_act_comm (F := F) (G := G) (π := π)
  have hρs : ∀ p, IsSmooth (ρ p) := fun p => (hρ p).1
  have hH : ∀ p {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μp p) (ρ p) (hρs p) z := fun p _ hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz
  have hl : places.toList.Nodup := Finset.nodup_toList places
  let y : ∀ p, Module.End ℂ (V p) := fun p =>
    Hecke.integratedAction (μp p) (ρ p) (hρ p).1 (fs p)
  have hy : ∀ p, IsSmoothFiniteRank (ρ p) (y p) := fun p =>
    isSmoothFiniteRank_integratedAction (μp p) (hρ p).1 (fs p)
  let e : ∀ p, Module.End ℂ (V p) := fun p => (ψ p).smulRight (w p)
  -- the archimedean trace
  have hQid : unitCompress U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he _
      (unitProjection_idem U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he) =
        ContinuousLinearMap.id ℂ _ := by
    ext m
    exact unitProjection_apply_of_mem U μp π hπn hπc hρ Ebad ψ w m.2
  have hXQtr := (trace_archIntegrated_comp U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he μinf finf
    hfinf hσf _ (unitProjection_idem U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he)).2
  rw [hQid, ContinuousLinearMap.comp_id] at hXQtr
  obtain ⟨X, hX⟩ : ∃ X, X = archIntegrated π hπn hπc μinf finf hfinf := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = tailProjection U π places := ⟨_, rfl⟩
  rw [← hX, ← hEp] at hop
  rw [← hX] at hXQtr
  have hXp : ∀ p (g : PlaceGroupPoints F G (.inr p)),
      X ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) g) ∘L X := fun p g => by
    rw [hX]
    exact archIntegrated_ofPlace π hπn hπc μinf finf hfinf p g
  have hEpp : ∀ p ∈ places.toList, ∀ g : PlaceGroupPoints F G (.inr p),
      Ep ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) g) ∘L Ep := fun p hp g => by
    rw [hEp]
    exact (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm
  have hQp : localProd μp π ιp hπn hcont hρs places.toList e ∘L Ep =
      unitProjection U μp π hπn hπc hρ Ebad ψ w := by
    rw [hEp]
    exact unitProjection_eq_of_subset U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hsub
  -- apply the list trace formula
  obtain ⟨hTCy, htr⟩ := localProd_trace μp π ιp hπn hcont hρ hirr hsep hcomm
    (fun p => ContinuousMulEquiv.refl _) (fun p => LinearEquiv.refl ℂ (V p)) (fun _ _ _ => rfl)
    hψw he (fun p => Character.finiteRankIntegratedAction (μp p) (ρ p) (hρ p) (fs p))
    places.toList (fun p _ => hy p) (fun p _ => rfl) hl (X ∘L Ep)
    (fun p hp z hz => by
      change (X ∘L Ep) ∘L localOperator (μp p) π (ιp p) hπn (hcont p) (hρs p) z =
        localOperator (μp p) π (ιp p) hπn (hcont p) (hρs p) z ∘L (X ∘L Ep)
      have hz := hH p hz
      have h1 := localOperator_commute (μp p) π (ιp p) hπn (hcont p) (hρs p) (hsep p) hz X
        (hXp p)
      have h2 := localOperator_commute (μp p) π (ιp p) hπn (hcont p) (hρs p) (hsep p) hz Ep
        (hEpp p hp)
      rw [ContinuousLinearMap.comp_assoc, h2, ← ContinuousLinearMap.comp_assoc, h1,
        ContinuousLinearMap.comp_assoc])
    (fun z hz => by
      rw [hX, hEp]
      exact isTraceClass_localProd_comp U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit μinf
        finf hfinf hσf hsub z hz)
  have he' : localProd μp π ιp hπn hcont hρs places.toList
      (fun p => (ψ p ∘ₗ (LinearEquiv.refl ℂ (V p)).symm.toLinearMap).smulRight (w p)) =
        localProd μp π ιp hπn hcont hρs places.toList e := rfl
  have hlast : operatorTrace (localProd μp π ιp hπn hcont hρs places.toList e ∘L (X ∘L Ep)) =
      operatorTrace (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) := by
    rw [← ContinuousLinearMap.comp_assoc, ← localProd_commute_of_commute μp π ιp hπn hcont hρs hsep
      (fun p _ => hH p (he p)) X fun p _ g => hXp p g, ContinuousLinearMap.comp_assoc, hQp, hXQtr]
  rw [he', hlast] at htr
  rw [hop]
  refine ⟨isTraceClass_smul _ _ hTCy, ?_⟩
  rw [operatorTrace_smul _ _ hTCy, htr, Finset.prod_map_toList]
  simp only [Character.distribution_apply]
  ring

end Trace

end Langlands.TraceFormula.RestrictedTensor
