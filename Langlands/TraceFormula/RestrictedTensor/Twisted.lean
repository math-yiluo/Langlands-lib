import Langlands.TraceFormula.RestrictedTensor.Trace
import Langlands.BaseChange.TwistedCharacter.Basic

/-!
# Twisted trace factorization with unit tails

Let `π`, `Q`, `M₀` and `σ` be as in the module `Trace`, and let `I` be an isometry of `E` with a
two-sided inverse that twists `π` by an automorphism `Θ` of `G(𝔸_F)` acting placewise through
automorphisms `θ p` and `θinf`. Let `Aρ p` be `θ p`-twisted automorphisms of the `ρ p`, and let
`Ebad' ⊇ Ebad` be a finite set with `θ p (U p) = U p` for `p ∉ Ebad'`. The operator
`D = (∏_{p ∈ Ebad'} Y_p ((ψ p ∘ Aρ p⁻¹) ⊗ w p)) ∘ E_{Ebad'} ∘ I` maps `E` into `M₀`, and its
restriction `Ainf` to `M₀` is a bijective `θinf`-twisted intertwiner of `σ`. Under the
hypotheses of `exists_unitTrace_factorization` (on `U`, `μp`, `μinf` and `ν`), and if moreover
`Aρ p (w p) = w p` for `p ∉ Ebad'`, there is `κ > 0` such that for `ν`-integrable test
functions `f = finf ⊗ (⊗_{p ∈ Σ} fs p) ⊗ (⊗_{p ∉ Σ} 1_{U p})` with `Σ ⊇ Ebad'`, `finf`
`μinf`-integrable with `σ(finf)` trace class, and Schwartz–Bruhat `fs p`, the operator
`π(f) ∘ I` is trace class with trace
`κ · tr (σ(finf) ∘ Ainf) · ∏_{p ∈ Σ} tr (ρ p (fs p) ∘ Aρ p)`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe u uA uI uE uV uG

section Local

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] (μv : Measure Gv) [μv.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}

/-- A rank-one endomorphism `ψ ⊗ u` with `ψ u = 1` that is the Hecke action of the normalized
indicator of `K` is `K`-rank-one: `u` is `K`-fixed and `ψ` is right `K`-invariant. -/
theorem isRankOneAt_of_eq_heckeAction (hρ : IsSmooth ρ) (K : OpenSubgroup Gv)
    (hK : IsCompact (K : Set Gv)) {ψ : Module.Dual ℂ V} {u : V} (hψu : ψ u = 1)
    (h : ψ.smulRight u =
      Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK)) :
    IsRankOneAt ρ K ψ u := by
  have _ := nonarchimedeanGroup_of_locallyProfinite (Gv := Gv)
  have hu0 : u ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hψu
    exact zero_ne_one hψu
  have happ : ∀ v, ψ v • u =
      Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK) v := fun v => by
    rw [← h, LinearMap.smulRight_apply]
  refine ⟨?_, fun k hk => ?_⟩
  · have hu : u = Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK) u := by
      rw [← happ, hψu, one_smul]
    rw [hu]
    exact Hecke.heckeAction_normalizedIndicator_mem μv ρ hρ K hK u
  · ext v
    apply smul_left_injective ℂ hu0
    change ψ (ρ k v) • u = ψ v • u
    rw [happ, happ, Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μv ρ hρ K hK hk v]

omit [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv]
  [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] in
/-- Twisting the functional of a `K`-rank-one endomorphism by the inverse of a `θ`-twisted
automorphism, for `θ` preserving `K`, keeps it `K`-rank-one. -/
theorem IsRankOneAt.comp_symm {K : OpenSubgroup Gv} {ψ : Module.Dual ℂ V} {u : V}
    (h : IsRankOneAt ρ K ψ u) (θ : Gv ≃ₜ* Gv) (A : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, A (ρ g x) = ρ (θ g) (A x)) (hθK : ∀ x, θ x ∈ K ↔ x ∈ K) :
    IsRankOneAt ρ K (ψ ∘ₗ A.symm.toLinearMap) u := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : θ.symm k ∈ K := (hθK _).mp (by rwa [ContinuousMulEquiv.apply_symm_apply])
  have h1 : ∀ v, A.symm (ρ k v) = ρ (θ.symm k) (A.symm v) := fun v => by
    apply A.injective
    rw [A.apply_symm_apply, hA, ContinuousMulEquiv.apply_symm_apply, A.apply_symm_apply]
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1, ← LinearMap.comp_apply ψ (ρ (θ.symm k)), h.2 _ hk']

end Local

section Algebra

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An identity for composites `L ∘ P ∘ J`: if `J₁ ∘ L' = M ∘ J₁`, `J₁` commutes with the
idempotent `P`, and `P` commutes with `M`, then
`(L ∘ P ∘ J₁) ∘ (L' ∘ P ∘ J₂) = (L ∘ M) ∘ P ∘ (J₁ ∘ J₂)`. -/
theorem comp_twist_comp {L L' M P J₁ J₂ : E →L[ℂ] E} (h1 : J₁ ∘L L' = M ∘L J₁)
    (h2 : J₁ ∘L P = P ∘L J₁) (h3 : P ∘L M = M ∘L P) (h4 : P ∘L P = P) :
    (L ∘L (P ∘L J₁)) ∘L (L' ∘L (P ∘L J₂)) = (L ∘L M) ∘L (P ∘L (J₁ ∘L J₂)) := by
  calc (L ∘L (P ∘L J₁)) ∘L (L' ∘L (P ∘L J₂))
      = L ∘L (P ∘L ((J₁ ∘L L') ∘L (P ∘L J₂))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = L ∘L ((P ∘L M) ∘L ((J₁ ∘L P) ∘L J₂)) := by
        rw [h1]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = L ∘L ((M ∘L P) ∘L ((P ∘L J₁) ∘L J₂)) := by rw [h2, h3]
    _ = (L ∘L M) ∘L ((P ∘L P) ∘L (J₁ ∘L J₂)) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [h4]

end Algebra

section ListTwist

variable {A : Type uA} [Group A]
variable {Pl : Type uI}
variable {Gv : Pl → Type uG} [∀ p, Group (Gv p)] [∀ p, TopologicalSpace (Gv p)]
  [∀ p, IsTopologicalGroup (Gv p)] [∀ p, MeasurableSpace (Gv p)] [∀ p, BorelSpace (Gv p)]
  [∀ p, SecondCountableTopology (Gv p)] (μl : ∀ p, Measure (Gv p)) [∀ p, (μl p).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ιl : ∀ p, Gv p →* A)
variable {V : Pl → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (Gv p) (V p)}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ p x, Continuous fun y => π (ιl p y) x)
variable (hρ : ∀ p, IsSmooth (ρ p))
variable (hsep : ∀ p, OccurrencesSeparate π (ιl p) (ρ p))

/-- The global intertwiner conjugates smooth finite-rank local operators by the local
equivalences. -/
def ConjugatesLocalOperators (B : ∀ p, V p ≃ₗ[ℂ] V p) (J : E →L[ℂ] E) : Prop :=
  ∀ p (z : Module.End ℂ (V p)), IsSmoothFiniteRank (ρ p) z →
    J ∘L localOperator (μl p) π (ιl p) hπnorm (hcont p) (hρ p) z =
      localOperator (μl p) π (ιl p) hπnorm (hcont p) (hρ p)
        ((B p).toLinearMap ∘ₗ z ∘ₗ (B p).symm.toLinearMap) ∘L J

/-- Intertwining each operator of a list intertwines the ordered products. -/
theorem localProd_intertwine (J : E →L[ℂ] E) {l : List Pl}
    {z z' : ∀ p, Module.End ℂ (V p)}
    (hJ : ∀ p ∈ l, J ∘L localOperator (μl p) π (ιl p) hπnorm (hcont p) (hρ p) (z p) =
      localOperator (μl p) π (ιl p) hπnorm (hcont p) (hρ p) (z' p) ∘L J) :
    J ∘L localProd μl π ιl hπnorm hcont hρ l z =
      localProd μl π ιl hπnorm hcont hρ l z' ∘L J := by
  induction l with
  | nil =>
    rw [localProd_nil, localProd_nil]
    ext x
    rfl
  | cons p l ih =>
    rw [localProd_cons, localProd_cons, ← ContinuousLinearMap.comp_assoc, hJ p List.mem_cons_self,
      ContinuousLinearMap.comp_assoc, ih (fun q hq => hJ q (List.mem_cons_of_mem _ hq)),
      ContinuousLinearMap.comp_assoc]

include hsep in
/-- **Twisting a product of local operators.** Suppose that for every index `p` the operator
`J` satisfies `J ∘ π (ι p g) = π (ι p (φ p g)) ∘ J` and `B p` is a `φ p`-twisted automorphism of
`ρ p`. Let `z p` and `B p ∘ z p ∘ B p⁻¹` be Hecke operators for `p ∈ l`. Then `J` composed with
the product over `l` of the local operators of the `z p` is the product of the local operators
of the `B p ∘ z p ∘ B p⁻¹` composed with `J`. -/
theorem localProd_twist (φ : ∀ p, Gv p ≃ₜ* Gv p) (B : ∀ p, V p ≃ₗ[ℂ] V p)
    (hB : ∀ p g x, B p (ρ p g x) = ρ p (φ p g) (B p x)) (J : E →L[ℂ] E)
    (hJ : ∀ p g, J ∘L π (ιl p g) = π (ιl p (φ p g)) ∘L J) {l : List Pl}
    {z : ∀ p, Module.End ℂ (V p)}
    (hz : ∀ p ∈ l, IsHeckeOperator (μl p) (ρ p) (hρ p) (z p))
    (hz' : ∀ p ∈ l, IsHeckeOperator (μl p) (ρ p) (hρ p)
      ((B p).toLinearMap ∘ₗ z p ∘ₗ (B p).symm.toLinearMap)) :
    J ∘L localProd μl π ιl hπnorm hcont hρ l z =
      localProd μl π ιl hπnorm hcont hρ l
        (fun p => (B p).toLinearMap ∘ₗ z p ∘ₗ (B p).symm.toLinearMap) ∘L J :=
  localProd_intertwine μl π ιl hπnorm hcont hρ J fun p hp =>
    localOperator_twist (μl p) π (ιl p) hπnorm (hcont p) (hρ p) (hsep p) (φ p).toMulEquiv J
      (hJ p) (B p) (hB p) (hz p hp) (hz' p hp)

end ListTwist

section Twisted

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

include hirr hsep in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- Compatible automorphism intertwiners conjugate all smooth finite-rank local operators. -/
theorem conjugatesLocalOperators_of_groupAutomorphism
    (φ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p g x, B p (ρ p g x) = ρ p (φ p g) (B p x))
    (J : E →L[ℂ] E)
    (hJ : ∀ p g, J ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) (φ p g)) ∘L J) :
    ConjugatesLocalOperators μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) B J := by
  intro p z hz
  exact localOperator_twist (μp p) π (ιp p) hπn (continuous_ofPlace_orbit hπc p)
    (hρ p).1 (hsep p) (φ p).toMulEquiv J (hJ p) (B p) (hB p)
    (isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz)
    (isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p)
      (hz.conj (φ p) (B p) (hB p)))

open scoped Classical in
/-- The operator `(∏_{p ∈ S} Y_p ((ψ p ∘ B p⁻¹) ⊗ w p)) ∘ E_S ∘ J`. -/
def unitTwist (B : ∀ p, V p ≃ₗ[ℂ] V p) (S : Finset (Langlands.Global.FinitePlace F))
    (J : E →L[ℂ] E) : E →L[ℂ] E :=
  localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
      (fun p => (ψ p ∘ₗ (B p).symm.toLinearMap).smulRight (w p)) ∘L
    (tailProjection U π S ∘L J)

open scoped Classical in
include hUc hirr hsep hψw he hunit in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- The normalized finite rank-one projection fixes the range of `unitTwist`. -/
theorem unitProjection_comp_unitTwist_of_preservesSmoothFiniteRank
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p, PreservesSmoothFiniteRank (ρ p) (B p))
    {S : Finset (Langlands.Global.FinitePlace F)} (hS : Ebad ⊆ S) (J : E →L[ℂ] E) :
    unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L unitTwist U μp π hπn hπc hρ ψ w B S J =
      unitTwist U μp π hπn hπc hρ ψ w B S J := by
  have hH : ∀ p {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μp p) (ρ p) (hρ p).1 z := fun p _ hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz
  have heB : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p ∘ₗ (B p).symm.toLinearMap).smulRight (w p)) :=
    fun p => (hB p).smulRight_comp_symm (he p)
  rw [← unitProjection_eq_of_subset U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hS]
  unfold unitTwist
  obtain ⟨Le, hLe⟩ : ∃ L, L = localProd μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) S.toList (fun p => (ψ p).smulRight (w p)) := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ L, L = localProd μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) S.toList
        (fun p => (ψ p ∘ₗ (B p).symm.toLinearMap).smulRight (w p)) := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = tailProjection U π S := ⟨_, rfl⟩
  rw [← hLe, ← hLB, ← hEp]
  have h3 : Ep ∘L LB = LB ∘L Ep := by
    rw [hLB, hEp]
    exact localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) hsep (fun p _ => hH p (heB p)) _
      fun _ hp g => (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm
  have h4 : Ep ∘L Ep = Ep := by
    rw [hEp]
    exact tailProjection_idem U S
  have h5 : Le ∘L LB = LB := by
    rw [hLe, hLB, localProd_comp_localProd μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) hsep ofPlace_act_comm (Finset.nodup_toList S) (fun p _ => hH p (he p))
      (fun p _ => hH p (heB p))]
    congr 1
    funext p
    rw [smulRight_mul_smulRight, hψw, one_smul]
  calc (Le ∘L Ep) ∘L (LB ∘L (Ep ∘L J)) = Le ∘L ((Ep ∘L LB) ∘L (Ep ∘L J)) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (Le ∘L LB) ∘L ((Ep ∘L Ep) ∘L J) := by
        rw [h3]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = LB ∘L (Ep ∘L J) := by rw [h4, h5]

open scoped Classical in
include hUc hirr hsep hψw he hunit in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- `Q ∘ D = D` for `D = unitTwist … B S J`, where the `B p` are `φ p`-twisted automorphisms of
the `ρ p` and `S ⊇ Ebad`: the twisted operators take values in `M₀`. -/
theorem unitProjection_comp_unitTwist
    (φ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p g x, B p (ρ p g x) = ρ p (φ p g) (B p x))
    {S : Finset (Langlands.Global.FinitePlace F)} (hS : Ebad ⊆ S) (J : E →L[ℂ] E) :
    unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L unitTwist U μp π hπn hπc hρ ψ w B S J =
      unitTwist U μp π hπn hπc hρ ψ w B S J :=
  unitProjection_comp_unitTwist_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit
    B (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (φ p) (B p) (hB p)) hS J

open scoped Classical in
include hirr hsep hψw he in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- The finite-stage operators for inverse intertwiners compose to the ordinary unit
projection at that stage. -/
theorem unitTwist_comp_unitTwist_of_localCovariance
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p, PreservesSmoothFiniteRank (ρ p) (B p))
    (hBs : ∀ p, PreservesSmoothFiniteRank (ρ p) (B p).symm)
    (S : Finset (Langlands.Global.FinitePlace F)) (J₁ J₂ : E →L[ℂ] E)
    (hJ₁ : ConjugatesLocalOperators μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) B J₁)
    (hJE : J₁ ∘L tailProjection U π S = tailProjection U π S ∘L J₁)
    (hJJ : J₁ ∘L J₂ = ContinuousLinearMap.id ℂ E) :
    unitTwist U μp π hπn hπc hρ ψ w B S J₁ ∘L
        unitTwist U μp π hπn hπc hρ ψ w (fun p => (B p).symm) S J₂ =
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
        (fun p => (ψ p).smulRight (w p)) ∘L tailProjection U π S := by
  have hH : ∀ p {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μp p) (ρ p) (hρ p).1 z := fun p _ hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz
  let z' : ∀ p, Module.End ℂ (V p) := fun p =>
    (ψ p ∘ₗ (B p).symm.symm.toLinearMap).smulRight (w p)
  have hz' : ∀ p, IsSmoothFiniteRank (ρ p) (z' p) := fun p =>
    (hBs p).smulRight_comp_symm (he p)
  have hy' : ∀ p, IsSmoothFiniteRank (ρ p)
      ((B p).toLinearMap ∘ₗ z' p ∘ₗ (B p).symm.toLinearMap) := fun p =>
    (hB p).1 (hz' p)
  have heB : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p ∘ₗ (B p).symm.toLinearMap).smulRight (w p)) :=
    fun p => (hB p).smulRight_comp_symm (he p)
  have h1 := localProd_intertwine μp π ιp hπn (continuous_ofPlace_orbit hπc)
    (fun p => (hρ p).1) J₁ (l := S.toList) (z := z') (fun p _ => hJ₁ p (z' p) (hz' p))
  have h3 := localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc)
    (fun p => (hρ p).1) hsep (l := S.toList) (fun p _ => hH p (hy' p)) (tailProjection U π S)
    fun _ hp g => (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm
  unfold unitTwist
  rw [comp_twist_comp h1 hJE h3 (tailProjection_idem U S), hJJ, ContinuousLinearMap.comp_id,
    localProd_comp_localProd μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) hsep ofPlace_act_comm (Finset.nodup_toList S) (fun p _ => hH p (heB p))
      (fun p _ => hH p (hy' p))]
  congr 2
  funext p
  ext v
  simp [z', LinearMap.smulRight_apply, hψw]

open scoped Classical in
include hirr hsep hψw he in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- Composition of twisted operators induced by a group automorphism. -/
theorem unitTwist_comp_unitTwist
    (φ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p g x, B p (ρ p g x) = ρ p (φ p g) (B p x))
    (S : Finset (Langlands.Global.FinitePlace F)) (J₁ J₂ : E →L[ℂ] E)
    (hJ₁ : ∀ p g, J₁ ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) (φ p g)) ∘L J₁)
    (hJE : J₁ ∘L tailProjection U π S = tailProjection U π S ∘L J₁)
    (hJJ : J₁ ∘L J₂ = ContinuousLinearMap.id ℂ E) :
    unitTwist U μp π hπn hπc hρ ψ w B S J₁ ∘L
        unitTwist U μp π hπn hπc hρ ψ w (fun p => (B p).symm) S J₂ =
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
        (fun p => (ψ p).smulRight (w p)) ∘L tailProjection U π S := by
  have hBs : ∀ p g x, (B p).symm (ρ p g x) = ρ p ((φ p).symm g) ((B p).symm x) := by
    intro p g x
    apply (B p).injective
    rw [(B p).apply_symm_apply, hB, ContinuousMulEquiv.apply_symm_apply, (B p).apply_symm_apply]
  exact unitTwist_comp_unitTwist_of_localCovariance U μp π hπn hπc hρ ψ w hirr hsep hψw he
    B (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (φ p) (B p) (hB p))
    (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (φ p).symm (B p).symm (hBs p))
    S J₁ J₂ (conjugatesLocalOperators_of_groupAutomorphism μp π hπn hπc hρ hirr hsep φ B hB J₁ hJ₁)
    hJE hJJ

open scoped Classical in
include hirr hsep he in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- The finite and tail operators in `unitTwist` commute with the archimedean action. -/
theorem unitTwist_ofInfinite_of_preservesSmoothFiniteRank
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p, PreservesSmoothFiniteRank (ρ p) (B p))
    (S : Finset (Langlands.Global.FinitePlace F)) (J : E →L[ℂ] E)
    (θinf : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G)
    (hJ : ∀ g, J ∘L π (ofInfinite F G g) = π (ofInfinite F G (θinf g)) ∘L J)
    (g : InfiniteAdelicGroupPoints F G) :
    unitTwist U μp π hπn hπc hρ ψ w B S J ∘L π (ofInfinite F G g) =
      π (ofInfinite F G (θinf g)) ∘L unitTwist U μp π hπn hπc hρ ψ w B S J := by
  have hH : ∀ p {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μp p) (ρ p) (hρ p).1 z := fun p _ hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz
  have heB : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p ∘ₗ (B p).symm.toLinearMap).smulRight (w p)) :=
    fun p => (hB p).smulRight_comp_symm (he p)
  unfold unitTwist
  obtain ⟨LB, hLB⟩ : ∃ L, L = localProd μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) S.toList
        (fun p => (ψ p ∘ₗ (B p).symm.toLinearMap).smulRight (w p)) := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = tailProjection U π S := ⟨_, rfl⟩
  rw [← hLB, ← hEp]
  have h1 : π (ofInfinite F G (θinf g)) ∘L LB = LB ∘L π (ofInfinite F G (θinf g)) := by
    rw [hLB]
    exact localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) hsep (fun p _ => hH p (heB p)) _
      fun p _ h => act_ofInfinite_comm π p h _
  have h2 : π (ofInfinite F G (θinf g)) ∘L Ep = Ep ∘L π (ofInfinite F G (θinf g)) := by
    rw [hEp]
    exact tailProjection_ofInfinite U hπn S _
  calc (LB ∘L (Ep ∘L J)) ∘L π (ofInfinite F G g)
      = LB ∘L (Ep ∘L (J ∘L π (ofInfinite F G g))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = LB ∘L ((Ep ∘L π (ofInfinite F G (θinf g))) ∘L J) := by
        rw [hJ]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (LB ∘L π (ofInfinite F G (θinf g))) ∘L (Ep ∘L J) := by
        rw [← h2]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by
        rw [← h1]
        simp only [ContinuousLinearMap.comp_assoc]

open scoped Classical in
include hirr hsep he in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- Let the `B p` be `φ p`-twisted automorphisms of the `ρ p`. If `J` intertwines the
archimedean action with its twist by `θinf`, so does the twisted operator `unitTwist … B S J`. -/
theorem unitTwist_ofInfinite (φ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (B : ∀ p, V p ≃ₗ[ℂ] V p) (hB : ∀ p g x, B p (ρ p g x) = ρ p (φ p g) (B p x))
    (S : Finset (Langlands.Global.FinitePlace F)) (J : E →L[ℂ] E)
    (θinf : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G)
    (hJ : ∀ g, J ∘L π (ofInfinite F G g) = π (ofInfinite F G (θinf g)) ∘L J)
    (g : InfiniteAdelicGroupPoints F G) :
    unitTwist U μp π hπn hπc hρ ψ w B S J ∘L π (ofInfinite F G g) =
      π (ofInfinite F G (θinf g)) ∘L unitTwist U μp π hπn hπc hρ ψ w B S J :=
  unitTwist_ofInfinite_of_preservesSmoothFiniteRank U μp π hπn hπc hρ ψ w hirr hsep he
    B (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (φ p) (B p) (hB p)) S J θinf hJ g

include hUc hψw hunit in
omit [LocallyOfFiniteType G.X.hom] in
/-- Let the `Aρ p` be `θ p`-twisted automorphisms of the `ρ p` and `Ebad' ⊇ Ebad`, with
`θ p x ∈ U p ↔ x ∈ U p` and `Aρ p (w p) = w p` for `p ∉ Ebad'`. Outside `Ebad'`, the twisted
rank-one endomorphism `(ψ p ∘ Aρ p⁻¹) ⊗ w p` is the untwisted one `ψ p ⊗ w p`. -/
theorem twistRankOne_eq
    (θ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (Aρ : ∀ p, V p ≃ₗ[ℂ] V p) (hA : ∀ p g x, Aρ p (ρ p g x) = ρ p (θ p g) (Aρ p x))
    {Ebad' : Finset (Langlands.Global.FinitePlace F)} (hsub' : Ebad ⊆ Ebad')
    (hUθ : ∀ p ∉ Ebad', ∀ x, θ p x ∈ U p ↔ x ∈ U p)
    (hAw : ∀ p ∉ Ebad', Aρ p (w p) = w p) {p : Langlands.Global.FinitePlace F}
    (hp : p ∉ Ebad') :
    (ψ p ∘ₗ (Aρ p).symm.toLinearMap).smulRight (w p) = (ψ p).smulRight (w p) := by
  have hpb : p ∉ Ebad := fun h => hp (hsub' h)
  have h0 := isRankOneAt_of_eq_heckeAction (μp p) (hρ p).1 (U p) (hUc p) (hψw p) (hunit p hpb)
  have h1 := h0.comp_symm (θ p) (Aρ p) (hA p) (hUθ p hp)
  have hAw' : (Aρ p).symm (w p) = w p := by
    rw [LinearEquiv.symm_apply_eq, hAw p hp]
  rw [← smulRight_mul_heckeAction (μp p) (hρ p).1 (U p) (hUc p) h1, ← hunit p hpb,
    smulRight_mul_smulRight, LinearMap.comp_apply, LinearEquiv.coe_coe, hAw', hψw, one_smul]

/-- Restriction of the normalized finite-stage twisted operator to the unit space. -/
def unitTwistAction_of_preservesSmoothFiniteRank
    (Aρ : ∀ p, V p ≃ₗ[ℂ] V p) (hA : ∀ p, PreservesSmoothFiniteRank (ρ p) (Aρ p))
    {Ebad' : Finset (Langlands.Global.FinitePlace F)} (hsub' : Ebad ⊆ Ebad') (I : E →L[ℂ] E) :
    unitSpace U μp π hπn hπc hρ Ebad ψ w →L[ℂ] unitSpace U μp π hπn hπc hρ Ebad ψ w :=
  unitCompress U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he
    (unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I)
    (unitProjection_comp_unitTwist_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w
      hirr hsep hψw he hunit Aρ hA hsub' I)

/-- The archimedean twisted intertwiner `Ainf`: the restriction to `M₀` of
`D = (∏_{p ∈ Ebad'} Y_p ((ψ p ∘ Aρ p⁻¹) ⊗ w p)) ∘ E_{Ebad'} ∘ I`. -/
def unitTwistAction
    (θ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (Aρ : ∀ p, V p ≃ₗ[ℂ] V p) (hA : ∀ p g x, Aρ p (ρ p g x) = ρ p (θ p g) (Aρ p x))
    {Ebad' : Finset (Langlands.Global.FinitePlace F)} (hsub' : Ebad ⊆ Ebad') (I : E →L[ℂ] E) :
    unitSpace U μp π hπn hπc hρ Ebad ψ w →L[ℂ] unitSpace U μp π hπn hπc hρ Ebad ψ w :=
  unitTwistAction_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he
    hunit Aρ (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (θ p) (Aρ p) (hA p)) hsub' I

omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem unitTwistAction_apply
    (θ : ∀ p, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
    (Aρ : ∀ p, V p ≃ₗ[ℂ] V p) (hA : ∀ p g x, Aρ p (ρ p g x) = ρ p (θ p g) (Aρ p x))
    {Ebad' : Finset (Langlands.Global.FinitePlace F)} (hsub' : Ebad ⊆ Ebad') (I : E →L[ℂ] E)
    (m : unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    (unitTwistAction U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit θ Aρ hA hsub' I m :
      E) = unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I m := rfl

open scoped Classical in
/-- The trace calculation uses finite operator conjugation and equality of the normalized
rank-one maps outside the enlarged exceptional set. -/
theorem exists_unitTwistedTrace_factorization_of_localCovariance
    (I : E →L[ℂ] E) (Aρ : ∀ p, V p ≃ₗ[ℂ] V p)
    (hA : ∀ p, PreservesSmoothFiniteRank (ρ p) (Aρ p))
    (hI : ConjugatesLocalOperators μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) Aρ I)
    {Ebad' : Finset (Langlands.Global.FinitePlace F)} (hsub' : Ebad ⊆ Ebad')
    (hRankOne : ∀ p ∉ Ebad',
      (ψ p ∘ₗ (Aρ p).symm.toLinearMap).smulRight (w p) = (ψ p).smulRight (w p))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : AdelicGroupPoints F G, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure] (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad' ⊆ places →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
        IsTraceClass (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) →
        ∀ (fs : ∀ p : Langlands.Global.FinitePlace F,
            SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
          (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, fs p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : AdelicGroupPoints F G |
                ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
          IsTraceClass (Langlands.Analysis.integratedIsometricAction ν π hπn
            (fun x => (hπc x).aestronglyMeasurable) _ hf ∘L I) ∧
          operatorTrace (Langlands.Analysis.integratedIsometricAction ν π hπn
              (fun x => (hπc x).aestronglyMeasurable) _ hf ∘L I) =
            (κ : ℂ) * operatorTrace
                (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf ∘L
                  unitTwistAction_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit Aρ hA
                    hsub' I) *
              ∏ p ∈ places, Langlands.BaseChange.twistedDistribution (μp p) (ρ p) (hρ p)
                (Aρ p).toLinearMap (fs p) := by
  obtain ⟨κ, hκ, hsplit⟩ := exists_localProd_split U hUc μp π hπn hπc hρ Ebad hsep hint hev μinf ν
    hμU
  refine ⟨κ, hκ, fun places hsub finf hfinf hσf fs hf => ?_⟩
  have hsubE : Ebad ⊆ places := hsub'.trans hsub
  have hop := hsplit places hsubE finf hfinf fs hf
  have hcont := continuous_ofPlace_orbit (F := F) (G := G) hπc
  have hcomm := ofPlace_act_comm (F := F) (G := G) (π := π)
  have hρs : ∀ p, IsSmooth (ρ p) := fun p => (hρ p).1
  have hH : ∀ p {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μp p) (ρ p) (hρs p) z := fun p _ hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz
  have hl : places.toList.Nodup := Finset.nodup_toList places
  have hy : ∀ p, IsSmoothFiniteRank (ρ p) (Hecke.integratedAction (μp p) (ρ p) (hρ p).1 (fs p)) :=
    fun p => isSmoothFiniteRank_integratedAction (μp p) (hρ p).1 (fs p)
  let e' : ∀ p, Module.End ℂ (V p) := fun p =>
    (ψ p ∘ₗ (Aρ p).symm.toLinearMap).smulRight (w p)
  have heB : ∀ p, IsSmoothFiniteRank (ρ p) (e' p) := fun p =>
    (hA p).smulRight_comp_symm (he p)
  obtain ⟨X, hX⟩ : ∃ X, X = archIntegrated π hπn hπc μinf finf hfinf := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = tailProjection U π places := ⟨_, rfl⟩
  rw [← hX, ← hEp] at hop
  have hXp : ∀ p (g : PlaceGroupPoints F G (.inr p)),
      X ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) g) ∘L X := fun p g => by
    rw [hX]
    exact archIntegrated_ofPlace π hπn hπc μinf finf hfinf p g
  have hEpp : ∀ p ∈ places.toList, ∀ g : PlaceGroupPoints F G (.inr p),
      Ep ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) g) ∘L Ep := fun p hp g => by
    rw [hEp]
    exact (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm
  -- apply the list trace formula to `L = π(finf) ∘ E_places ∘ I`
  obtain ⟨hTCy, htr⟩ := localProd_trace_of_preservesSmoothFiniteRank μp π ιp hπn hcont hρ
    hirr hsep hcomm Aρ hA hψw he
    (fun p => ⟨(Character.finiteRankIntegratedAction (μp p) (ρ p) (hρ p) (fs p)).val.comp
        (Aρ p).toLinearMap,
      (Character.finiteRankIntegratedAction (μp p) (ρ p) (hρ p) (fs p)).property.comp_right _⟩)
    places.toList (fun p _ => hy p) (fun p _ => rfl) hl ((X ∘L Ep) ∘L I)
    (fun p hp z hz => by
      have hz2 := hH p ((hA p).1 hz)
      obtain ⟨Yz, hYz⟩ : ∃ Y, Y = localOperator (μp p) π (ιp p) hπn (hcont p) (hρs p) z :=
        ⟨_, rfl⟩
      obtain ⟨Yz', hYz'⟩ : ∃ Y, Y = localOperator (μp p) π (ιp p) hπn (hcont p) (hρs p)
          ((Aρ p).toLinearMap ∘ₗ z ∘ₗ (Aρ p).symm.toLinearMap) := ⟨_, rfl⟩
      have h0 : I ∘L Yz = Yz' ∘L I := by
        rw [hYz, hYz']
        exact hI p z hz
      have h1 : X ∘L Yz' = Yz' ∘L X := by
        rw [hYz']
        exact localOperator_commute (μp p) π (ιp p) hπn (hcont p) (hρs p) (hsep p) hz2 X (hXp p)
      have h2 : Ep ∘L Yz' = Yz' ∘L Ep := by
        rw [hYz']
        exact localOperator_commute (μp p) π (ιp p) hπn (hcont p) (hρs p) (hsep p) hz2 Ep
          (hEpp p hp)
      change ((X ∘L Ep) ∘L I) ∘L localOperator (μp p) π (ιp p) hπn (hcont p) (hρs p) z =
        localOperator (μp p) π (ιp p) hπn (hcont p) (hρs p)
          ((Aρ p).toLinearMap ∘ₗ z ∘ₗ (Aρ p).symm.toLinearMap) ∘L ((X ∘L Ep) ∘L I)
      rw [← hYz, ← hYz']
      calc ((X ∘L Ep) ∘L I) ∘L Yz = X ∘L (Ep ∘L (I ∘L Yz)) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = X ∘L ((Ep ∘L Yz') ∘L I) := by
            rw [h0]
            simp only [ContinuousLinearMap.comp_assoc]
        _ = (X ∘L Yz') ∘L (Ep ∘L I) := by
            rw [h2]
            simp only [ContinuousLinearMap.comp_assoc]
        _ = Yz' ∘L ((X ∘L Ep) ∘L I) := by
            rw [h1]
            simp only [ContinuousLinearMap.comp_assoc])
    (fun z hz => by
      rw [← ContinuousLinearMap.comp_assoc]
      apply isTraceClass_precomp
      rw [hX, hEp]
      exact isTraceClass_localProd_comp U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit μinf
        finf hfinf hσf hsubE z hz)
  -- identify the remaining trace with the archimedean twisted trace
  have hzu : ∀ p ∈ places, p ∉ Ebad' → e' p = Hecke.heckeAction (μp p) (ρ p) (hρs p)
      (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)) := fun p _ hp => by
    dsimp only [e']
    rw [hRankOne p hp, hunit p (fun h => hp (hsub' h))]
  obtain ⟨Le', hLe'⟩ : ∃ L, L = localProd μp π ιp hπn hcont hρs places.toList e' := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I := ⟨_, rfl⟩
  have hcollapse : Le' ∘L Ep ∘L I = B := by
    rw [hLe', hEp, hB, ← ContinuousLinearMap.comp_assoc,
      localProd_comp_tailProjection_of_subset U hUc μp hπn hπc hρs hsep hsub
        (fun p _ => hH p (heB p)) hzu]
    unfold unitTwist
    simp only [ContinuousLinearMap.comp_assoc]
    rfl
  have hXc : X ∘L Le' = Le' ∘L X := by
    rw [hX, hLe']
    exact localProd_commute_of_commute μp π ιp hπn hcont hρs hsep (fun p _ => hH p (heB p)) _
      fun p _ g => archIntegrated_ofPlace π hπn hπc μinf finf hfinf p g
  have hlast : operatorTrace (Le' ∘L ((X ∘L Ep) ∘L I)) =
      operatorTrace (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf ∘L
        unitTwistAction_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit Aρ hA hsub' I) := by
    have h1 : Le' ∘L ((X ∘L Ep) ∘L I) = X ∘L B := by
      rw [← hcollapse]
      calc Le' ∘L ((X ∘L Ep) ∘L I) = (Le' ∘L X) ∘L (Ep ∘L I) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = X ∘L (Le' ∘L Ep ∘L I) := by
            rw [← hXc]
            simp only [ContinuousLinearMap.comp_assoc]
    rw [h1, hX, hB]
    exact (trace_archIntegrated_comp U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he μinf finf hfinf
      hσf _ (unitProjection_comp_unitTwist_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ
        Ebad ψ w hirr hsep hψw he hunit Aρ hA hsub' I)).2
  rw [← hLe', hlast] at htr
  rw [hop, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
  refine ⟨isTraceClass_smul _ _ hTCy, ?_⟩
  rw [operatorTrace_smul _ _ hTCy, htr, Finset.prod_map_toList]
  simp only [Langlands.BaseChange.twistedDistribution_apply]
  ring

section TwistData

variable (Tw : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
  (θ : ∀ v, PlaceGroupPoints F G (.inr v) ≃ₜ* PlaceGroupPoints F G (.inr v))
  (θinf : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G)
  (hθ : ∀ v g, atPlace F G (.inr v) (Tw g) = θ v (atPlace F G (.inr v) g))
  (hθof : ∀ v x, Tw (ofPlace F G (.inr v) x) = ofPlace F G (.inr v) (θ v x))
  (hθinf : ∀ g, infinite F G (Tw g) = θinf (infinite F G g))
  (hθofinf : ∀ x, Tw (ofInfinite F G x) = ofInfinite F G (θinf x))
  (I Iinv : E →L[ℂ] E) (hIn : ∀ x, ‖I x‖ = ‖x‖) (hIinv : ∀ x, I (Iinv x) = x)
  (hIinv' : ∀ x, Iinv (I x) = x) (hI : ∀ a, I ∘L π a = π (Tw a) ∘L I)
  (Aρ : ∀ p, V p ≃ₗ[ℂ] V p) (hA : ∀ p g x, Aρ p (ρ p g x) = ρ p (θ p g) (Aρ p x))
  {Ebad' : Finset (Langlands.Global.FinitePlace F)} (hsub' : Ebad ⊆ Ebad')
  (hUθ : ∀ p ∉ Ebad', ∀ x, θ p x ∈ U p ↔ x ∈ U p)

include hθ hθinf hUθ in
omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem twist_mem_compactTail_iff {S : Finset (Langlands.Global.FinitePlace F)}
    (hS : Ebad' ⊆ S) (k : Adeles) : Tw k ∈ compactTail U S ↔ k ∈ compactTail U S :=
  mem_compactTail_twist_iff U S Tw.toMonoidHom (fun v => (θ v).toMulEquiv) θinf hθ hθinf
    (fun v hv => hUθ v fun h => hv (hS h)) k

include hθ hθinf hUθ hIn hIinv hI in
omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem twist_comp_tailProjection {S : Finset (Langlands.Global.FinitePlace F)}
    (hS : Ebad' ⊆ S) : I ∘L tailProjection U π S = tailProjection U π S ∘L I :=
  tailProjection_twist U S Tw (twist_mem_compactTail_iff U Tw θ θinf hθ hθinf hUθ hS) I Iinv hIn
    hIinv hI

include hθ hθinf hUθ hIn hIinv hIinv' hI in
omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  LocallyCompactSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem twistInv_comp_tailProjection {S : Finset (Langlands.Global.FinitePlace F)}
    (hS : Ebad' ⊆ S) : Iinv ∘L tailProjection U π S = tailProjection U π S ∘L Iinv := by
  have hIinvn : ∀ x, ‖Iinv x‖ = ‖x‖ := fun x => by rw [← hIn, hIinv]
  have hIinvπ : ∀ a, Iinv ∘L π a = π (Tw.symm a) ∘L Iinv := fun a => by
    ext x
    change Iinv (π a x) = π (Tw.symm a) (Iinv x)
    have h := congrArg (fun T : E →L[ℂ] E => T (Iinv x)) (hI (Tw.symm a))
    simp only [ContinuousLinearMap.comp_apply, MulEquiv.apply_symm_apply, hIinv] at h
    rw [← h, hIinv']
  refine tailProjection_twist U S Tw.symm (fun k => ?_) Iinv I hIinvn hIinv' hIinvπ
  rw [← twist_mem_compactTail_iff U Tw θ θinf hθ hθinf hUθ hS, MulEquiv.apply_symm_apply]

include hθof hθinf hθ hUθ hIn hIinv hIinv' hI in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- `Ainf` is bijective, with inverse the restriction of
`(∏_{p ∈ Ebad'} Y_p ((ψ p ∘ Aρ p) ⊗ w p)) ∘ E_{Ebad'} ∘ I⁻¹`. -/
theorem unitTwistAction_bijective :
    Function.Bijective
      (unitTwistAction U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit θ Aρ hA hsub' I) := by
  have hAs : ∀ p g x, (Aρ p).symm (ρ p g x) = ρ p ((θ p).symm g) ((Aρ p).symm x) := by
    intro p g x
    apply (Aρ p).injective
    rw [(Aρ p).apply_symm_apply, hA, ContinuousMulEquiv.apply_symm_apply,
      (Aρ p).apply_symm_apply]
  have hIp : ∀ p g, I ∘L π (ofPlace F G (.inr p) g) = π (ofPlace F G (.inr p) (θ p g)) ∘L I :=
    fun p g => by rw [hI, hθof]
  have hIinvp : ∀ p g, Iinv ∘L π (ofPlace F G (.inr p) g) =
      π (ofPlace F G (.inr p) ((θ p).symm g)) ∘L Iinv := fun p g => by
    ext x
    change Iinv (π (ofPlace F G (.inr p) g) x) = π (ofPlace F G (.inr p) ((θ p).symm g)) (Iinv x)
    have h := congrArg (fun T : E →L[ℂ] E => T (Iinv x)) (hIp p ((θ p).symm g))
    simp only [ContinuousLinearMap.comp_apply, ContinuousMulEquiv.apply_symm_apply, hIinv] at h
    rw [← h, hIinv']
  have hQ := unitProjection_eq_of_subset U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hsub'
  let Dinv := unitCompress U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he
    (unitTwist U μp π hπn hπc hρ ψ w (fun p => (Aρ p).symm) Ebad' Iinv)
    (unitProjection_comp_unitTwist U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit
      (fun p => (θ p).symm) (fun p => (Aρ p).symm) hAs hsub' Iinv)
  have h1 := unitTwist_comp_unitTwist U μp π hπn hπc hρ ψ w hirr hsep hψw he θ Aρ hA Ebad' I Iinv
    hIp (twist_comp_tailProjection U π Tw θ θinf hθ hθinf I Iinv hIn hIinv hI hUθ subset_rfl)
    (by ext x; exact hIinv x)
  have h2 := unitTwist_comp_unitTwist U μp π hπn hπc hρ ψ w hirr hsep hψw he
    (fun p => (θ p).symm) (fun p => (Aρ p).symm) hAs Ebad' Iinv I hIinvp
    (twistInv_comp_tailProjection U π Tw θ θinf hθ hθinf I Iinv hIn hIinv hIinv' hI hUθ subset_rfl)
    (by ext x; exact hIinv' x)
  rw [hQ] at h1 h2
  refine Function.bijective_iff_has_inverse.mpr ⟨Dinv, fun m => ?_, fun m => ?_⟩
  · apply Subtype.ext
    change unitTwist U μp π hπn hπc hρ ψ w (fun p => (Aρ p).symm) Ebad' Iinv
      (unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I m) = m
    rw [← ContinuousLinearMap.comp_apply]
    change (unitTwist U μp π hπn hπc hρ ψ w (fun p => (Aρ p).symm) Ebad' Iinv ∘L
      unitTwist U μp π hπn hπc hρ ψ w (fun p => (Aρ p).symm.symm) Ebad' I) m = m
    rw [h2]
    exact unitProjection_apply_of_mem U μp π hπn hπc hρ Ebad ψ w m.2
  · apply Subtype.ext
    change unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I
      (unitTwist U μp π hπn hπc hρ ψ w (fun p => (Aρ p).symm) Ebad' Iinv m) = m
    rw [← ContinuousLinearMap.comp_apply, h1]
    exact unitProjection_apply_of_mem U μp π hπn hπc hρ Ebad ψ w m.2

include hθofinf hI in
omit [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
/-- `Ainf` is a `θinf`-twisted intertwiner of the archimedean action. -/
theorem unitTwistAction_intertwine (g : InfiniteAdelicGroupPoints F G)
    (m : unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    unitTwistAction U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit θ Aρ hA hsub' I
        (unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he g m) =
      unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he (θinf g)
        (unitTwistAction U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit θ Aρ hA hsub' I
          m) := by
  apply Subtype.ext
  change unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I (π (ofInfinite F G g) m) =
    π (ofInfinite F G (θinf g)) (unitTwist U μp π hπn hπc hρ ψ w Aρ Ebad' I m)
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    unitTwist_ofInfinite U μp π hπn hπc hρ ψ w hirr hsep he θ Aρ hA Ebad' I θinf
      (fun g => by rw [hI, hθofinf]) g]

open scoped Classical in
include hθof hI hUθ in
/-- **Twisted trace factorization with unit tails.** Make the hypotheses of
`exists_unitTrace_factorization` (`U` uniformly integral, every adelic point in `U v` at almost
all `v`, `μp p (U p) = 1` for `p ∉ Ebad`, Haar measures `μinf` and `ν`), keep the twist data of
this section, and assume `Aρ p (w p) = w p` for `p ∉ Ebad'`. Then there is
`κ > 0` such that for all finite sets
`places ⊇ Ebad'`, all integrable `finf` with `σ(finf)` trace class and all test functions `fs p`
for which `f` below is `ν`-integrable, the composite `π(f) ∘ I` of the
integrated operator of
`f(g) = finf (g_∞) · ∏_{p ∈ places} fs p (g_p) · 1[g_v ∈ U v for v ∉ places]` with `I` is trace
class with trace `κ · tr (σ(finf) ∘ Ainf) · ∏_{p ∈ places} tr (ρ p (fs p) ∘ Aρ p)`. -/
theorem exists_unitTwistedTrace_factorization
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : AdelicGroupPoints F G, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure] (hμU : ∀ p ∉ Ebad, μp p (U p) = 1)
    (hAw : ∀ p ∉ Ebad', Aρ p (w p) = w p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad' ⊆ places →
      ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
        IsTraceClass (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) →
        ∀ (fs : ∀ p : Langlands.Global.FinitePlace F,
            SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
          (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, fs p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : AdelicGroupPoints F G |
                ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
          IsTraceClass (Langlands.Analysis.integratedIsometricAction ν π hπn
            (fun x => (hπc x).aestronglyMeasurable) _ hf ∘L I) ∧
          operatorTrace (Langlands.Analysis.integratedIsometricAction ν π hπn
              (fun x => (hπc x).aestronglyMeasurable) _ hf ∘L I) =
            (κ : ℂ) * operatorTrace
                (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf ∘L
                  unitTwistAction U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit θ Aρ hA
                    hsub' I) *
              ∏ p ∈ places, Langlands.BaseChange.twistedDistribution (μp p) (ρ p) (hρ p)
                (Aρ p).toLinearMap (fs p) :=
  exists_unitTwistedTrace_factorization_of_localCovariance U hUc μp π hπn hπc hρ Ebad ψ w
    hirr hsep hψw he hunit I Aρ
    (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (θ p) (Aρ p) (hA p))
    (conjugatesLocalOperators_of_groupAutomorphism μp π hπn hπc hρ hirr hsep θ Aρ hA I
      (fun p g => by rw [hI, hθof])) hsub'
    (fun p hp => twistRankOne_eq U hUc μp hρ Ebad ψ w hψw hunit θ Aρ hA hsub' hUθ hAw hp)
    hint hev μinf ν hμU

end TwistData

end Twisted

end Langlands.TraceFormula.RestrictedTensor
