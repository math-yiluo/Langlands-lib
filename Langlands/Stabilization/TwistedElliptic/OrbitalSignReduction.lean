import Langlands.Stabilization.TwistedElliptic.OrbitalSignReductionStatement
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormExistenceProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.KillingPositiveIndexTransport

/-! # Reduction of the orbital sign statement to its local and global inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison

universe u

local instance finiteCompletionCharZero {F : Type u} [Field F] [NumberField F]
    (v : Global.FinitePlace F) : CharZero (FiniteCompletion F v) :=
  charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective

local instance realCompletionCharZero {F : Type u} [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F) : CharZero w.Completion :=
  charZero_of_injective_algebraMap (algebraMap F w.Completion).injective

namespace OrbitalSign

section Local

variable {K : Type u} [Field K] [CharZero K]

/-- Finite-place signs agree for isomorphic neutral components. -/
theorem HasFiniteSign.eq_of_iso (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    {H H' : GroupScheme (Spec (CommRingCat.of K))} {a : H ≅ H} {y : rationalPoints H}
    {a' : H' ≅ H'} {y' : rationalPoints H'} {e e' : ℤˣ}
    (h : HasFiniteSign a y e) (h' : HasFiniteSign a' y' e')
    (hiso : ∀ (hH : IsConnectedReductive H) (hH' : IsConnectedReductive H'),
      Nonempty (neutral a y hH ≅ neutral a' y' hH')) : e = e' := by
  obtain ⟨hH, -, hN, q, rfl⟩ := h
  obtain ⟨hH', -, -, q', rfl⟩ := h'
  obtain ⟨i⟩ := hiso hH hH'
  obtain ⟨j⟩ := hQU hN ⟨i⟩ q q'
  simp only [kottwitzRankSign, splitRank_eq_of_iso j, splitRank_eq_of_iso i]

/-- Real-place signs agree for isomorphic neutral components. -/
theorem HasRealSign.eq_of_iso (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    {H H' : GroupScheme (Spec (CommRingCat.of K))} {a : H ≅ H} {y : rationalPoints H}
    {a' : H' ≅ H'} {y' : rationalPoints H'} {φ : K ≃+* ℝ} {e e' : ℤˣ}
    (h : HasRealSign a y φ e) (h' : HasRealSign a' y' φ e')
    (hiso : ∀ (hH : IsConnectedReductive H) (hH' : IsConnectedReductive H'),
      Nonempty (neutral a y hH ≅ neutral a' y' hH')) : e = e' := by
  obtain ⟨hH, -, hN, q, hq, rfl⟩ := h
  obtain ⟨hH', -, hN', q', hq', rfl⟩ := h'
  obtain ⟨i⟩ := hiso hH hH'
  obtain ⟨j⟩ := hQU hN ⟨i⟩ q q'
  have := hN.isAffineHom
  have := hN'.isAffineHom
  have := hq
  have := hq'
  rw [killingPositiveIndex_eq_of_iso j, killingPositiveIndex_eq_of_iso i]

/-- A finite-place sign is Kottwitz's rank sign of any group isomorphic to the neutral
component. -/
theorem HasFiniteSign.eq_kottwitzRankSign (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    {H : GroupScheme (Spec (CommRingCat.of K))} {a : H ≅ H} {y : rationalPoints H} {e : ℤˣ}
    (h : HasFiniteSign a y e) {M : GroupScheme (Spec (CommRingCat.of K))}
    (hM : IsConnectedReductive M) (q : QuasiSplitInnerForm M)
    (hiso : ∀ hH : IsConnectedReductive H, Nonempty (M ≅ neutral a y hH)) :
    e = kottwitzRankSign q := by
  obtain ⟨hH, -, -, q', rfl⟩ := h
  obtain ⟨i⟩ := hiso hH
  obtain ⟨j⟩ := hQU hM ⟨i⟩ q q'
  simp only [kottwitzRankSign, splitRank_eq_of_iso j, splitRank_eq_of_iso i]

/-- A real-place sign is Kottwitz's real sign of any group whose extension of scalars is
isomorphic to the neutral component. -/
theorem HasRealSign.eq_kottwitzRealSign (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    {k : Type u} [Field k] [Algebra k K] {N : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom N.X.hom] [LocallyOfFiniteType N.X.hom]
    (hM : IsConnectedReductive (baseChangeField N K)) (q : QuasiSplitInnerForm (baseChangeField N K))
    [IsAffineHom q.model.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of K))} {a : H ≅ H} {y : rationalPoints H}
    {φ : K ≃+* ℝ} {e : ℤˣ} (h : HasRealSign a y φ e)
    (hiso : ∀ hH : IsConnectedReductive H, Nonempty (baseChangeField N K ≅ neutral a y hH)) :
    e = kottwitzRealSign N K φ q := by
  obtain ⟨hH, -, hN, q', hq', rfl⟩ := h
  obtain ⟨i⟩ := hiso hH
  obtain ⟨j⟩ := hQU hM ⟨i⟩ q q'
  have := hN.isAffineHom
  have := hM.isAffineHom
  have := hq'
  rw [kottwitzRealSign, killingPositiveIndex_eq_of_iso j,
    ← killingPositiveIndex_baseChangeField N K, killingPositiveIndex_eq_of_iso i]

/-- Existence of a finite-place sign for a quasi-semisimple point. -/
theorem exists_hasFiniteSign (hNR : NeutralReductiveStatement.{u})
    {H : GroupScheme (Spec (CommRingCat.of K))} (hH : IsConnectedReductive H) {a : H ≅ H}
    {y : rationalPoints H} (hq : IsQuasiSemisimple a y) : ∃ e, HasFiniteSign a y e := by
  have hN := hNR hH a y hq
  obtain ⟨q⟩ := quasiSplitInnerFormExistence K _ hN
  exact ⟨_, hH, hq, hN, q, rfl⟩

/-- Existence of a real-place sign for a quasi-semisimple point. -/
theorem exists_hasRealSign (hNR : NeutralReductiveStatement.{u})
    {H : GroupScheme (Spec (CommRingCat.of K))} (hH : IsConnectedReductive H) {a : H ≅ H}
    {y : rationalPoints H} (hq : IsQuasiSemisimple a y) (φ : K ≃+* ℝ) :
    ∃ e, HasRealSign a y φ e := by
  have hN := hNR hH a y hq
  obtain ⟨q⟩ := quasiSplitInnerFormExistence K _ hN
  exact ⟨_, hH, hq, hN, q, q.isQuasiSplit.isConnectedReductive.isAffineHom, rfl⟩

end Local

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Two adelic points whose neutral components are isomorphic at every finite and real place
have the same signs. -/
theorem hasSign_eq_of_neutralIso (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    (hG : IsConnectedReductive G) {θ : G ≅ G} {δ δ' : AdelicGroupPoints F G} {e e' : ℤˣ}
    (h : HasSign θ δ e) (h' : HasSign θ δ' e')
    (hf : ∀ v, FiniteNeutralIso hG θ δ δ' v) (hr : ∀ w, RealNeutralIso hG θ δ δ' w) :
    e = e' := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := h
  obtain ⟨a', b', ha', hb', -, rfl⟩ := h'
  have hab : a = a' := funext fun v =>
    HasFiniteSign.eq_of_iso hQU (ha v) (ha' v) (fun _ _ => hf v)
  have hbb : b = b' := funext fun w =>
    HasRealSign.eq_of_iso hQU (hb w) (hb' w) (fun _ _ => hr w)
  rw [hab, hbb]

/-- Signs of an adelic point are unique. -/
theorem hasSign_unique (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    (hG : IsConnectedReductive G) {θ : G ≅ G} {δ : AdelicGroupPoints F G} {e e' : ℤˣ}
    (h : HasSign θ δ e) (h' : HasSign θ δ e') : e = e' :=
  hasSign_eq_of_neutralIso hQU hG h h' (fun _ => ⟨Iso.refl _⟩) (fun _ => ⟨Iso.refl _⟩)

/-- Existence of signs at a locally quasi-semisimple adelic point whose finite-place signs are
almost all trivial. -/
theorem exists_hasSign (hNR : NeutralReductiveStatement.{u}) (hG : IsConnectedReductive G)
    {θ : G ≅ G} {δ : AdelicGroupPoints F G} (hq : IsLocallyQuasiSemisimple θ δ)
    (hfin : ∀ a : Global.FinitePlace F → ℤˣ, (∀ v, finite θ δ v (a v)) → {v | a v ≠ 1}.Finite) :
    ∃ e, HasSign θ δ e := by
  choose a ha using fun v : Global.FinitePlace F =>
    exists_hasFiniteSign hNR (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v)))
      (hq.1 v)
  choose b hb using fun w : {w : NumberField.InfinitePlace F // w.IsReal} =>
    exists_hasRealSign hNR (hG.baseChange_fieldPoint (baseMap F w.val.Completion)) (hq.2 w)
      (InfinitePlace.Completion.ringEquivRealOfIsReal w.property)
  exact ⟨_, a, b, ha, hb, hfin a ha, rfl⟩

end OrbitalSign

open OrbitalSign

/-- **Reduction of `OrbitalSignStatement`.** Kottwitz's product formula, Steinberg's
reductivity theorem for quasi-semisimple twisted centralizers, uniqueness of quasi-split inner
forms over fields and the local behaviour of the endpoints of stable adelic cosets imply the
existence, invariance and rational reciprocity of the orbital sign. -/
theorem orbitalSignStatement_of_inputs (hK : KottwitzSignProductFormulaStatement.{u})
    (hNR : NeutralReductiveStatement.{u}) (hQU : QuasiSplitInnerFormModelUniqueStatement.{u})
    (hEL : AdelicEndpointLocalStatement.{u}) : OrbitalSignStatement.{u} := by
  intro F _ _ G hG θ p hqp
  obtain ⟨⟨hlocp, hbcf, hbcr⟩, hend⟩ := hEL hG θ p hqp
  -- The neutral component over `F` and Kottwitz's product formula for it.
  have hN : IsConnectedReductive (neutral θ p hG) := hNR hG θ p hqp
  have := hN.isAffineHom
  have : LocallyOfFiniteType (neutral θ p hG).X.hom := by
    have := hN.smooth
    infer_instance
  have hNv : ∀ v : Global.FinitePlace F,
      IsConnectedReductive (baseChangeField (neutral θ p hG) (FiniteCompletion F v)) :=
    fun v => hN.baseChange_fieldPoint _
  have hNw : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
      IsConnectedReductive (baseChangeField (neutral θ p hG) w.val.Completion) :=
    fun w => hN.baseChange_fieldPoint _
  let qf : ∀ v : Global.FinitePlace F,
      QuasiSplitInnerForm (baseChangeField (neutral θ p hG) (FiniteCompletion F v)) :=
    fun v => Classical.choice (quasiSplitInnerFormExistence _ _ (hNv v))
  let qr : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
      QuasiSplitInnerForm (baseChangeField (neutral θ p hG) w.val.Completion) :=
    fun w => Classical.choice (quasiSplitInnerFormExistence _ _ (hNw w))
  have hqr : ∀ w, IsAffineHom (qr w).model.X.hom :=
    fun w => (qr w).isQuasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨hfinK, hprodK⟩ := hK F (neutral θ p hG) hN qf qr hqr
  -- The local signs at `p` are Kottwitz's signs of the neutral component.
  have hpf : ∀ v e, finite θ (adelicPoint p) v e → e = kottwitzRankSign (qf v) := by
    intro v e he
    exact HasFiniteSign.eq_kottwitzRankSign hQU he (hNv v) (qf v) (fun _ => hbcf v)
  have hpr : ∀ w e, real θ (adelicPoint p) w e →
      e = (haveI := hqr w
        kottwitzRealSign (neutral θ p hG) w.val.Completion
          (InfinitePlace.Completion.ringEquivRealOfIsReal w.property) (qr w)) := by
    intro w e he
    have := hqr w
    exact HasRealSign.eq_kottwitzRealSign hQU (hNw w) (qr w) he (fun _ => hbcr w)
  -- Existence of local signs at `p`.
  have hexf : ∀ v, ∃ e, finite θ (adelicPoint p) v e := fun v =>
    exists_hasFiniteSign hNR (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v)))
      (hlocp.1 v)
  have hexr : ∀ w, ∃ e, real θ (adelicPoint p) w e := fun w =>
    exists_hasRealSign hNR (hG.baseChange_fieldPoint (baseMap F w.val.Completion)) (hlocp.2 w)
      (InfinitePlace.Completion.ringEquivRealOfIsReal w.property)
  -- Rational reciprocity.
  have hp1 : HasSign θ (adelicPoint p) 1 := by
    refine ⟨fun v => kottwitzRankSign (qf v), fun w => (haveI := hqr w
      kottwitzRealSign (neutral θ p hG) w.val.Completion
        (InfinitePlace.Completion.ringEquivRealOfIsReal w.property) (qr w)), ?_, ?_, hfinK,
      hprodK.symm⟩
    · intro v
      obtain ⟨e, he⟩ := hexf v
      rw [hpf v e he] at he
      exact he
    · intro w
      obtain ⟨e, he⟩ := hexr w
      rw [hpr w e he] at he
      exact he
  refine ⟨⟨1, hp1, fun e he => hasSign_unique hQU hG he hp1⟩, hp1, ?_⟩
  -- The same finite support argument applies to every endpoint, including translates.
  have hex : ∀ (c : AdelicCoset (stableι hG θ p)) (δ : AdelicGroupPoints F G),
      c.HasEndpoint θ p δ → ∃ e, HasSign θ δ e := by
    intro c δ hδ
    obtain ⟨hlocδ, hfinδ⟩ := (hend c δ hδ).1
    refine exists_hasSign hNR hG hlocδ fun a ha => ?_
    refine (hfinδ.union hfinK).subset fun v hv => ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨hiso, hk⟩ := hnot
    obtain ⟨e, he⟩ := hexf v
    have h1 : a v = e := HasFiniteSign.eq_of_iso hQU (ha v) he (fun _ _ => hiso)
    exact hv (h1.trans ((hpf v e he).trans hk))
  intro c δ hδ
  have hexδ := hex c δ hδ
  refine ⟨⟨hexδ.choose, hexδ.choose_spec, fun e he => hasSign_unique hQU hG he hexδ.choose_spec⟩,
    ?_⟩
  -- Invariance under right translation.
  intro g c' δ' hc' hδ'
  obtain ⟨hf, hr⟩ := (hend c δ hδ).2 g c' δ' hc' hδ'
  have hexδ' := hex c' δ' hδ'
  exact hasSign_eq_of_neutralIso hQU hG (value_spec θ δ hexδ) (value_spec θ δ' hexδ') hf hr

/-- The four inputs suffice for the orbital sign formula. -/
theorem orbitalSignReduction : OrbitalSignReductionStatement.{u} :=
  orbitalSignStatement_of_inputs

end Langlands.Stabilization.TwistedElliptic
