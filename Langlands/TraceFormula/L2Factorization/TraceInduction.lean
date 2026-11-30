import Langlands.Representation.Unitary.CompactProductOccurrenceProof
import Langlands.TraceFormula.L2Factorization.MultiplicitySpace
import Langlands.TraceFormula.L2Factorization.FiniteFactor

/-!
# Trace of a product of local integrated operators on an irreducible subspace

An abstract setting with an archimedean factor and finitely many finite places acting on a
Hilbert space `H` by commuting unitary representations. Suppose that, at every finite place `q`,
every irreducible smooth representation occurring in a closed subspace `P` is isomorphic to one
irreducible admissible `ρq q` (isotypy), that the archimedean action on every closed irreducible
subspace of `P` is unitarily equivalent to the action on a fixed `W∞ ≤ P`, and that every
closed irreducible subspace `E ≤ P` for the actions at a list of places contains an occurrence of
an irreducible admissible representation of each of the finite places of the list. Then the
Library's `operatorTrace` (the diagonal sum in a chosen Hilbert basis) of the trace-class
compression to `E` of `X∞ ∘ ∏_{q ∈ l} X_q` is `operatorTrace (X∞ on W∞) · ∏_{q ∈ l} Θ_{ρq q}(f_q)`
(`trace_compression_list`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

universe uH uI uG uA uV

section Generic

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed subspace `E` has no closed subspaces invariant under every operator of `𝒮`
other than `⊥` and `E`. -/
def IrredUnder (E : Submodule ℂ H) (𝒮 : Set (H →L[ℂ] H)) : Prop :=
  ∀ Q : Submodule ℂ H, Q ≤ E → IsClosed (Q : Set H) → (∀ s ∈ 𝒮, ∀ x ∈ Q, s x ∈ Q) →
    Q = ⊥ ∨ Q = E

/-- An operator commuting with the orthogonal projection onto `E` preserves `E`. -/
theorem mapsTo_of_commute_starProjection (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (X : H →L[ℂ] H) (hX : ∀ x, X (E.starProjection x) = E.starProjection (X x)) :
    ∀ x ∈ E, X x ∈ E := by
  intro x hx
  rw [← Submodule.starProjection_eq_self_iff.mpr hx, hX]
  exact E.starProjection_apply_mem _

end Generic

section Conj

variable {X₁ X₂ : Type uH} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]

/-- The trace is invariant under conjugation by a linear isometric equivalence. -/
theorem operatorTrace_conj (U : X₁ ≃ₗᵢ[ℂ] X₂) (A : X₂ →L[ℂ] X₂) (hA : IsTraceClass A) :
    IsTraceClass ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      operatorTrace ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap) = operatorTrace A := by
  obtain ⟨h1, -, h3⟩ := operatorTraceCyclicity.{uH, uH} X₂ X₁ A
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    U.toContinuousLinearEquiv.toContinuousLinearMap hA
  refine ⟨h1, ?_⟩
  rw [h3]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp

end Conj

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type uI} [DecidableEq ι]
variable {Gq : ι → Type uG} [∀ q, Group (Gq q)] [∀ q, TopologicalSpace (Gq q)]
  [∀ q, IsTopologicalGroup (Gq q)] [∀ q, MeasurableSpace (Gq q)] [∀ q, BorelSpace (Gq q)]
  [∀ q, T2Space (Gq q)] [∀ q, LocallyCompactSpace (Gq q)]
  [∀ q, TotallyDisconnectedSpace (Gq q)] [∀ q, SecondCountableTopology (Gq q)]
variable (μq : ∀ q, Measure (Gq q)) [∀ q, (μq q).IsHaarMeasure]
variable (αq : ∀ q, Gq q →* (H →L[ℂ] H))
  (hαq : ∀ q g x y, inner ℂ (αq q g x) (αq q g y) = inner ℂ x y)
  (hαqc : ∀ q x, Continuous fun y => αq q y x)
variable {Ginf : Type uA} [Group Ginf] [TopologicalSpace Ginf] [MeasurableSpace Ginf]
  [OpensMeasurableSpace Ginf] [SecondCountableTopology Ginf]
variable (μinf : Measure Ginf) (αinf : Ginf →* (H →L[ℂ] H))
  (hαinf : ∀ g x y, inner ℂ (αinf g x) (αinf g y) = inner ℂ x y)
  (hαinfc : ∀ x, Continuous fun g => αinf g x)
variable (hcomminf : ∀ q y g, Commute (αq q y) (αinf g))
  (hcommq : ∀ q q', q ≠ q' → ∀ y y', Commute (αq q y) (αq q' y'))

/-- The operators of the archimedean factor and of the finite places of `l`. -/
def gens (l : List ι) : Set (H →L[ℂ] H) :=
  Set.range αinf ∪ {s | ∃ q ∈ l, ∃ y, s = αq q y}

/-- A product of operators preserving `E` preserves `E`. -/
theorem list_prod_mapsTo (E : Submodule ℂ H) :
    ∀ (l : List (H →L[ℂ] H)), (∀ T ∈ l, ∀ x ∈ E, T x ∈ E) → ∀ x ∈ E, l.prod x ∈ E
  | [], _, x, hx => by simpa using hx
  | T :: l, h, x, hx => by
    rw [List.prod_cons]
    change T (l.prod x) ∈ E
    exact h T List.mem_cons_self _
      (list_prod_mapsTo E l (fun T' hT' => h T' (List.mem_cons_of_mem _ hT')) x hx)

variable (P : Submodule ℂ H)
variable (Winf : Submodule ℂ H) [CompleteSpace Winf] (hWinf : ∀ g, ∀ x ∈ Winf, αinf g x ∈ Winf)
variable (hisoinf : ∀ (E : Submodule ℂ H) [CompleteSpace E] (hE : ∀ g, ∀ x ∈ E, αinf g x ∈ E),
  E ≠ ⊥ → E ≤ P → IrredUnder E (Set.range αinf) →
  ∃ U : E ≃ₗᵢ[ℂ] Winf, ∀ g x, U (restrictAction αinf E hE g x) =
    restrictAction αinf Winf hWinf g (U x))
variable {V : ι → Type uV} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
  (ρq : ∀ q, Representation ℂ (Gq q) (V q)) (hρq : ∀ q, IsAdmissible (ρq q))
variable (hisoq : ∀ q (V' : Type uV) [AddCommGroup V'] [Module ℂ V']
  (ρ' : Representation ℂ (Gq q) V'), IsSmooth ρ' → ρ'.IsIrreducible →
  ∀ j : V' →ₗ[ℂ] H, j ≠ 0 → LinearMap.range j ≤ P → (∀ y x, j (ρ' y x) = αq q y (j x)) →
    ∃ e : V' ≃ₗ[ℂ] V q, ∀ y x, e (ρ' y x) = ρq q y (e x))
variable (hocc : ∀ (p : ι) (l : List ι), p ∉ l → ∀ (E : Submodule ℂ H) [CompleteSpace E],
  E ≠ ⊥ → E ≤ P →
  (∀ s ∈ gens αq αinf (p :: l), ∀ x ∈ E, s x ∈ E) → IrredUnder E (gens αq αinf (p :: l)) →
  ∃ (V' : Type uV) (_ : AddCommGroup V') (_ : Module ℂ V')
    (ρ' : Representation ℂ (Gq p) V'), IsAdmissible ρ' ∧ ρ'.IsIrreducible ∧
    ∃ j : V' →ₗ[ℂ] H, j ≠ 0 ∧ (∀ x, j x ∈ E) ∧ ∀ y x, j (ρ' y x) = αq p y (j x))
variable (hn : ∀ g x, ‖αinf g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => αinf g x) μinf)
  (finf : Ginf → ℂ) (hfinf : Integrable finf μinf)
  (fs : ∀ q, SchwartzBruhat (Gq q)) (Xq : ι → H →L[ℂ] H)
  (hXq : ∀ q x, Xq q x = ∫ y, fs q y • αq q y x ∂μq q)

include hαinf hαinfc hisoinf in
/-- The base case: the trace on an archimedean-irreducible subspace. -/
theorem trace_compression_nil (E : Submodule ℂ H) [CompleteSpace E] (hE0 : E ≠ ⊥) (hEP : E ≤ P)
    (hE : ∀ g, ∀ x ∈ E, αinf g x ∈ E) (hEirr : IrredUnder E (Set.range αinf))
    (htc : IsTraceClass (E.orthogonalProjectionOnto ∘L
      Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf ∘L E.subtypeL)) :
    operatorTrace (E.orthogonalProjectionOnto ∘L
        Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf ∘L E.subtypeL) =
      operatorTrace (Winf.orthogonalProjectionOnto ∘L
        Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf ∘L Winf.subtypeL) := by
  obtain ⟨U, hU⟩ := hisoinf E hE hE0 hEP hEirr
  have hnS : ∀ (S : Submodule ℂ H) (hS : ∀ g, ∀ x ∈ S, αinf g x ∈ S) g (x : S),
      ‖restrictAction αinf S hS g x‖ = ‖x‖ := fun S hS g x => hn g x
  have hmS : ∀ (S : Submodule ℂ H) (hS : ∀ g, ∀ x ∈ S, αinf g x ∈ S) (x : S),
      AEStronglyMeasurable (fun g => restrictAction αinf S hS g x) μinf := fun S hS x =>
    (continuous_induced_rng.2 (hαinfc (x : H))).aestronglyMeasurable
  rw [compression_integratedIsometricAction αinf E hE μinf hn hm (hnS E hE) (hmS E hE) finf hfinf]
    at htc ⊢
  rw [compression_integratedIsometricAction αinf Winf hWinf μinf hn hm (hnS Winf hWinf)
    (hmS Winf hWinf) finf hfinf]
  have hconj : Analysis.integratedIsometricAction μinf (restrictAction αinf Winf hWinf)
      (hnS Winf hWinf) (hmS Winf hWinf) finf hfinf =
      (U.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Analysis.integratedIsometricAction μinf (restrictAction αinf E hE) (hnS E hE)
          (hmS E hE) finf hfinf) ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨e, rfl⟩ := U.surjective w
    simp only [LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_apply]
    change _ = U (Analysis.integratedIsometricAction μinf (restrictAction αinf E hE) (hnS E hE)
      (hmS E hE) finf hfinf (U.symm (U e)))
    rw [LinearIsometryEquiv.symm_apply_apply, Analysis.integratedIsometricAction_apply,
      Analysis.integratedIsometricAction_apply]
    rw [show U (∫ g, finf g • restrictAction αinf E hE g e ∂μinf) =
        U.toContinuousLinearEquiv.toContinuousLinearMap
          (∫ g, finf g • restrictAction αinf E hE g e ∂μinf) from rfl,
      ← ContinuousLinearMap.integral_comp_comm _
        (Analysis.isometricActionIntegrand_integrable μinf (restrictAction αinf E hE)
          (hnS E hE) (hmS E hE) finf hfinf e)]
    congr 1
    funext g
    change finf g • restrictAction αinf Winf hWinf g (U e) =
      U (finf g • restrictAction αinf E hE g e)
    rw [map_smul, hU]
  rw [hconj]
  exact ((operatorTrace_conj U.symm _ htc).2).symm

include hαq hαqc hαinf hαinfc hcomminf hcommq hisoinf hisoq hocc hXq in
/-- **The trace of `X∞ ∘ ∏_{q ∈ l} X_q` on an irreducible subspace of `P`.** -/
theorem trace_compression_list : ∀ (l : List ι), l.Nodup →
    ∀ (E : Submodule ℂ H) [CompleteSpace E], E ≠ ⊥ → E ≤ P →
    (∀ s ∈ gens αq αinf l, ∀ x ∈ E, s x ∈ E) → IrredUnder E (gens αq αinf l) →
    IsTraceClass (E.orthogonalProjectionOnto ∘L
      (Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf ∘L (l.map Xq).prod) ∘L
        E.subtypeL) →
    operatorTrace (E.orthogonalProjectionOnto ∘L
      (Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf ∘L (l.map Xq).prod) ∘L
        E.subtypeL) =
      operatorTrace (Winf.orthogonalProjectionOnto ∘L
        Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf ∘L Winf.subtypeL) *
        (l.map fun q => Character.distribution (μq q) (ρq q) (hρq q) (fs q)).prod
  | [], _, E, _, hE0, hEP, hEinv, hEirr, htc => by
    set X0 := Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf
    have hX1 : X0 ∘L (([] : List ι).map Xq).prod = X0 := by
      refine ContinuousLinearMap.ext fun x => ?_
      rfl
    rw [hX1] at htc ⊢
    rw [List.map_nil, List.prod_nil, mul_one]
    refine trace_compression_nil μinf αinf hαinf hαinfc P Winf hWinf hisoinf hn hm finf hfinf E
      hE0 hEP (fun g x hx => hEinv _ (Or.inl ⟨g, rfl⟩) x hx) (fun Q hQ hQc hQinv => ?_) htc
    refine hEirr Q hQ hQc fun s hs x hx => ?_
    rcases hs with h | ⟨q, hq, -, -⟩
    · exact hQinv s h x hx
    · simp at hq
  | p :: l, hl, E, _, hE0, hEP, hEinv, hEirr, htc => by
    have hpl : p ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    set X0 := Analysis.integratedIsometricAction μinf αinf hn hm finf hfinf with hX0
    set R := (l.map Xq).prod with hR
    set Y : H →L[ℂ] H := X0 ∘L R with hY
    -- commutation facts
    have hXqα : ∀ q q', q ≠ q' → ∀ y x, αq q' y (Xq q x) = Xq q (αq q' y x) := by
      intro q q' hqq' y x
      refine integral_commute (αq q) (μq q) (hαqc q) (fs q) (Xq q) (hXq q) (αq q' y)
        (fun y' x' => ?_) x
      exact (congrArg (fun A : H →L[ℂ] H => A x') (hcommq q q' hqq' y' y).eq).symm
    have hαinfXq : ∀ q g x, αinf g (Xq q x) = Xq q (αinf g x) := by
      intro q g x
      refine integral_commute (αq q) (μq q) (hαqc q) (fs q) (Xq q) (hXq q) (αinf g)
        (fun y' x' => ?_) x
      exact (congrArg (fun A : H →L[ℂ] H => A x') (hcomminf q y' g).eq).symm
    have hαX0 : ∀ q y x, αq q y (X0 x) = X0 (αq q y x) := fun q y x =>
      congrArg (fun A : H →L[ℂ] H => A x)
        (Analysis.commute_integratedIsometricAction μinf αinf hn hm finf hfinf (αq q y)
          (hcomminf q y)).eq
    have hXqX0 : ∀ q x, Xq q (X0 x) = X0 (Xq q x) := fun q x =>
      congrArg (fun A : H →L[ℂ] H => A x)
        (Analysis.commute_integratedIsometricAction μinf αinf hn hm finf hfinf (Xq q)
          (fun g => ContinuousLinearMap.ext fun x' => (hαinfXq q g x').symm)).eq
    have hop : X0 ∘L ((p :: l).map Xq).prod = Xq p ∘L Y := by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [List.map_cons, List.prod_cons]
      change X0 (Xq p (R x)) = Xq p (X0 (R x))
      rw [hXqX0]
    rw [hop] at htc ⊢
    -- invariance of `E`
    have hEα : ∀ g, ∀ x ∈ E, αinf g x ∈ E := fun g x hx => hEinv _ (Or.inl ⟨g, rfl⟩) x hx
    have hEq : ∀ q ∈ p :: l, ∀ y, ∀ x ∈ E, αq q y x ∈ E := fun q hq y x hx =>
      hEinv _ (Or.inr ⟨q, hq, y, rfl⟩) x hx
    -- the occurrence at `p`
    obtain ⟨V', _, _, ρ', hρ', hirr', j, hj0, hjE, hj⟩ := hocc p l hpl E hE0 hEP hEinv hEirr
    set W : Submodule ℂ H := (LinearMap.range j).topologicalClosure with hWdef
    have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hEc : IsClosed (E : Set H) :=
      (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace E›).isClosed
    have hW : ∀ y, ∀ x ∈ W, αq p y x ∈ W := fun y =>
      closureRange_invariant (αq p) ρ' (MonoidHom.id _) j hj y
    have hWirr := closureRange_irreducible (αq p) (hαq p) (hαqc p) ρ' hρ' hirr' j hj hj0
    have hWE : W ≤ E := by
      refine Submodule.topologicalClosure_minimal _ ?_ hEc
      rintro _ ⟨v, rfl⟩
      exact hjE v
    obtain ⟨v, hv⟩ : ∃ v, j v ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hj0 (LinearMap.ext h)
    have hvpos : 0 < ‖j v‖ := norm_pos_iff.mpr hv
    let w₀ : W := ⟨((‖j v‖⁻¹ : ℝ) : ℂ) • j v,
      W.smul_mem _ ((LinearMap.range j).le_topologicalClosure ⟨v, rfl⟩)⟩
    have hw₀ : ‖w₀‖ = 1 := by
      change ‖((‖j v‖⁻¹ : ℝ) : ℂ) • j v‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos),
        inv_mul_cancel₀ hvpos.ne']
    -- the remaining operators
    have hℬα : ∀ b ∈ gens αq αinf l, ∀ y, Commute b (αq p y) := by
      rintro b (⟨g, rfl⟩ | ⟨q, hq, y', rfl⟩) y
      · exact (hcomminf p y g).symm
      · exact hcommq q p (fun h => hpl (h ▸ hq)) y' y
    have hℬE : ∀ b ∈ gens αq αinf l, ∀ x ∈ E, b x ∈ E := by
      rintro b (⟨g, rfl⟩ | ⟨q, hq, y', rfl⟩) x hx
      · exact hEα g x hx
      · exact hEq q (List.mem_cons_of_mem _ hq) y' x hx
    have hirrE : ∀ Q : Submodule ℂ H, Q ≤ E → IsClosed (Q : Set H) →
        (∀ y, ∀ x ∈ Q, αq p y x ∈ Q) → (∀ b ∈ gens αq αinf l, ∀ x ∈ Q, b x ∈ Q) →
        Q = ⊥ ∨ Q = E := by
      intro Q hQ hQc h1 h2
      refine hEirr Q hQ hQc fun s hs x hx => ?_
      rcases hs with ⟨g, rfl⟩ | ⟨q, hq, y, rfl⟩
      · exact h2 _ (Or.inl ⟨g, rfl⟩) x hx
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact h1 y x hx
        · exact h2 _ (Or.inr ⟨q, hq', y, rfl⟩) x hx
    let XW : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L Xq p ∘L W.subtypeL
    have hX : ∀ T ∈ intertwiners (αq p) E W hW, ∀ w, Xq p (T w) = T (XW w) := by
      intro T hT w
      let T' : H →L[ℂ] H := T ∘L W.orthogonalProjectionOnto
      have hPW : ∀ y x, W.orthogonalProjectionOnto (αq p y x) =
          restrictAction (αq p) W hW y (W.orthogonalProjectionOnto x) := by
        intro y x
        apply Subtype.ext
        exact starProjection_commute (αq p) (hαq p) W y (hW y) (hW y⁻¹) x
      have hT' : ∀ y x, T' (αq p y x) = αq p y (T' x) := by
        intro y x
        change T (W.orthogonalProjectionOnto (αq p y x)) = αq p y (T (W.orthogonalProjectionOnto x))
        rw [hPW, hT.2]
      have h := integral_commute (αq p) (μq p) (hαqc p) (fs p) (Xq p) (hXq p) T' hT' (w : H)
      have hw : W.orthogonalProjectionOnto (w : H) = w :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
      change T (W.orthogonalProjectionOnto (Xq p w)) = Xq p (T (W.orthogonalProjectionOnto w)) at h
      rw [hw] at h
      exact h.symm
    have hRα : ∀ y, Commute R (αq p y) := by
      intro y
      apply Commute.list_prod_left
      intro T hT
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      refine ContinuousLinearMap.ext fun x => ?_
      exact (hXqα q p (fun h => hpl (h ▸ hq)) y x).symm
    have hYα : ∀ y, Commute Y (αq p y) := by
      intro y
      have h0 : Commute X0 (αq p y) := ContinuousLinearMap.ext fun x => (hαX0 p y x).symm
      exact h0.mul_left (hRα y)
    have hX0E : ∀ x ∈ E, X0 x ∈ E := mapsTo_of_commute_starProjection E X0 fun x =>
      (congrArg (fun A : H →L[ℂ] H => A x)
        (Analysis.commute_integratedIsometricAction μinf αinf hn hm finf hfinf E.starProjection
          (fun g => ContinuousLinearMap.ext fun x' =>
            starProjection_commute αinf hαinf E g (hEα g) (hEα g⁻¹) x')).eq).symm
    have hXqE : ∀ q ∈ l, ∀ x ∈ E, Xq q x ∈ E := fun q hq =>
      mapsTo_of_commute_starProjection E (Xq q) fun x =>
        (integral_commute (αq q) (μq q) (hαqc q) (fs q) (Xq q) (hXq q) E.starProjection
          (fun y x' => starProjection_commute (αq q) (hαq q) E y
            (hEq q (List.mem_cons_of_mem _ hq) y) (hEq q (List.mem_cons_of_mem _ hq) y⁻¹) x')
          x).symm
    have hYE : ∀ x ∈ E, Y x ∈ E := by
      intro x hx
      refine hX0E _ (list_prod_mapsTo E (l.map Xq) ?_ x hx)
      intro T hT
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact hXqE q hq
    -- the local factor and its character
    obtain ⟨hXWtc, hXWtr⟩ := trace_compression_closureRange (αq p) (hαq p) (hαqc p) ρ' hρ'
      hirr' j hj hj0 (μq p) (fs p) (Xq p) (hXq p)
    obtain ⟨e, he⟩ := hisoq p V' ρ' hρ'.1 hirr' j hj0
      (by rintro _ ⟨x, rfl⟩; exact hEP (hjE x)) hj
    have hΘ : Character.distribution (μq p) ρ' hρ' (fs p) =
        Character.distribution (μq p) (ρq p) (hρq p) (fs p) := by
      rw [Character.distribution_eq_of_equivariant (μq p) ρ' hρ' (ρq p) (hρq p) e he]
    have hcomp := operatorTrace_compression_comp (αq p) E W hW (hαq p) hWirr w₀ hw₀
      (gens αq αinf l) hℬα hℬE hirrE hWE (Xq p) Y XW hX hYα hYE hXWtc htc
    rw [hcomp, List.map_cons, List.prod_cons]
    change operatorTrace XW * _ = _
    have hXWtr' : operatorTrace XW = Character.distribution (μq p) (ρq p) (hρq p) (fs p) :=
      hXWtr.trans hΘ
    rw [hXWtr']
    by_cases hΘ0 : Character.distribution (μq p) (ρq p) (hρq p) (fs p) = 0
    · rw [hΘ0]
      ring
    · have hXW0 : XW ≠ 0 := by
        intro h0
        apply hΘ0
        rw [← hXWtr', h0, operatorTrace_zero]
      set M := multiplicitySpace (αq p) E W hW (hαq p) hWirr w₀ hw₀
      have hMtc := isTraceClass_compression_multiplicitySpace (αq p) E W hW (hαq p) hWirr w₀ hw₀
        (Xq p) Y XW hX hYα hYE hXW0 htc
      have hM0 : M ≠ ⊥ := by
        intro h
        have hmem : (w₀ : H) ∈ M := (mem_multiplicitySpace (αq p) E W hW (hαq p) hWirr w₀ hw₀).mpr
          ⟨W.subtypeL, subtype_mem_intertwiners (αq p) E W hW hWE, rfl⟩
        rw [h, Submodule.mem_bot] at hmem
        have : w₀ = 0 := Subtype.ext hmem
        rw [this, norm_zero] at hw₀
        exact zero_ne_one hw₀
      have hMP : M ≤ P :=
        (multiplicitySpace_le (αq p) E W hW (hαq p) hWirr w₀ hw₀).trans hEP
      have hMinv : ∀ s ∈ gens αq αinf l, ∀ x ∈ M, s x ∈ M := fun s hs =>
        mapsTo_multiplicitySpace (αq p) E W hW (hαq p) hWirr w₀ hw₀ (hℬα s hs) (hℬE s hs)
      have hMirr : IrredUnder M (gens αq αinf l) := fun Q hQ hQc hQinv =>
        multiplicitySpace_irreducible (αq p) E W hW (hαq p) hWirr w₀ hw₀ (gens αq αinf l) hℬα hℬE
          hirrE hWE Q hQ hQc hQinv
      have ih := trace_compression_list l hl' M hM0 hMP hMinv hMirr hMtc
      rw [ih]
      ring

end Langlands.TraceFormula.L2Factorization
