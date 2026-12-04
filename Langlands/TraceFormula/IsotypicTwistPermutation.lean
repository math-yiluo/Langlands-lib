import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumProof
import Langlands.TraceFormula.UnitarySchurHilbertSumProof
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum
import Langlands.Analysis.HilbertSumTraceProof

/-! # Isotypic components under a unitary twist -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe u v

section Twist

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type v} [Group G] (π : G →* (H →L[ℂ] H))
  (θ : G ≃* G) (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ g x, U (π g x) = π (θ g) (U x))

/-- The image of a subspace under a linear isometric equivalence. -/
abbrev twistImage (P : Submodule ℂ H) : Submodule ℂ H :=
  P.map U.toLinearEquiv.toLinearMap

theorem mem_twistImage {P : Submodule ℂ H} {y : H} :
    y ∈ twistImage U P ↔ ∃ x ∈ P, U x = y :=
  Submodule.mem_map

include hU in
/-- A unitary twist maps invariant subspaces to invariant subspaces. -/
theorem twistImage_invariant {P : Submodule ℂ H} (hP : ∀ g, ∀ x ∈ P, π g x ∈ P) :
    ∀ g, ∀ y ∈ twistImage U P, π g y ∈ twistImage U P := by
  rintro g _ ⟨x, hx, rfl⟩
  refine ⟨π (θ.symm g) x, hP _ x hx, ?_⟩
  change U (π (θ.symm g) x) = π g (U x)
  rw [hU, θ.apply_symm_apply]

include hU in
/-- A unitary twist maps irreducible invariant subspaces to irreducible invariant
subspaces. -/
theorem isIrreducibleInvariantSubspace_twistImage {P : Submodule ℂ H}
    (hP : IsIrreducibleInvariantSubspace π P) :
    IsIrreducibleInvariantSubspace π (twistImage U P) := by
  obtain ⟨hP0, hPc, hPi, hPirred⟩ := hP
  refine ⟨Submodule.map_ne_bot_iff.mpr hP0, U.toHomeomorph.isClosedMap _ hPc,
    twistImage_invariant π θ U hU hPi, ?_⟩
  intro Q hQS hQc hQi
  let Q₀ := Q.comap U.toLinearEquiv.toLinearMap
  have hQ₀P : Q₀ ≤ P := by
    change Q.comap U.toLinearEquiv.toLinearMap ≤ P
    rw [← Submodule.comap_map_eq_of_injective U.injective P]
    exact Submodule.comap_mono hQS
  have hQ₀i : ∀ g, ∀ x ∈ Q₀, π g x ∈ Q₀ := by
    intro g x hx
    change U (π g x) ∈ Q
    rw [hU]
    exact hQi _ _ hx
  have hMap : Q₀.map U.toLinearEquiv.toLinearMap = Q :=
    Submodule.map_comap_eq_of_surjective U.surjective Q
  rcases hPirred Q₀ hQ₀P (hQc.preimage U.continuous) hQ₀i with h | h
  · left
    rw [← hMap, h, Submodule.map_bot]
  · right
    rw [← hMap, h]

/-- The restriction of a linear isometric equivalence to a subspace and its image. -/
def twistImageEquiv (P : Submodule ℂ H) : P ≃ₗᵢ[ℂ] twistImage U P :=
  { U.toLinearEquiv.submoduleMap P with
    norm_map' := fun x => U.norm_map x }

@[simp] theorem twistImageEquiv_apply (P : Submodule ℂ H) (x : P) :
    (twistImageEquiv U P x : H) = U x :=
  rfl

@[simp] theorem twistImageEquiv_symm_apply (P : Submodule ℂ H) (y : twistImage U P) :
    ((twistImageEquiv U P).symm y : H) = U.symm y :=
  rfl

include hU in
/-- A unitary twist transports unitary equivalences of invariant subspaces. -/
theorem unitarilyEquivalentSubspaces_twistImage {P Q : Submodule ℂ H}
    (hP : ∀ g, ∀ x ∈ P, π g x ∈ P) (hPU : ∀ g, ∀ y ∈ twistImage U P, π g y ∈ twistImage U P)
    (h : UnitarilyEquivalentSubspaces π P Q hP) :
    UnitarilyEquivalentSubspaces π (twistImage U P) (twistImage U Q) hPU := by
  obtain ⟨e, he⟩ := h
  refine ⟨((twistImageEquiv U P).symm.trans e).trans (twistImageEquiv U Q), fun g y => ?_⟩
  have hUinv (z : H) : U.symm (π g z) = π (θ.symm g) (U.symm z) := by
    apply U.injective
    rw [U.apply_symm_apply, hU, θ.apply_symm_apply, U.apply_symm_apply]
  let x : P := (twistImageEquiv U P).symm y
  have hx : ((twistImageEquiv U P).symm ⟨π g y, hPU g y y.2⟩ : P) =
      ⟨π (θ.symm g) x, hP _ x x.2⟩ := by
    apply Subtype.ext
    rw [twistImageEquiv_symm_apply]
    exact hUinv y
  change U (e ((twistImageEquiv U P).symm ⟨π g y, hPU g y y.2⟩) : H) =
    π g (U (e ((twistImageEquiv U P).symm y)))
  rw [hx, he, hU, θ.apply_symm_apply]

end Twist

section Isotypic

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type v} [Group G] (π : G →* (H →L[ℂ] H))

/-- The setoid of unitary equivalence on a family of irreducible invariant subspaces. -/
abbrev irreducibleUnitarySetoid {A : Set (Submodule ℂ H)}
    (hA : ∀ P ∈ A, IsIrreducibleInvariantSubspace π P) : Setoid A :=
  subspaceUnitarySetoid π (fun P hP => (hA P hP).2.2.1)

/-- The algebraic sum of the members of `A` in one unitary equivalence class: the
isotypic component of that class in `UnitaryIsotypicHilbertSum`. -/
def unitaryIsotypicComponent {A : Set (Submodule ℂ H)}
    (hA : ∀ P ∈ A, IsIrreducibleInvariantSubspace π P)
    (b : Quotient (irreducibleUnitarySetoid π hA)) : Submodule ℂ H :=
  ⨆ P : {P : A // Quotient.mk (irreducibleUnitarySetoid π hA) P = b}, P.val.val

/-- The irreducible invariant subspaces unitarily equivalent to a given one. -/
def equivalentIrreducibles (P : Submodule ℂ H) : Set (Submodule ℂ H) :=
  {Q | ∃ hQ : IsIrreducibleInvariantSubspace π Q, UnitarilyEquivalentSubspaces π Q P hQ.2.2.1}

variable (θ : G ≃* G) (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ g x, U (π g x) = π (θ g) (U x))

include hU in
/-- The twist of the set of irreducibles equivalent to `P` is contained in the set of
irreducibles equivalent to any irreducible `R` equivalent to the twist of `P`. -/
private theorem twistImage_mem_equivalentIrreducibles {P R : Submodule ℂ H}
    (hPU : ∀ g, ∀ y ∈ twistImage U P, π g y ∈ twistImage U P)
    (hPR : UnitarilyEquivalentSubspaces π (twistImage U P) R hPU)
    {Q : Submodule ℂ H} (hQ : Q ∈ equivalentIrreducibles π P) :
    twistImage U Q ∈ equivalentIrreducibles π R := by
  obtain ⟨hQirr, hQP⟩ := hQ
  have hQU := isIrreducibleInvariantSubspace_twistImage π θ U hU hQirr
  refine ⟨hQU, ?_⟩
  exact (unitarilyEquivalentSubspaces_twistImage π θ U hU hQirr.2.2.1 hQU.2.2.1 hQP).trans hPR

variable [CompleteSpace H]

include hU in
/-- **A unitary twist permutes the isotypic components.** Let `π` be a unitary action of `G`
on a Hilbert space that is the Hilbert sum of a family `A` of irreducible invariant
subspaces with finite multiplicities. Let `U` be a linear isometric equivalence with
`U π(g) = π(θ g) U` for an automorphism `θ` of `G`. Then `U` maps the isotypic component
of every class onto the isotypic component of another class. -/
theorem exists_unitaryIsotypicComponent_twist
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    {A : Set (Submodule ℂ H)} (hA : ∀ P ∈ A, IsIrreducibleInvariantSubspace π P)
    (hSum : IsHilbertSum ℂ (fun P : A => ↥P.val) (fun P => P.val.subtypeₗᵢ))
    (hMult : ∀ P ∈ A, ∀ hP : (∀ g, ∀ x ∈ P, π g x ∈ P),
      {Q : Submodule ℂ H | Q ∈ A ∧ UnitarilyEquivalentSubspaces π P Q hP}.Finite) :
    ∃ τ : Quotient (irreducibleUnitarySetoid π hA) → Quotient (irreducibleUnitarySetoid π hA),
      ∀ b, twistImage U (unitaryIsotypicComponent π hA b) =
        unitaryIsotypicComponent π hA (τ b) := by
  classical
  let s := irreducibleUnitarySetoid π hA
  let label : A → Quotient s := Quotient.mk s
  let (P : A) : CompleteSpace P.val := (hA P.val P.property).2.1.completeSpace_coe
  have hiso := unitaryIsotypicHilbertSum G H π hπ A hA hSum hMult
  obtain ⟨_, _, _, _, _, hchar⟩ := hiso
  have hnorm : ∀ g x, ‖π g x‖ = ‖x‖ := fun g x =>
    (LinearMap.norm_map_iff_inner_map_map (π g).toLinearMap).mpr (hπ g) x
  -- The component of the class of `P` is the supremum of the irreducibles equivalent to `P`.
  have hC (P : A) : unitaryIsotypicComponent π hA (label P) =
      sSup (equivalentIrreducibles π P.val) := hchar P
  -- For each class, an irreducible member of `A` equivalent to the twist of a representative.
  have hR (P : A) : ∃ R : A, UnitarilyEquivalentSubspaces π (twistImage U P.val) R.val
      (twistImage_invariant π θ U hU (hA P.val P.property).2.2.1) := by
    have hQ := isIrreducibleInvariantSubspace_twistImage π θ U hU (hA P.val P.property)
    obtain ⟨R, hRA, e, he⟩ := unitarySchurHilbertSum.2 H G π hnorm A
      (fun P hP => ⟨(hA P hP).2.2.1, (hA P hP).2.2.2⟩) hSum
      (twistImage U P.val) hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
    exact ⟨⟨R, hRA⟩, e, he⟩
  let rep (b : Quotient s) : A := Quotient.out b
  have hrep (b : Quotient s) : label (rep b) = b := Quotient.out_eq b
  let τ (b : Quotient s) : Quotient s := label (hR (rep b)).choose
  refine ⟨τ, fun b => ?_⟩
  let P := rep b
  let R := (hR P).choose
  have hPR := (hR P).choose_spec
  have hPinv := (hA P.val P.property).2.2.1
  have hPUinv := twistImage_invariant π θ U hU hPinv
  change twistImage U (unitaryIsotypicComponent π hA b) =
    unitaryIsotypicComponent π hA (label R)
  have hb : unitaryIsotypicComponent π hA b = unitaryIsotypicComponent π hA (label P) :=
    congrArg _ (hrep b).symm
  rw [hb, hC P, hC R]
  apply le_antisymm
  · -- The twist of each irreducible equivalent to `P` is equivalent to `R`.
    change Submodule.map U.toLinearEquiv.toLinearMap (sSup _) ≤ _
    rw [(Submodule.gc_map_comap U.toLinearEquiv.toLinearMap).l_sSup]
    refine iSup₂_le fun Q hQ => le_sSup ?_
    exact twistImage_mem_equivalentIrreducibles π θ U hU hPUinv hPR hQ
  · -- Every irreducible equivalent to `R` is the twist of one equivalent to `P`.
    refine sSup_le fun Q' hQ' => ?_
    obtain ⟨hQ'irr, hQ'R⟩ := hQ'
    have hUinv (g : G) (z : H) : U.symm (π g z) = π (θ.symm g) (U.symm z) := by
      apply U.injective
      rw [U.apply_symm_apply, hU, θ.apply_symm_apply, U.apply_symm_apply]
    have hQirr := isIrreducibleInvariantSubspace_twistImage π θ.symm U.symm hUinv hQ'irr
    have hcancel (S : Submodule ℂ H) : twistImage U.symm (twistImage U S) = S := by
      change (S.map U.toLinearEquiv.toLinearMap).map U.symm.toLinearEquiv.toLinearMap = S
      have h : U.symm.toLinearEquiv.toLinearMap.comp U.toLinearEquiv.toLinearMap =
          LinearMap.id := by
        ext1 x
        exact U.symm_apply_apply x
      rw [← Submodule.map_comp, h, Submodule.map_id]
    have hcancel' (S : Submodule ℂ H) : twistImage U (twistImage U.symm S) = S := by
      change (S.map U.symm.toLinearEquiv.toLinearMap).map U.toLinearEquiv.toLinearMap = S
      have h : U.toLinearEquiv.toLinearMap.comp U.symm.toLinearEquiv.toLinearMap =
          LinearMap.id := by
        ext1 x
        exact U.apply_symm_apply x
      rw [← Submodule.map_comp, h, Submodule.map_id]
    -- `Q'` is equivalent to the twist of `P`, so `Q` is equivalent to `P`.
    have hQ'P : UnitarilyEquivalentSubspaces π Q' (twistImage U P.val) hQ'irr.2.2.1 :=
      hQ'R.trans (hQ := (hA R.val R.property).2.2.1)
        (hPR.symm (hQ := (hA R.val R.property).2.2.1))
    have hQP₀ := unitarilyEquivalentSubspaces_twistImage π θ.symm U.symm hUinv
      hQ'irr.2.2.1 hQirr.2.2.1 hQ'P
    rw [hcancel P.val] at hQP₀
    have hmem : twistImage U.symm Q' ∈ equivalentIrreducibles π P.val := ⟨hQirr, hQP₀⟩
    have hle : twistImage U (twistImage U.symm Q') ≤
        Submodule.map U.toLinearEquiv.toLinearMap
          (sSup (equivalentIrreducibles π P.val)) :=
      Submodule.map_mono (le_sSup hmem)
    rw [hcancel' Q'] at hle
    exact hle

include hU in
/-- **Twisted trace on isotypic components.** In the setting of
`exists_unitaryIsotypicComponent_twist`, let `X` be a bounded operator preserving every closed
invariant subspace, such that `X U` is trace class. Then the isotypic components are closed
and form a Hilbert sum, and for a class permutation `τ` induced by `U`, the trace of `X U`
is the sum, over the classes fixed by `τ`, of the traces of the compressions of `X U` to
their isotypic components. -/
theorem hasSum_unitaryIsotypic_twistedTrace
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    {A : Set (Submodule ℂ H)} (hA : ∀ P ∈ A, IsIrreducibleInvariantSubspace π P)
    (hSum : IsHilbertSum ℂ (fun P : A => ↥P.val) (fun P => P.val.subtypeₗᵢ))
    (hMult : ∀ P ∈ A, ∀ hP : (∀ g, ∀ x ∈ P, π g x ∈ P),
      {Q : Submodule ℂ H | Q ∈ A ∧ UnitarilyEquivalentSubspaces π P Q hP}.Finite)
    (X : H →L[ℂ] H)
    (hX : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ g, ∀ x ∈ Q, π g x ∈ Q) →
      ∀ x ∈ Q, X x ∈ Q)
    (htr : IsTraceClass (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) :
    ∃ hClosed : ∀ b, IsClosed (unitaryIsotypicComponent π hA b : Set H),
      ∃ τ : Quotient (irreducibleUnitarySetoid π hA) →
          Quotient (irreducibleUnitarySetoid π hA),
        (∀ b, twistImage U (unitaryIsotypicComponent π hA b) =
          unitaryIsotypicComponent π hA (τ b)) ∧
        letI (b : Quotient (irreducibleUnitarySetoid π hA)) :
            CompleteSpace (unitaryIsotypicComponent π hA b) := (hClosed b).completeSpace_coe
        IsHilbertSum ℂ (fun b => ↥(unitaryIsotypicComponent π hA b))
            (fun b => (unitaryIsotypicComponent π hA b).subtypeₗᵢ) ∧
          HasSum (fun b : {b // τ b = b} =>
              operatorTrace (summandCompression (unitaryIsotypicComponent π hA b.1)
                (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))
            (operatorTrace (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  classical
  let (P : A) : CompleteSpace P.val := (hA P.val P.property).2.1.completeSpace_coe
  obtain ⟨_, hClosed, hHilb, hInv, _, _⟩ := unitaryIsotypicHilbertSum G H π hπ A hA hSum hMult
  obtain ⟨τ, hτ⟩ := exists_unitaryIsotypicComponent_twist π θ U hU hπ hA hSum hMult
  refine ⟨hClosed, τ, hτ, hHilb, ?_⟩
  let (b : Quotient (irreducibleUnitarySetoid π hA)) :
      CompleteSpace (unitaryIsotypicComponent π hA b) := (hClosed b).completeSpace_coe
  refine (hilbertSumTrace.2 H _ (unitaryIsotypicComponent π hA) hHilb _ htr).2.2.2 τ ?_
  intro b x hx
  have hUx : U x ∈ unitaryIsotypicComponent π hA (τ b) := by
    rw [← hτ b]
    exact ⟨x, hx, rfl⟩
  exact hX _ (hClosed (τ b)) (fun g => hInv g (τ b)) _ hUx

end Isotypic

end Langlands.TraceFormula
