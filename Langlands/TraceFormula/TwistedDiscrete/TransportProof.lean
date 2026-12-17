import Langlands.TraceFormula.TwistedDiscrete.TransportStatement
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Transport of the discrete part under a twist: proof

Proof of `Langlands.TraceFormula.TwistedDiscrete.TransportStatement`. For a unitary operator `U`
with `ρ(θ g) U = ω(g) U ρ(g)`, the inverse `U⁻¹` satisfies the same covariance for `θ⁻¹` and the
character `y ↦ ω(θ⁻¹ y)⁻¹`. The operator `U` maps closed invariant subspaces, irreducible
subrepresentations and unitary equivalences between invariant subspaces to the same kind of
objects, the character factors cancelling. Taking images of sums and closures then transports the
discrete part and the isotypic parts. The criterion for a fixed isotypic part uses Schur's lemma
in the form `Langlands.Analysis.exists_linearIsometryEquiv_of_inner_ne_zero`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.TraceFormula

universe uG uH

section Transport

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The character `y ↦ ω(θ⁻¹ y)⁻¹` of the inverse twist. -/
def inverseTwistCharacter (θ : G ≃* G) (ω : G →* Circle) : G →* Circle :=
  (ω.comp θ.symm.toMonoidHom)⁻¹

theorem inverseTwistCharacter_apply (θ : G ≃* G) (ω : G →* Circle) (g : G) :
    inverseTwistCharacter θ ω g = (ω (θ.symm g))⁻¹ :=
  rfl

/-- `U⁻¹ (U P) = P`. -/
theorem twistImage_symm_twistImage (U : H ≃ₗᵢ[ℂ] H) (P : Submodule ℂ H) :
    twistImage U.symm (twistImage U P) = P := by
  change (P.map U.toLinearEquiv.toLinearMap).map U.symm.toLinearEquiv.toLinearMap = P
  have h : U.symm.toLinearEquiv.toLinearMap.comp U.toLinearEquiv.toLinearMap =
      LinearMap.id := by
    ext1 x
    exact U.symm_apply_apply x
  rw [← Submodule.map_comp, h, Submodule.map_id]

/-- `U (U⁻¹ P) = P`. -/
theorem twistImage_twistImage_symm (U : H ≃ₗᵢ[ℂ] H) (P : Submodule ℂ H) :
    twistImage U (twistImage U.symm P) = P :=
  twistImage_symm_twistImage U.symm P

/-- The image under `U` of the closure of the sum of a family `S` of subspaces is the closure of
the sum of a family `T`, provided `U` maps `S` into `T` and `U⁻¹` maps `T` into `S`. -/
theorem twistImage_topologicalClosure_sSup (U : H ≃ₗᵢ[ℂ] H) {S T : Set (Submodule ℂ H)}
    (hST : ∀ Q ∈ S, twistImage U Q ∈ T) (hTS : ∀ Q ∈ T, twistImage U.symm Q ∈ S) :
    twistImage U (sSup S).topologicalClosure = (sSup T).topologicalClosure := by
  have hsup : twistImage U (sSup S) = sSup T := by
    apply le_antisymm
    · change Submodule.map U.toLinearEquiv.toLinearMap (sSup S) ≤ _
      rw [(Submodule.gc_map_comap U.toLinearEquiv.toLinearMap).l_sSup]
      exact iSup₂_le fun Q hQ => le_sSup (hST Q hQ)
    · refine sSup_le fun Q hQ => ?_
      rw [← twistImage_twistImage_symm U Q]
      exact Submodule.map_mono (le_sSup (hTS Q hQ))
  rw [← hsup]
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe]
  change U.toHomeomorph '' (((sSup S).topologicalClosure : Submodule ℂ H) : Set H) =
    closure (U.toHomeomorph '' ((sSup S : Submodule ℂ H) : Set H))
  rw [Submodule.topologicalClosure_coe]
  exact U.toHomeomorph.image_closure _

/-- Irreducible subrepresentations of `ρ` are the irreducible invariant subspaces of the bounded
action. -/
theorem isIrreducibleSubrepresentation_iff_boundedAction {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (V : Submodule ℂ H) :
    IsIrreducibleSubrepresentation ρ V ↔
      IsIrreducibleInvariantSubspace (boundedAction ρ hρ) V := by
  simp only [IsIrreducibleSubrepresentation, IsIrreducibleInvariantSubspace, boundedAction_apply]
  tauto

variable {ρ : Representation ℂ G H} {θ : G ≃* G} {ω : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}

namespace TwistCovariant

/-- `ρ(g) U = ω(θ⁻¹ g) U ρ(θ⁻¹ g)`. -/
theorem apply_eq (hU : TwistCovariant ρ θ ω U) (g : G) (x : H) :
    ρ g (U x) = (ω (θ.symm g) : ℂ) • U (ρ (θ.symm g) x) := by
  have h := hU (θ.symm g) x
  rwa [MulEquiv.apply_symm_apply] at h

/-- `U⁻¹ ρ(g) = ω(θ⁻¹ g) ρ(θ⁻¹ g) U⁻¹`. -/
theorem symm_apply_eq (hU : TwistCovariant ρ θ ω U) (g : G) (y : H) :
    U.symm (ρ g y) = (ω (θ.symm g) : ℂ) • ρ (θ.symm g) (U.symm y) := by
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← hU, MulEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- `U⁻¹` is a twist for `θ⁻¹` and the character `y ↦ ω(θ⁻¹ y)⁻¹`. -/
theorem symm (hU : TwistCovariant ρ θ ω U) :
    TwistCovariant ρ θ.symm (inverseTwistCharacter θ ω) U.symm := by
  intro g x
  rw [hU.symm_apply_eq, smul_smul, inverseTwistCharacter_apply, Circle.coe_inv,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]

/-- `U` maps `ρ`-invariant subspaces to `ρ`-invariant subspaces. -/
theorem invariant_twistImage (hU : TwistCovariant ρ θ ω U) {P : Submodule ℂ H}
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) : ∀ g, ∀ y ∈ twistImage U P, ρ g y ∈ twistImage U P := by
  rintro g _ ⟨x, hx, rfl⟩
  refine ⟨(ω (θ.symm g) : ℂ) • ρ (θ.symm g) x, P.smul_mem _ (hP _ x hx), ?_⟩
  change U ((ω (θ.symm g) : ℂ) • ρ (θ.symm g) x) = ρ g (U x)
  rw [map_smul, hU.apply_eq]

/-- `U` maps irreducible subrepresentations to irreducible subrepresentations. -/
theorem irreducible_twistImage (hU : TwistCovariant ρ θ ω U) {V : Submodule ℂ H}
    (hV : IsIrreducibleSubrepresentation ρ V) :
    IsIrreducibleSubrepresentation ρ (twistImage U V) := by
  obtain ⟨hVc, hV0, hVi, hVmin⟩ := hV
  refine ⟨U.toHomeomorph.isClosedMap _ hVc, ?_, hU.invariant_twistImage hVi, ?_⟩
  · intro h
    apply hV0
    rw [← twistImage_symm_twistImage U V, h]
    exact Submodule.map_bot _
  · intro W hWV hWc hWi
    have h1 : twistImage U.symm W ≤ V := by
      rw [← twistImage_symm_twistImage U V]
      exact Submodule.map_mono hWV
    rcases hVmin _ h1 (U.symm.toHomeomorph.isClosedMap _ hWc)
        (hU.symm.invariant_twistImage hWi) with h | h
    · left
      rw [← twistImage_twistImage_symm U W, h]
      exact Submodule.map_bot _
    · right
      rw [← twistImage_twistImage_symm U W, h]

/-- `U` maps the discrete part onto itself. -/
theorem twistImage_discretePart (hU : TwistCovariant ρ θ ω U) :
    twistImage U (discretePart ρ) = discretePart ρ :=
  twistImage_topologicalClosure_sSup U (fun _ hQ => hU.irreducible_twistImage hQ)
    (fun _ hQ => hU.symm.irreducible_twistImage hQ)

variable (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- `U` transports unitary equivalences of invariant subspaces: the character factors cancel. -/
theorem unitarilyEquivalent_twistImage (hU : TwistCovariant ρ θ ω U) {P Q : Submodule ℂ H}
    (hP : ∀ g, ∀ x ∈ P, boundedAction ρ hρ g x ∈ P)
    (hPU : ∀ g, ∀ y ∈ twistImage U P, boundedAction ρ hρ g y ∈ twistImage U P)
    (h : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) P Q hP) :
    UnitarilyEquivalentSubspaces (boundedAction ρ hρ) (twistImage U P) (twistImage U Q) hPU := by
  obtain ⟨e, he⟩ := h
  refine ⟨((twistImageEquiv U P).symm.trans e).trans (twistImageEquiv U Q), fun g y => ?_⟩
  let x : P := (twistImageEquiv U P).symm y
  have hx : ((twistImageEquiv U P).symm ⟨boundedAction ρ hρ g y, hPU g y y.2⟩ : P) =
      (ω (θ.symm g) : ℂ) • ⟨boundedAction ρ hρ (θ.symm g) x, hP (θ.symm g) x x.2⟩ := by
    apply Subtype.ext
    change U.symm (boundedAction ρ hρ g y) =
      (ω (θ.symm g) : ℂ) • boundedAction ρ hρ (θ.symm g) (U.symm y)
    rw [boundedAction_apply, boundedAction_apply]
    exact hU.symm_apply_eq g y
  change U (e ((twistImageEquiv U P).symm ⟨boundedAction ρ hρ g y, hPU g y y.2⟩) : H) =
    boundedAction ρ hρ g (U (e x))
  rw [hx, map_smul, Submodule.coe_smul, he, map_smul, boundedAction_apply, boundedAction_apply,
    hU.apply_eq g]

/-- `U` maps an irreducible equivalent to `V` to an irreducible equivalent to `U V`. -/
theorem twistImage_mem_equivalentIrreducibles (hU : TwistCovariant ρ θ ω U)
    {V Q : Submodule ℂ H} (hQ : Q ∈ equivalentIrreducibles (boundedAction ρ hρ) V) :
    twistImage U Q ∈ equivalentIrreducibles (boundedAction ρ hρ) (twistImage U V) := by
  obtain ⟨hQirr, hQV⟩ := hQ
  have h1 := (isIrreducibleSubrepresentation_iff_boundedAction hρ Q).2 hQirr
  have h2 :=
    (isIrreducibleSubrepresentation_iff_boundedAction hρ _).1 (hU.irreducible_twistImage h1)
  exact ⟨h2, hU.unitarilyEquivalent_twistImage hρ hQirr.2.2.1 h2.2.2.1 hQV⟩

/-- `U` maps the isotypic part of `V` onto the isotypic part of `U V`. -/
theorem twistImage_isotypicPart (hU : TwistCovariant ρ θ ω U) (V : Submodule ℂ H) :
    twistImage U (isotypicPart ρ hρ V) = isotypicPart ρ hρ (twistImage U V) :=
  twistImage_topologicalClosure_sSup U (fun _ hQ => hU.twistImage_mem_equivalentIrreducibles hρ hQ)
    (fun Q hQ => by
      have h := hU.symm.twistImage_mem_equivalentIrreducibles hρ hQ
      rwa [twistImage_symm_twistImage] at h)

/-- `U` permutes the isotypic parts. -/
theorem mem_isotypicParts_iff (hU : TwistCovariant ρ θ ω U)
    (E : Submodule ℂ H) :
    E ∈ isotypicParts ρ hρ ↔ twistImage U E ∈ isotypicParts ρ hρ := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨twistImage U V, hU.irreducible_twistImage hV, (hU.twistImage_isotypicPart hρ V).symm⟩
  · rintro ⟨V, hV, hE⟩
    refine ⟨twistImage U.symm V, hU.symm.irreducible_twistImage hV, ?_⟩
    rw [← hU.symm.twistImage_isotypicPart hρ V, hE, twistImage_symm_twistImage]

end TwistCovariant

variable (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- An irreducible subrepresentation lies in its isotypic part. -/
theorem le_isotypicPart_self {V : Submodule ℂ H} (hV : IsIrreducibleSubrepresentation ρ V) :
    V ≤ isotypicPart ρ hρ V := by
  have hV' := (isIrreducibleSubrepresentation_iff_boundedAction hρ V).1 hV
  have hmem : V ∈ equivalentIrreducibles (boundedAction ρ hρ) V :=
    ⟨hV', LinearIsometryEquiv.refl ℂ V, fun _ _ => rfl⟩
  exact (le_sSup hmem).trans (Submodule.le_topologicalClosure _)

/-- Equivalent irreducibles have the same isotypic part. -/
theorem isotypicPart_eq_of_mem_equivalentIrreducibles {V Q : Submodule ℂ H}
    (hVi : ∀ g, ∀ x ∈ V, boundedAction ρ hρ g x ∈ V)
    (hQ : Q ∈ equivalentIrreducibles (boundedAction ρ hρ) V) :
    isotypicPart ρ hρ Q = isotypicPart ρ hρ V := by
  obtain ⟨hQirr, hQV⟩ := hQ
  have h : equivalentIrreducibles (boundedAction ρ hρ) Q =
      equivalentIrreducibles (boundedAction ρ hρ) V := by
    ext R
    constructor
    · rintro ⟨hR, hRQ⟩
      exact ⟨hR, hRQ.trans hQV⟩
    · rintro ⟨hR, hRV⟩
      exact ⟨hR, hRV.trans (hQV.symm (hQ := hVi))⟩
  rw [isotypicPart, isotypicPart, h]

/-- An irreducible subrepresentation contained in the isotypic part of `V` is unitarily
equivalent to `V`: it is not orthogonal to some irreducible equivalent to `V`, and Schur's lemma
applies. -/
theorem unitarilyEquivalent_of_le_isotypicPart [CompleteSpace H] {V W : Submodule ℂ H}
    (hW : IsIrreducibleSubrepresentation ρ W) (hWV : W ≤ isotypicPart ρ hρ V) :
    UnitarilyEquivalentSubspaces (boundedAction ρ hρ) W V
      ((isIrreducibleSubrepresentation_iff_boundedAction hρ W).1 hW).2.2.1 := by
  have hW' := (isIrreducibleSubrepresentation_iff_boundedAction hρ W).1 hW
  obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.2.1
  have hex : ∃ Q ∈ equivalentIrreducibles (boundedAction ρ hρ) V, ∃ x ∈ Q,
      inner ℂ x y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : sSup (equivalentIrreducibles (boundedAction ρ hρ) V) ≤ (ℂ ∙ y)ᗮ :=
      sSup_le fun Q hQ x hx => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hcon Q hQ x hx)
    have hcl : isotypicPart ρ hρ V ≤ (ℂ ∙ y)ᗮ :=
      Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    have hyy : inner ℂ y y = (0 : ℂ) :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hcl (hWV hyW))
    exact hy0 (inner_self_eq_zero.1 hyy)
  obtain ⟨Q, ⟨hQirr, hQV⟩, x, hxQ, hxy⟩ := hex
  have hQ := (isIrreducibleSubrepresentation_iff_boundedAction hρ Q).2 hQirr
  obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero ρ hρ hQ hW
    (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ H) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) ⟨x, hxQ, y, hyW, hxy⟩
  have hQW : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) Q W hQirr.2.2.1 :=
    ⟨u, fun g z =>
      (hu g z _ (boundedAction_apply ρ hρ g z)).trans (boundedAction_apply ρ hρ g _).symm⟩
  exact (hQW.symm (hQ := hW'.2.2.1)).trans hQV

namespace TwistCovariant

/-- A unitary equivalence from `U V` to `V` gives a twisted self-intertwiner of `V`. -/
theorem exists_twistedSelfIntertwiner (hU : TwistCovariant ρ θ ω U) {V : Submodule ℂ H}
    (hUV : ∀ g, ∀ y ∈ twistImage U V, boundedAction ρ hρ g y ∈ twistImage U V)
    (h : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) (twistImage U V) V hUV) :
    ∃ A : V ≃ₗᵢ[ℂ] V, IsTwistedSelfIntertwiner ρ θ ω V A := by
  obtain ⟨e, he⟩ := h
  refine ⟨(twistImageEquiv U V).trans e, fun g x y hxy => ?_⟩
  have h1 : (⟨boundedAction ρ hρ (θ g) (twistImageEquiv U V x),
      hUV _ _ (twistImageEquiv U V x).2⟩ : twistImage U V) =
      (ω g : ℂ) • twistImageEquiv U V y := by
    apply Subtype.ext
    change boundedAction ρ hρ (θ g) (U x) = (ω g : ℂ) • U y
    rw [boundedAction_apply, hxy]
    exact hU g x
  have h2 := he (θ g) (twistImageEquiv U V x)
  rw [h1, map_smul, Submodule.coe_smul, boundedAction_apply] at h2
  exact h2.symm

/-- A twisted self-intertwiner of an invariant `V` gives a unitary equivalence from `U V`
to `V`. -/
theorem unitarilyEquivalent_of_twistedSelfIntertwiner (hU : TwistCovariant ρ θ ω U)
    {V : Submodule ℂ H} (hVi : ∀ g, ∀ x ∈ V, ρ g x ∈ V)
    (hUV : ∀ g, ∀ y ∈ twistImage U V, boundedAction ρ hρ g y ∈ twistImage U V)
    {A : V ≃ₗᵢ[ℂ] V} (hA : IsTwistedSelfIntertwiner ρ θ ω V A) :
    UnitarilyEquivalentSubspaces (boundedAction ρ hρ) (twistImage U V) V hUV := by
  refine ⟨(twistImageEquiv U V).symm.trans A, fun g y => ?_⟩
  let x : V := (twistImageEquiv U V).symm y
  let x' : V := ⟨ρ (θ.symm g) x, hVi (θ.symm g) x x.2⟩
  have hx : ((twistImageEquiv U V).symm ⟨boundedAction ρ hρ g y, hUV g y y.2⟩ : V) =
      (ω (θ.symm g) : ℂ) • x' := by
    apply Subtype.ext
    change U.symm (boundedAction ρ hρ g y) = (ω (θ.symm g) : ℂ) • ρ (θ.symm g) (U.symm y)
    rw [boundedAction_apply]
    exact hU.symm_apply_eq g y
  have hAx : ρ (θ (θ.symm g)) (A x : H) = (ω (θ.symm g) : ℂ) • (A x' : H) :=
    hA (θ.symm g) x x' rfl
  rw [MulEquiv.apply_symm_apply] at hAx
  change (A ((twistImageEquiv U V).symm ⟨boundedAction ρ hρ g y, hUV g y y.2⟩) : H) =
    boundedAction ρ hρ g (A x)
  rw [hx, map_smul, Submodule.coe_smul, boundedAction_apply, hAx]

/-- `U` fixes the isotypic part of an irreducible `V` exactly when `V` has a twisted
self-intertwiner. -/
theorem twistImage_isotypicPart_eq_iff [CompleteSpace H] (hU : TwistCovariant ρ θ ω U)
    {V : Submodule ℂ H} (hV : IsIrreducibleSubrepresentation ρ V) :
    twistImage U (isotypicPart ρ hρ V) = isotypicPart ρ hρ V ↔
      ∃ A : V ≃ₗᵢ[ℂ] V, IsTwistedSelfIntertwiner ρ θ ω V A := by
  have hW := hU.irreducible_twistImage hV
  have hW' := (isIrreducibleSubrepresentation_iff_boundedAction hρ _).1 hW
  constructor
  · intro h
    have hle : twistImage U V ≤ isotypicPart ρ hρ V := by
      rw [← h, hU.twistImage_isotypicPart hρ V]
      exact le_isotypicPart_self hρ hW
    exact hU.exists_twistedSelfIntertwiner hρ hW'.2.2.1
      (unitarilyEquivalent_of_le_isotypicPart hρ hW hle)
  · rintro ⟨A, hA⟩
    have hmem : twistImage U V ∈ equivalentIrreducibles (boundedAction ρ hρ) V :=
      ⟨hW', hU.unitarilyEquivalent_of_twistedSelfIntertwiner hρ hV.2.2.1 hW'.2.2.1 hA⟩
    rw [hU.twistImage_isotypicPart hρ V]
    exact isotypicPart_eq_of_mem_equivalentIrreducibles hρ
      ((isIrreducibleSubrepresentation_iff_boundedAction hρ V).1 hV).2.2.1 hmem

end TwistCovariant

end Transport

/-- **Transport under the twist** (Mœglin–Waldspurger X.5.1). -/
theorem transportStatement : TransportStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ θ ω U hU
  exact ⟨fun _ hV => hU.irreducible_twistImage hV, hU.twistImage_discretePart,
    fun V => hU.twistImage_isotypicPart hρ V, fun E => hU.mem_isotypicParts_iff hρ E,
    fun _ hV => hU.twistImage_isotypicPart_eq_iff hρ hV⟩

end Langlands.TraceFormula.TwistedDiscrete
