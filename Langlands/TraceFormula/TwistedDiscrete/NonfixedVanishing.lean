import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Vanishing of nonfixed diagonal blocks of a twisted test operator -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis

universe uG uH

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Representation ℂ G H} {θ : G ≃* G} {ω : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
  {P V W : Submodule ℂ H}

namespace TwistCovariant

/-- Covariance carries invariant subspaces to invariant subspaces. -/
theorem image_invariant (hU : TwistCovariant ρ θ ω U)
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) :
    ∀ g, ∀ y ∈ twistImage U P, ρ g y ∈ twistImage U P := by
  rintro g _ ⟨x, hx, rfl⟩
  obtain ⟨g, rfl⟩ := θ.surjective g
  change ρ (θ g) (U x) ∈ twistImage U P
  rw [hU g x]
  exact (twistImage U P).smul_mem _ ⟨ρ g x, hP g x hx, rfl⟩

/-- The image of an irreducible subrepresentation under the twist is irreducible. -/
theorem image_irreducible (hU : TwistCovariant ρ θ ω U)
    (hP : IsIrreducibleSubrepresentation ρ P) :
    IsIrreducibleSubrepresentation ρ (twistImage U P) := by
  refine ⟨U.toHomeomorph.isClosedMap _ hP.1, Submodule.map_ne_bot_iff.mpr hP.2.1,
    hU.image_invariant hP.2.2.1, ?_⟩
  intro Q hQ hc hi
  let R := Q.comap U.toLinearEquiv.toLinearMap
  have hR : R ≤ P := by
    rw [← Submodule.comap_map_eq_of_injective U.injective P]
    exact Submodule.comap_mono hQ
  have hRi : ∀ g, ∀ x ∈ R, ρ g x ∈ R := by
    intro g x hx
    change U (ρ g x) ∈ Q
    have hy := hi (θ g) (U x) hx
    rw [hU g x] at hy
    exact (Q.smul_mem_iff (Circle.coe_ne_zero (ω g))).mp hy
  have hmap : twistImage U R = Q := Submodule.map_comap_eq_of_surjective U.surjective Q
  rw [← hmap]
  rcases hP.2.2.2 R hR (hc.preimage U.continuous) hRi with h | h
  · left
    rw [h, twistImage, Submodule.map_bot]
  · exact Or.inr (congrArg (twistImage U) h)

end TwistCovariant

variable (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

private theorem irreducible_iff_bounded : IsIrreducibleSubrepresentation ρ P ↔
    IsIrreducibleInvariantSubspace (boundedAction ρ hρ) P := by
  unfold IsIrreducibleSubrepresentation IsIrreducibleInvariantSubspace
  simp only [boundedAction_apply]
  exact and_left_comm

/-- Conjugation by the twist carries copies of `V` to copies of `U V`. -/
theorem TwistCovariant.image_mem_equivalentIrreducibles (hU : TwistCovariant ρ θ ω U)
    (hPV : P ∈ equivalentIrreducibles (boundedAction ρ hρ) V) :
    twistImage U P ∈ equivalentIrreducibles (boundedAction ρ hρ) (twistImage U V) := by
  obtain ⟨hP, e, he⟩ := hPV
  have hi := (irreducible_iff_bounded hρ).mp
    (hU.image_irreducible ((irreducible_iff_bounded hρ).mpr hP))
  refine ⟨hi, ((twistImageEquiv U P).symm.trans e).trans (twistImageEquiv U V), ?_⟩
  intro g y
  obtain ⟨g, rfl⟩ := θ.surjective g
  obtain ⟨x, rfl⟩ := (twistImageEquiv U P).surjective y
  let z : P := ⟨boundedAction ρ hρ g x, hP.2.2.1 g x x.2⟩
  have hz : (twistImageEquiv U P).symm
      ⟨boundedAction ρ hρ (θ g) (twistImageEquiv U P x), hi.2.2.1 _ _ (twistImageEquiv U P x).2⟩ =
      (ω g : ℂ) • z := by
    apply (twistImageEquiv U P).injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul]
    apply Subtype.ext
    exact hU g x
  simp only [LinearIsometryEquiv.trans_apply, hz, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hez : (e z : H) = ρ g (e x) := he g x
  change (ω g : ℂ) • U (e z) = ρ (θ g) (U (e x))
  rw [hez, hU g]

private theorem TwistCovariant.image_isotypicPart_le (hU : TwistCovariant ρ θ ω U)
    (V : Submodule ℂ H) :
    twistImage U (isotypicPart ρ hρ V) ≤ isotypicPart ρ hρ (twistImage U V) := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine Submodule.topologicalClosure_minimal _ (sSup_le ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage U.continuous)
  intro P hP
  exact Submodule.map_le_iff_le_comap.mp
    ((le_sSup (hU.image_mem_equivalentIrreducibles hρ hP)).trans
      (Submodule.le_topologicalClosure _))

/-- A twist takes the entire isotypic part of `V` onto that of its image. -/
theorem TwistCovariant.image_isotypicPart (hU : TwistCovariant ρ θ ω U) (V : Submodule ℂ H) :
    twistImage U (isotypicPart ρ hρ V) = isotypicPart ρ hρ (twistImage U V) := by
  refine le_antisymm (hU.image_isotypicPart_le hρ V) ?_
  have hinv : TwistCovariant ρ θ.symm (ω.comp θ.symm.toMonoidHom)⁻¹ U.symm := by
    intro g x
    apply U.injective
    change U (ρ (θ.symm g) (U.symm x)) = U ((ω (θ.symm g) : ℂ)⁻¹ • U.symm (ρ g x))
    have h := hU (θ.symm g) (U.symm x)
    rw [θ.apply_symm_apply, U.apply_symm_apply] at h
    rw [map_smul, U.apply_symm_apply, h, inv_smul_smul₀ (Circle.coe_ne_zero _)]
  have hle := hinv.image_isotypicPart_le hρ (twistImage U V)
  have hcancel : twistImage U.symm (twistImage U V) = V := by
    ext x
    rw [mem_twistImage]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (U.symm_apply_apply y).symm ▸ hy
    · exact fun hx => ⟨U x, ⟨x, hx, rfl⟩, U.symm_apply_apply x⟩
  rw [hcancel] at hle
  exact fun x hx => ⟨U.symm x, hle ⟨x, hx, rfl⟩, U.apply_symm_apply x⟩

/-- Equivalent irreducibles specify the same family of copies. -/
private theorem isotypicPart_eq_of_equiv (hV : IsIrreducibleSubrepresentation ρ V)
    (hW : IsIrreducibleSubrepresentation ρ W)
    (e : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) V W hV.2.2.1) :
    isotypicPart ρ hρ V = isotypicPart ρ hρ W := by
  have heq : equivalentIrreducibles (boundedAction ρ hρ) V =
      equivalentIrreducibles (boundedAction ρ hρ) W := by
    ext P
    constructor
    · rintro ⟨hP, hPV⟩
      exact ⟨hP, hPV.trans e⟩
    · rintro ⟨hP, hPW⟩
      exact ⟨hP, hPW.trans (e.symm (hQ := hW.2.2.1))⟩
  rw [isotypicPart, isotypicPart, heq]

variable [CompleteSpace H]

/-- Distinct isotypic parts of irreducible subrepresentations are orthogonal. -/
theorem isotypicPart_isOrtho_of_ne (hV : IsIrreducibleSubrepresentation ρ V)
    (hW : IsIrreducibleSubrepresentation ρ W)
    (hne : isotypicPart ρ hρ V ≠ isotypicPart ρ hρ W) :
    (isotypicPart ρ hρ V).IsOrtho (isotypicPart ρ hρ W) := by
  apply Submodule.isOrtho_iff_le.mpr
  refine Submodule.topologicalClosure_minimal _ (sSup_le ?_) (Submodule.isClosed_orthogonal _)
  rintro P ⟨hP, hPV⟩
  apply Submodule.IsOrtho.ge
  apply Submodule.isOrtho_iff_le.mpr
  refine Submodule.topologicalClosure_minimal _ (sSup_le ?_) P.isClosed_orthogonal
  rintro Q ⟨hQ, hQW⟩
  apply Submodule.IsOrtho.ge
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  by_contra hxy
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_inner_ne_zero ρ hρ
    ((irreducible_iff_bounded hρ).mpr hP) ((irreducible_iff_bounded hρ).mpr hQ)
    (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ H)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ⟨x, hx, y, hy, hxy⟩
  have hPQ : UnitarilyEquivalentSubspaces (boundedAction ρ hρ) P Q hP.2.2.1 :=
    ⟨e, fun g v => he g v _ rfl⟩
  exact hne (isotypicPart_eq_of_equiv hρ hV hW
    ((hPV.symm (hQ := hV.2.2.1)).trans (hPQ.trans hQW)))

/-- Every bicommutant operator preserves each closed isotypic part. -/
theorem IsInBicommutant.mapsTo_isotypicPart {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X)
    (V : Submodule ℂ H) : ∀ x ∈ isotypicPart ρ hρ V, X x ∈ isotypicPart ρ hρ V := by
  let E := isotypicPart ρ hρ V
  have hi : ∀ g, ∀ x ∈ E, ρ g x ∈ E :=
    topologicalClosure_sSup_invariant ρ hρ _ fun _ hP => hP.choose.2.2.1
  have hcomm := hX E.starProjection (starProjection_map_comm ρ hρ hi)
  intro x hx
  have h : X (E.starProjection x) = E.starProjection (X x) :=
    congrArg (fun T : H →L[ℂ] H => T x) hcomm.eq
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
  exact Submodule.starProjection_eq_self_iff.mp h.symm

/-- On a moved isotypic part the full compression of `X U` vanishes. -/
theorem nonfixedVanishing : NonfixedVanishingStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ θ ω U hU X hX V hV hne
  rw [hU.image_isotypicPart hρ V] at hne ⊢
  have ho := isotypicPart_isOrtho_of_ne hρ (hU.image_irreducible hV) hV hne
  refine ⟨ho, ?_⟩
  ext1 x
  change (isotypicPart ρ hρ V).orthogonalProjectionOnto (X (U x)) = 0
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  have hx : U x ∈ isotypicPart ρ hρ (twistImage U V) := by
    rw [← hU.image_isotypicPart hρ V]
    exact ⟨x, x.2, rfl⟩
  exact ho.le (hX.mapsTo_isotypicPart hρ _ _ hx)

end Langlands.TraceFormula.TwistedDiscrete
