import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroActionProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareStatement

/-! # Reducing the transfer square to a comparison on inducing forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y X' Y' : InducingParabolic D M}

local notation "Ad" => AdelicGroupPoints F G

/-- Pointwise transfer on the untwisted section coordinates of a realized action. -/
def transferValue (θ : Ad ≃* Ad) (ω ξ : Ad →* Circle) (d b : Ad)
    (v : Ad → ℂ) (g : Ad) : ℂ :=
  (ξ g : ℂ)⁻¹ * ((ω (point θ d b g) : ℂ) * ((ξ (point θ d b g) : ℂ) * v (point θ d b g)))

/-- Translating on the target replaces the moving element `a` by any `b`. -/
theorem translated_transfer
    {θ : Ad ≃* Ad} {ω ξ : Ad →* Circle} {d a : Ad}
    {Γ : Subgroup Ad} {hω : ∀ x ∈ Γ, ω x = 1}
    (P : X.RealizedAction ξ Γ) (Q : Y.RealizedAction ξ (Γ.map (adjoint θ d).toMonoidHom))
    {T : X.Space ≃ₗᵢ[ℂ] Y.Space} (hT : RealizesTransfer θ ω Γ hω d a P.R Q.R T)
    (b : Ad) {v : Ad → ℂ} {x : X.Space} (hv : X.IsSection x v) :
    Y.IsSection (characterTwist Q.ρ ξ (b * a⁻¹) (T x)) (transferValue θ ω ξ d b v) := by
  rcases (P.model.graph x v).mpr hv with ⟨u, rfl, he⟩
  obtain ⟨ht, ht'⟩ := hT
  apply (Q.model.graph _ _).mp
  refine ⟨⟨_, Q.R.invariant _ _ (ht _ u.property)⟩, rfl, ?_⟩
  rw [Q.R.equivariant _ ⟨T u, ht _ u.property⟩, ht' u]
  funext g
  change (transfer θ ω Γ hω d a (P.R.eval u)).val (g * (b * a⁻¹)) =
    (ξ g : ℂ) * transferValue θ ω ξ d b v g
  have hpt : point θ d a (g * (b * a⁻¹)) = point θ d b g := by
    unfold point
    congr 1
    group
  rw [transfer_apply, hpt, he, transferValue, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

theorem expansion_section {A : X.Space →L[ℂ] X'.Space} (hA : X.IsStandardAtZero X' A)
    {v : Ad → ℂ} {x : X.Space} (hv : X.IsForm v) (hx : X.Represents x v)
    {m : ℕ} {ψ : Fin m → Ad → ℂ} {c : Fin m → ComplexCharacterParameter F X.P → ℂ}
    {Ω : Set (ComplexCharacterParameter F X.P)} (he : X.Expansion X' v ψ c Ω) :
    X'.IsSection (A x) (fun g => ∑ j, c j 0 * ψ j g) := by
  refine ⟨continuous_finsetSum _ (fun j _ => continuous_const.mul (he.1 j).1.2.1.1),
    ?_, ?_, hA hv hx he⟩
  · intro y hy g
    exact Finset.sum_congr rfl fun j _ => congrArg (c j 0 * ·) ((he.1 j).1.1 y hy g)
  · intro y hy g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(he.1 j).2.1 y hy g, mul_left_comm]

/-- Pointwise equality at zero on the two sides for a suitable auxiliary
translate, which is allowed to depend on the input form. -/
def ExpansionComparison (X Y X' Y' : InducingParabolic D M)
    (θ : Ad ≃* Ad) (ω ξ : Ad →* Circle) (d : Ad) : Prop :=
  ∀ v, X.IsForm v → ∃ b, Y.IsForm (transferValue θ ω ξ d b v) ∧
    ∀ {m n : ℕ} {ψ : Fin m → Ad → ℂ} {φ : Fin n → Ad → ℂ}
      {c : Fin m → ComplexCharacterParameter F X.P → ℂ}
      {k : Fin n → ComplexCharacterParameter F Y.P → ℂ}
      {Ω : Set (ComplexCharacterParameter F X.P)} {V : Set (ComplexCharacterParameter F Y.P)},
      X.Expansion X' v ψ c Ω → Y.Expansion Y' (transferValue θ ω ξ d b v) φ k V →
      transferValue θ ω ξ d b (fun g => ∑ j, c j 0 * ψ j g) =
        fun g => ∑ j, k j 0 * φ j g

theorem ExpansionComparison.square
    {θ : Ad ≃* Ad} {ω ξ : Ad →* Circle} {d a : Ad}
    {Γ Γ' : Subgroup Ad} {hω : ∀ x ∈ Γ, ω x = 1} {hω' : ∀ x ∈ Γ', ω x = 1}
    (hc : ExpansionComparison X Y X' Y' θ ω ξ d)
    (hX : X.Compatible X') (hY : Y.Compatible Y')
    (P : X.RealizedAction ξ Γ) (Q : Y.RealizedAction ξ (Γ.map (adjoint θ d).toMonoidHom))
    (P' : X'.RealizedAction ξ Γ') (Q' : Y'.RealizedAction ξ (Γ'.map (adjoint θ d).toMonoidHom))
    {T : X.Space ≃ₗᵢ[ℂ] Y.Space} {T' : X'.Space ≃ₗᵢ[ℂ] Y'.Space}
    (hT : RealizesTransfer θ ω Γ hω d a P.R Q.R T)
    (hT' : RealizesTransfer θ ω Γ' hω' d a P'.R Q'.R T')
    (A : X.Space ≃ₗᵢ[ℂ] X'.Space) (B : Y.Space ≃ₗᵢ[ℂ] Y'.Space)
    (hA : X.IsStandardAtZero X' (A : X.Space →L[ℂ] X'.Space))
    (hB : Y.IsStandardAtZero Y' (B : Y.Space →L[ℂ] Y'.Space)) :
    ∀ x, T' (A x) = B (T x) := by
  suffices h : (T' : X'.Space →L[ℂ] Y'.Space).comp (A : X.Space →L[ℂ] X'.Space) =
      (B : Y.Space →L[ℂ] Y'.Space).comp (T : X.Space →L[ℂ] Y.Space) from
    fun x => DFunLike.congr_fun h x
  have hb := (standardAtZeroAction Y Y' hY Q.ρ Q'.ρ Q.right Q'.right B hB).2 ξ
  apply ext_on_forms
  intro v hv x hx
  obtain ⟨b, hvb, he⟩ := hc v hv
  obtain ⟨_, _, _, _, ex⟩ := hX.expansion v hv
  obtain ⟨_, _, _, _, ey⟩ := hY.expansion _ hvb
  have hsv : X.IsSection x v := ⟨hv.1.2.1.1, hv.1.1, hv.2.1, hx⟩
  have hy := translated_transfer P Q hT b hsv
  have hy' := translated_transfer P' Q' hT' b (expansion_section hA hv hx ex)
  rw [he ex ey] at hy'
  have eq : characterTwist Q'.ρ ξ (b * a⁻¹) (T' (A x)) =
      B (characterTwist Q.ρ ξ (b * a⁻¹) (T x)) :=
    Subtype.ext (Lp.ext (hy'.2.2.2.trans (hB hvb hy.2.2.2 ey).symm))
  rw [hb] at eq
  change T' (A x) = B (T x)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← norm_characterTwist Q'.right.norm ξ (b * a⁻¹), map_sub, eq, sub_self, norm_zero]

end InducingParabolic

/-- To obtain the square at every moving element, it suffices to compare
finite expansions on the inducing forms, with no choice of realizations. -/
theorem transferSquare_of_expansionComparison
    (hcompare : ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
      {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X Y X' Y' : InducingParabolic D M)
      (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (d : AdelicGroupPoints F G),
      X.Transport Y (adjoint θ d) → X'.Transport Y' (adjoint θ d) →
      X.Compatible X' → Y.Compatible Y' →
      ∀ ω ξ : AdelicGroupPoints F G →* Circle,
      (∀ x ∈ parabolicQuotientSubgroup F X.p X.iU X.l, ω x = 1) →
      (∀ x ∈ parabolicQuotientSubgroup F X'.p X'.iU X'.l, ω x = 1) →
      (∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, ω x = 1) →
      Continuous ω → Continuous ξ → (∀ x ∈ normOneSubgroup F G, ξ x = 1) →
      (∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ξ (adjoint θ d z) = ξ z * ω z) →
      InducingParabolic.ExpansionComparison X Y X' Y' θ ω ξ d) :
    TransferSquareStatement := by
  intro F _ _ G _ _ _ D M _ _ X Y X' Y' θ d a h h' hX hY Γ Γ' ω ξ hω hω' hr hc hc' hn hz
    P Q P' Q' T T' hT hT' A B hA hB
  have he := hcompare F G X Y X' Y' θ d h h' hX hY ω ξ
    (by rw [← P.model.subgroup]; exact hω)
    (by rw [← P'.model.subgroup]; exact hω') hr hc hc' hn hz
  exact he.square hX hY P Q P' Q' hT hT' A B hA hB

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
