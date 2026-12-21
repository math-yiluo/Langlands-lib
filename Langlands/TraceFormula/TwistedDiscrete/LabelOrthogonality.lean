import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.Global.AdelicRestrictedProductTest

/-! # Distinct spectral labels give orthogonal selected spaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete

/-- Finite double coset representatives for a compact subgroup open relative to
`D`. The ambient group may have nondiscrete directions transverse to `D`. -/
theorem exists_isDoubleCosetTransversal {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (K D U : Subgroup A) (hK : IsCompact (K : Set A))
    (hU : IsOpen (U : Set A)) (he : K = D ⊓ U) {g : A} (hg : g ∈ D) :
    ∃ s, IsDoubleCosetTransversal K g s := by
  classical
  have hD : K ≤ D := he.le.trans inf_le_left
  have hsub : K ≤ U := he.le.trans inf_le_right
  have := QuotientGroup.discreteTopology hU
  let p : A → A ⧸ U := QuotientGroup.mk
  let S := (fun x => p (x * g)) '' (K : Set A)
  have hfin : S.Finite := (hK.image (QuotientGroup.continuous_mk.comp
    (continuous_id.mul (continuous_const (y := g))))).finite_of_discrete
  have := hfin.fintype
  choose k hk hp using (fun q : S => show ∃ x ∈ K, p (x * g) = q.val from q.property)
  refine ⟨Finset.univ.image (fun q => k q * g), ?_, ?_⟩
  · intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨k q, hk q, 1, K.one_mem, (mul_one _).symm⟩
  intro a ha b hb
  let q : S := ⟨p (a * g), a, ha, rfl⟩
  have hq : p (k q * g) = p (a * g * b) := (hp q).trans
    (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hsub hb) : p (a * g) = p (a * g * b))
  refine ⟨k q * g, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩, ?_⟩
  · rw [he]
    exact ⟨D.mul_mem (D.inv_mem (D.mul_mem (hD (hk q)) hg))
      (D.mul_mem (D.mul_mem (hD ha) hg) (hD hb)), QuotientGroup.eq.mp hq⟩
  · rintro y ⟨hy, hyK⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    have hr : r = q := Subtype.ext ((hp r).symm.trans
      ((QuotientGroup.eq.mpr (hsub hyK)).trans (hq.symm.trans (hp q))))
    rw [hr]

namespace NormalizedDiscrete

open ProperLevi

universe v

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom}
  (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (V : Finset (Langlands.Global.FinitePlace F))
local notation "H" => AdelicGroupPoints F G
local notation "K₀" => CanonicalSelectedTrace.outside (G := G) L V

/-- Each tested spherical scalar has a finite coset sum at the outside level. -/
theorem outside_transversal (hK : IsCompact (K₀ : Set H))
    (hL : ∀ x : H, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p)
    (g : H) (hg : g ∈ awayPoints F G V) : ∃ s, IsDoubleCosetTransversal K₀ g s := by
  refine exists_isDoubleCosetTransversal K₀ (awayPoints F G V)
    (offSubgroup F G V (fun p => (L p).toSubgroup)) hK
    (isOpen_offSubgroup F G V _ hL (fun p => (L p).isOpen)) ?_ hg
  ext x
  exact and_assoc.symm

/-- The infinitesimal character and the restriction of the spherical values to
`awayPoints` distinguish the members of the given family. -/
def DistinctLabels (labels : Set (Label F G hs)) (V : Finset (Langlands.Global.FinitePlace F)) : Prop :=
  ∀ i j : labels, i.val.ν = j.val.ν → Set.EqOn i.val.c j.val.c (awayPoints F G V) → i = j

/-- In particular one may extend each function of the away group by zero. -/
theorem distinctLabels_of_zero_extension (labels : Set (Label F G hs))
    (hz : ∀ i : labels, ∀ x ∉ awayPoints F G V, i.val.c x = 0) : DistinctLabels labels V := by
  intro i j hν hc
  have he : i.val.c = j.val.c := by
    funext x
    by_cases hx : x ∈ awayPoints F G V
    · exact hc hx
    exact (hz i x hx).trans (hz j x hx).symm
  apply Subtype.ext
  cases i with | mk i hi =>
    cases j with | mk j hj =>
      cases i
      cases j
      simp only at hν he ⊢
      rw [hν, he]

open scoped Classical in
/-- A canonical representative of a label with its prescribed away values. -/
def Label.zeroExtension (i : Label F G hs) : Label F G hs :=
  ⟨i.ν, (awayPoints F G V : Set H).indicator i.c⟩

theorem distinctLabels_zeroExtension (labels : Set (Label F G hs)) :
    DistinctLabels (Label.zeroExtension V '' labels) V := by
  refine distinctLabels_of_zero_extension V _ ?_
  rintro ⟨_, i, _, rfl⟩ x hx
  exact Set.indicator_of_notMem hx _

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)

omit [CompleteSpace E] in
/-- Discarding arbitrary values off the away group leaves the selection unchanged. -/
theorem Label.parts_zeroExtension (i : Label F G hs) :
    (i.zeroExtension V).parts L V ρ hρ = i.parts L V ρ hρ := by
  ext Z
  have he (W : Submodule ℂ E) : HasSphericalCharacter ρ K₀ (awayPoints F G V)
      (i.zeroExtension V).c W ↔ HasSphericalCharacter ρ K₀ (awayPoints F G V) i.c W := by
    have heq (g : H) (hg : g ∈ awayPoints F G V) : (i.zeroExtension V).c g = i.c g :=
      Set.indicator_of_mem hg _
    exact ⟨fun h g hg => heq g hg ▸ h g hg, fun h g hg => (heq g hg).symm ▸ h g hg⟩
  simp only [Label.parts, selectedParts, Set.mem_ofPred_eq, IsSelectedIrreducible, he]
  rfl

/-- On a shared isotypic part the two characters coincide wherever tested. -/
theorem Label.eq_of_common_part (hK : IsCompact (K₀ : Set H))
    (hL : ∀ x : H, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p)
    {i j : Label F G hs} {Z : isotypicParts ρ hρ}
    (hi : Z ∈ i.parts L V ρ hρ) (hj : Z ∈ j.parts L V ρ hρ) :
    i.ν = j.ν ∧ Set.EqOn i.c j.c (awayPoints F G V) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨W, hw, he⟩ := Z.property
  have heq : (⟨isotypicPart ρ hρ W, W, hw, rfl⟩ : isotypicParts ρ hρ) = Z := Subtype.ext he
  rw [← heq] at hi hj
  unfold Label.parts at hi hj
  have ha := (isotypicPart_mem_selectedParts_iff hw).mp hi
  have hb := (isotypicPart_mem_selectedParts_iff hw).mp hj
  obtain ⟨y, hy, hy0, hfix, hsmooth⟩ := ha.2.1
  constructor
  · apply AlgHom.ext
    intro z
    exact smul_left_injective ℂ hy0 ((ha.2.2.1 z ⟨y, hsmooth⟩ hy).symm.trans
      (hb.2.2.1 z ⟨y, hsmooth⟩ hy))
  intro g hg
  obtain ⟨s, htr⟩ := outside_transversal L V hK hL g hg
  exact smul_left_injective ℂ hy0 ((ha.2.2.2 g hg s htr y hy hfix).symm.trans
    (hb.2.2.2 g hg s htr y hy hfix))

/-- The closed spans of the isotypic parts of distinct labels are orthogonal. -/
theorem DistinctLabels.orthogonal {labels : Set (Label F G hs)} (hd : DistinctLabels labels V)
    (hK : IsCompact (K₀ : Set H))
    (hL : ∀ x : H, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p) :
    Pairwise fun i j : labels => selectedSpan (i.val.parts L V ρ hρ) ⟂
      selectedSpan (j.val.parts L V ρ hρ) := by
  intro i j hij
  unfold selectedSpan
  rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
  rw [← Submodule.isOrtho_iff_le, Submodule.isOrtho_iSup_left]
  intro P
  rw [Submodule.isOrtho_iSup_right]
  intro Q
  have hne : P.val ≠ Q.val := by
    intro he
    obtain ⟨hν, hc⟩ := Label.eq_of_common_part L V hρ hK hL P.property
      (show P.val ∈ j.val.parts L V ρ hρ from he.symm ▸ Q.property)
    exact hij (hd i j hν hc)
  obtain ⟨U, hU, hu⟩ := P.val.property
  obtain ⟨W, hW, hw⟩ := Q.val.property
  rw [← hu, ← hw]
  exact isotypicPart_isOrtho_of_ne hρ hU hW fun e =>
    hne (Subtype.ext (hu.symm.trans (e.trans hw)))

end NormalizedDiscrete
end Langlands.TraceFormula.TwistedDiscrete
