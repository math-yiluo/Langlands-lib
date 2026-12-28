import Langlands.TraceFormula.Ordinary.ConullInduction
import Langlands.TraceFormula.Ordinary.AffineParameters
import Langlands.TraceFormula.Ordinary.RelativeAxes

/-! # Matching affine axes on the retained inducing families -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.AffineParameters

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] (A : D.AffineParameters N V)

/-- Single constituent and avoidance of intersections with charts
whose images do not contain the whole chart under consideration. -/
def General (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h) : Prop :=
  P.constituents h ρ ξ = {P.branch h ρ ξ} ∧
    ∀ K (k : K ≤ N) (σ : P.disc K) i j,
      A.chart M h ρ i (D.parameter h ξ) ∈ Set.range (A.chart K k σ j) →
        Set.range (A.chart M h ρ i) ⊆ Set.range (A.chart K k σ j)

theorem ae_general (h : M ≤ N) (ρ : P.disc M) : ∀ᵐ ξ ∂P.axis h, A.General h ρ ξ :=
  (P.regular h ρ).and (A.ae_inclusion h ρ)

/-- General position on the part of the transpose indexed by `U` at `N`. -/
def GeneralOn (U : P.Conull) : Prop :=
  ∀ M (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h),
    ξ ∈ U.domain h ρ → A.General h ρ ξ

theorem exists_conull {W : S.Levi → Type} [∀ N, NormedAddCommGroup (W N)]
    [∀ N, NormedSpace ℝ (W N)] [∀ N, MeasurableSpace (W N)]
    (X : ∀ N, D.AffineParameters N (W N)) :
    ∃ U : P.Conull, ∀ N, (X N).GeneralOn U := by
  have hex (M N : S.Levi) (h : M ≤ N) (ρ : P.disc M) :=
    exists_measurable_superset_of_null (ae_iff.mp ((X N).ae_general h ρ))
  choose s hs hm hz using hex
  let U : P.Conull := {
    domain := fun {M N} h ρ => (s M N h ρ)ᶜ
    measurable := fun h ρ => (hm _ _ h ρ).compl
    full := fun h ρ => by
      rw [ae_iff]
      simpa using hz _ _ h ρ }
  refine ⟨U, fun N M h ρ ξ hξ => ?_⟩
  by_contra hn
  exact hξ (hs M N h ρ hn)

omit [MeasurableSpace V] in
private theorem match_affine {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →ᵃ[ℝ] V) (g : Y →ᵃ[ℝ] V)
    (hg : Function.Injective g) (hr : Set.range f = Set.range g) (ho : f 0 = g 0)
    (hn : ∀ x y, f x = g y → ‖x‖ = ‖y‖) :
    ∃ e : X ≃ₗᵢ[ℝ] Y, ∀ x, f x = g (e x) := by
  choose u hu using fun x => (show f x ∈ Set.range g from hr ▸ Set.mem_range_self x)
  have hl (x : X) : g.linear (u x) = f.linear x := by
    have h1 := g.linear_apply_vsub (u x) 0
    have h2 := f.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero, hu, ho] at h1 h2
    exact h1.trans h2.symm
  have hi := g.linear_injective_iff.mpr hg
  let v : X →ₗᵢ[ℝ] Y := {
    toFun := u
    map_add' := fun x y => hi (by rw [hl, map_add, map_add, hl, hl])
    map_smul' := fun r x => hi (by simp only [RingHom.id_apply, hl, map_smul])
    norm_map' := fun x => (hn x (u x) (hu x).symm).symm }
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨x,hx⟩ := (show g y ∈ Set.range f from hr.symm ▸ Set.mem_range_self y)
    exact ⟨x, hg ((hu x).trans hx)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective v hv, fun x => (hu x).symm⟩

variable {U : P.Conull} {A}

/-- A coincidence of retained constituents identifies entire affine charts
by a linear isometry taking one twist parameter to the other. -/
theorem matching (ha : A.GeneralOn U) (hr : A.Radial)
    {h : M ≤ N} {k : K ≤ N} {ρ : P.disc M} {σ : P.disc K}
    {ξ : L.RelativeTwists h} {η : L.RelativeTwists k} {π : L.Rep N}
    (hx : π ∈ U.families.constituents h ρ ξ) (hy : π ∈ U.families.constituents k σ η) :
    ∃ i j, ∃ e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ),
      (∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)) ∧
        e (D.parameter h ξ) = D.parameter k η := by
  obtain ⟨hξ, hπ⟩ := (U.mem_iff h ρ ξ π).mp hx
  obtain ⟨hη, hπ'⟩ := (U.mem_iff k σ η π).mp hy
  obtain ⟨i,hi⟩ := A.occurs M h ρ ξ π hπ
  obtain ⟨j,hj⟩ := A.occurs K k σ η π hπ'
  have hf := (ha M h ρ ξ hξ).2 K k σ i j ⟨_, hj.trans hi.symm⟩
  have hg := (ha K k σ η hη).2 M h ρ j i ⟨_, hi.trans hj.symm⟩
  have hn (x y) (he : A.chart M h ρ i x = A.chart K k σ j y) : ‖x‖ = ‖y‖ := by
    have he' := hr M h ρ i x
    rw [he, hr] at he'
    nlinarith [norm_nonneg x, norm_nonneg y]
  obtain ⟨e,he⟩ := match_affine _ _ (A.injective K k σ j) (Set.Subset.antisymm hf hg)
    (A.same_origin hr hf) hn
  exact ⟨i,j,e,he,A.injective K k σ j ((he _).symm.trans (hi.trans hj.symm))⟩

theorem no_proper (ha : A.GeneralOn U) (hr : A.Radial)
    (hs : ∀ M : S.Levi, M < N → D.a M ≠ D.a N) (ρ : P.disc N)
    (x : U.families.Occurrence N ρ.val) : ¬ x.source < N := by
  intro hx
  have hd : ρ.val ∈ U.families.constituents (le_refl N) ρ 1 := by
    exact (U.mem_iff (le_refl N) ρ 1 ρ.val).mpr
      ⟨U.diagonal_mem ρ 1, by simp [P.diagonal]⟩
  obtain ⟨_,_,e,_,_⟩ := matching ha hr
    (show ρ.val ∈ U.families.constituents x.le x.rho x.twist from
      Multiset.count_pos.mp (Fin.pos x.copy)) hd
  have hz : D.a x.source ⊓ (D.a N)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
    have he : e ⟨y,hy⟩ = 0 := by
      apply Subtype.ext
      have hm := (e ⟨y,hy⟩).property
      exact (Submodule.eq_bot_iff _).mp (D.a N).inf_orthogonal_eq_bot _ hm
    exact congrArg Subtype.val (e.injective (he.trans (map_zero e).symm))
  apply hs x.source hx
  have he := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (D.antitone_a x.le)
  rw [inf_comm, hz, sup_bot_eq] at he
  exact he.symm

theorem coefficient_diagonal (ha : A.GeneralOn U) (hr : A.Radial)
    (hs : ∀ M : S.Levi, M < N → D.a M ≠ D.a N) (ρ : P.disc N) :
    spectralCoefficient (U.outside D) N ρ.val = C.discrete N ρ :=
  spectralCoefficient_of_no_proper (U.outside D) ρ (no_proper ha hr hs ρ)

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.AffineParameters
