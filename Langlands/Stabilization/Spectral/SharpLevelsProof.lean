import Langlands.Stabilization.Spectral.SharpLevels
import Langlands.Stabilization.Spectral.SharpSupportProof
import Langlands.Stabilization.Spectral.SharpProjectionProof

/-! # Support and insertion of projected units -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme

universe w z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {V U : Finset (Place F)}

namespace GlobalAction

variable (A : GlobalAction.{w} D)

def locals (U : Finset (Place F)) (χ : A.C V) : Characters D U :=
  fun u => ⟨A.component χ u, A.extends_omega χ u⟩

theorem locals_injective (h : V ⊆ U) (hu : A.Large U) :
    Function.Injective (A.locals (V := V) U) := by
  intro χ ψ he
  exact A.unique_of_large h hu (funext fun u => congrArg Subtype.val (congrFun he u))

/-- Remove the new compact coordinates one at a time. -/
theorem descends (χ : A.C U) (h : V ⊆ U)
    (hc : ∀ u ∈ U, u ∉ V → A.K u ≤ (A.component χ u).ker) :
    ∀ k, A.Away V k → χ.val k = 1 := by
  suffices ∀ S : Finset (Place F), S ⊆ U → ∀ k, A.Away V k →
      (∀ u ∈ U, u ∉ S → k u = 1) → χ.val k = 1 from
    fun k hk => this U Finset.Subset.rfl k hk (fun _ hu hn => (hn hu).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ k hk he
    exact χ.property.2.2.2 k ⟨fun u hu => he u hu (Finset.notMem_empty _),
      fun u hu => hk.2 u (fun hv => hu (h hv))⟩
  | @insert v S _ ih =>
    intro hs k hk he
    have hv := hs (Finset.mem_insert_self v S)
    by_cases hm : v ∈ V
    · apply ih (Finset.Subset.trans (Finset.subset_insert _ _) hs) k hk
      intro u hu hn
      by_cases huv : u = v
      · exact hk.1 u (huv.symm ▸ hm)
      · exact he u hu (by simp [huv, hn])
    have ha : χ.val (A.single v (k v)) = 1 := hc v hv hm (hk.2 v hm)
    let y := (A.single v (k v))⁻¹ * k
    have hy (u : Place F) (hne : u ≠ v) : y u = k u := by
      simp only [y, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
        A.single_ne _ hne, inv_one, one_mul]
    have hyv : y v = 1 := by
      simp only [y, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
        single_same, inv_mul_cancel]
    have haway : A.Away V y := by
      constructor
      · intro u hu
        rw [hy u (fun huv => hm (huv ▸ hu)), hk.1 u hu]
      · intro u hu
        by_cases huv : u = v
        · subst u
          rw [hyv]
          exact (A.K v).one_mem
        · rw [hy u huv]
          exact hk.2 u hu
    have he' : χ.val y = 1 := by
      apply ih (Finset.Subset.trans (Finset.subset_insert _ _) hs) y haway
      intro u hu hn
      by_cases huv : u = v
      · subst u
        exact hyv
      · rw [hy u huv]
        exact he u hu (by simp [huv, hn])
    simpa only [y, map_mul, map_inv, ha, inv_one, one_mul] using he'

end GlobalAction

namespace TensorSystem

variable {A : GlobalAction.{w} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M} {ram : Finset (Place F)} (B : TensorSystem T ram)

theorem projected (hr : ram ⊆ V) (ξ : Characters D V) (f : A.Factors V) :
    T.Projected ξ (B.tensor V (B.project ξ f)) := by
  refine ⟨B.outside hr _, ?_⟩
  intro u a
  rw [B.equivariant hr]
  have he : (A.action u).act a (B.project ξ f u) =
      ((ξ u).val a : ℂ)⁻¹ • B.project ξ f u :=
    (B.transfer u).act_project (B.reps u) (f u) (ξ u) a
  rw [he, MultilinearMap.map_update_smul, Function.update_eq_self]

theorem extension_of_value (hr : ram ⊆ V) (hv : A.Large V)
    (ξ : Characters D V) (f : A.Factors V) (hn : B.value (B.project ξ f) ≠ 0) :
    ∃ χ : A.C V, GlobalAction.Extends χ ξ := by
  obtain ⟨χ, hχ, _⟩ := T.character hv (B.projected hr ξ f) hn
  exact ⟨χ, hχ⟩

theorem local_sum (u : Place F) (f : A.Factor u)
    [Fintype (Extension (D.localTwist u) (Sharp.omega D u))] :
    (∑ ξ : Extension (D.localTwist u) (Sharp.omega D u),
      (A.action u).project (B.reps u) ξ f) = f := by
  refine Eq.trans ?_ ((B.transfer u).sum_project (B.reps u) f)
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ξ _ hn
  by_contra hx
  obtain ⟨e, he, _⟩ := (B.transfer u).project_ne_zero (B.reps u) f ξ hx
  apply hn
  let _ := Fintype.ofFinite (A.diagram u).E
  exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩

theorem expand_value (f : A.Factors V)
    [∀ u : V, Fintype (Extension (D.localTwist u) (Sharp.omega D u))] :
    B.value f = ∑ ξ : Characters D V, B.value (B.project ξ f) := by
  let g := fun (u : V) (ξ : Extension (D.localTwist u) (Sharp.omega D u)) =>
    (A.action u).project (B.reps u) ξ (f u)
  have he : (fun u : V => ∑ ξ, g u ξ) = f := funext fun u => B.local_sum u (f u)
  have hs := (B.tensor V).map_sum g
  rw [he] at hs
  unfold value
  rw [hs, map_sum]
  rfl

theorem decomposition (hr : ram ⊆ V) (hv : A.Large V) (f : A.Factors V) :
    B.value f = ∑' χ : A.C V, B.value (B.globalProject χ f) := by
  let _ : ∀ u : V, Fintype (Extension (D.localTwist u) (Sharp.omega D u)) :=
    fun u => @Fintype.ofFinite _ ((A.action u).finite_extensions _)
  let _ := @Fintype.ofFinite _ (A.finite_of_large Finset.Subset.rfl hv)
  rw [tsum_fintype, B.expand_value f]
  symm
  refine Fintype.sum_of_injective (A.locals V) (A.locals_injective Finset.Subset.rfl hv)
    _ _ ?_ (fun _ => rfl)
  intro ξ hx
  by_contra hn
  obtain ⟨χ, hχ⟩ := B.extension_of_value hr hv ξ f hn
  exact hx ⟨χ, funext fun u => Subtype.ext (hχ u)⟩

theorem double_project (u : Place F) (f : A.Factor u)
    (ξ ζ : Extension (D.localTwist u) (Sharp.omega D u)) :
    (A.action u).project (B.reps u) ζ ((A.action u).project (B.reps u) ξ f) =
      if ζ = ξ then (A.action u).project (B.reps u) ξ f else 0 := by
  apply (B.transfer u).separates
  funext e
  rw [(B.transfer u).transfer_project, (B.transfer u).transfer_project]
  by_cases he : ζ = ξ
  · subst ζ
    rw [ite_eq_left rfl, (B.transfer u).transfer_project]
    by_cases h : (B.transfer u).omegaSharp e = ξ <;> simp [h]
  · rw [ite_eq_right he, map_zero, Pi.zero_apply]
    split
    · next h => exact ite_eq_right (fun h' => he (h.symm.trans h'))
    · rfl

theorem unit_kernel (u : Place F) (hu : u ∉ ram)
    (ζ : Extension (D.localTwist u) (Sharp.omega D u))
    (hne : (A.action u).project (B.reps u) ζ (B.unit u) ≠ 0) :
    A.K u ≤ ζ.val.ker := by
  obtain ⟨K, I, hk, hi⟩ := B.spherical u hu
  exact (B.transfer u).unit_support (B.reps u) (B.unit u) ζ K (A.K u) I hk hi hne

theorem project_idem (u : Place F) (f : A.Factor u)
    (ξ : Extension (D.localTwist u) (Sharp.omega D u)) :
    (A.action u).project (B.reps u) ξ ((A.action u).project (B.reps u) ξ f) =
      (A.action u).project (B.reps u) ξ f := by
  rw [B.double_project, ite_eq_left rfl]

theorem project_agree (u : Place F) (f : A.Factor u)
    (ξ ζ : Extension (D.localTwist u) (Sharp.omega D u))
    (hn : (A.action u).project (B.reps u) ζ ((A.action u).project (B.reps u) ξ f) ≠ 0) :
    ζ = ξ := by
  by_contra h
  exact hn ((B.double_project u f ξ ζ).trans (ite_eq_right h))

theorem new_coordinate (hr : ram ⊆ V) (ζ : Characters D U) (f : A.Factors V)
    (u : U) (hv : u.val ∉ V)
    (hne : B.project ζ (GlobalAction.enlarge B.unit U f) u ≠ 0) :
    A.K u ≤ (ζ u).val.ker := by
  apply B.unit_kernel u (fun hm => hv (hr hm)) (ζ u)
  have hg : GlobalAction.enlarge B.unit U f u = B.unit u := dite_eq_right hv
  unfold project at hne
  rw [hg] at hne
  exact hne

private def localExtension (ξ : Characters D V) (u : Place F) (hv : u ∈ V) :
    Extension (D.localTwist u) (Sharp.omega D u) := ξ ⟨u, hv⟩

theorem old_coordinate (ξ : Characters D V) (ζ : Characters D U) (f : A.Factors V)
    (u : Place F) (hu : u ∈ U) (hv : u ∈ V)
    (hne : B.project ζ (GlobalAction.enlarge B.unit U (B.project ξ f)) ⟨u, hu⟩ ≠ 0) :
    localExtension ζ u hu = localExtension ξ u hv := by
  have hg : GlobalAction.enlarge B.unit U (B.project ξ f) ⟨u, hu⟩ =
      B.project ξ f ⟨u, hv⟩ := dite_eq_left hv
  change (A.action u).project (B.reps u) (localExtension ζ u hu)
    (GlobalAction.enlarge B.unit U (B.project ξ f) ⟨u, hu⟩) ≠ 0 at hne
  rw [hg] at hne
  exact B.project_agree u (f ⟨u, hv⟩) (localExtension ξ u hv) (localExtension ζ u hu) hne

theorem supported (hr : ram ⊆ V) (h : V ⊆ U) (hu : A.Large U)
    (ξ : Characters D V) (ζ : Characters D U) (f : A.Factors V)
    (hn : B.value (B.project ζ (GlobalAction.enlarge B.unit U (B.project ξ f))) ≠ 0) :
    ∃ χ : A.C V, GlobalAction.Extends χ ξ ∧ A.locals U χ = ζ := by
  let g := GlobalAction.enlarge B.unit U (B.project ξ f)
  have hne (u : U) : B.project ζ g u ≠ 0 := by
    intro hz
    apply hn
    change T.trace (B.tensor U (B.project ζ g)) = 0
    rw [(B.tensor U).map_coord_zero u hz, map_zero]
  obtain ⟨ψ, hψ⟩ := B.extension_of_value (hr.trans h) hu ζ g hn
  have hc (u : Place F) (hu' : u ∈ U) (hv : u ∉ V) : A.K u ≤ (A.component ψ u).ker := by
    rw [hψ ⟨u, hu'⟩]
    exact B.new_coordinate hr ζ (B.project ξ f) ⟨u, hu'⟩ hv (hne ⟨u, hu'⟩)
  let χ : A.C V := ⟨ψ.val, ψ.property.1, ψ.property.2.1, ψ.property.2.2.1, A.descends ψ h hc⟩
  refine ⟨χ, ?_, funext fun u => Subtype.ext (hψ u)⟩
  intro u
  let v : U := ⟨u.val, h u.property⟩
  have he := B.old_coordinate ξ ζ f u.val (h u.property) u.property (hne v)
  change A.component ψ u.val = (localExtension ξ u.val u.property).val
  rw [← he]
  exact hψ v

theorem vanish (hr : ram ⊆ V) (h : V ⊆ U) (hu : A.Large U)
    (f : A.Factors V) (ξ : Characters D V) (hn : ¬ ∃ χ : A.C V, GlobalAction.Extends χ ξ) :
    B.value (B.project ξ f) = 0 := by
  let _ : ∀ u : U, Fintype (Extension (D.localTwist u) (Sharp.omega D u)) :=
    fun u => @Fintype.ofFinite _ ((A.action u).finite_extensions _)
  have he : B.value (B.project ξ f) =
      B.value (GlobalAction.enlarge B.unit U (B.project ξ f)) :=
    congrArg T.trace (B.refine_level hr h _).symm
  rw [he, B.expand_value]
  apply Finset.sum_eq_zero
  intro ζ _
  by_contra hne
  obtain ⟨χ, hχ, _⟩ := B.supported hr h hu ξ ζ f hne
  exact hn ⟨χ, hχ⟩

theorem insert_units (hr : ram ⊆ V) (h : V ⊆ U) (hv : A.Large V)
    (f : A.Factors V) (χ : A.C V) :
    B.value (B.globalProject χ f) =
      B.value (B.globalProject χ (GlobalAction.enlarge B.unit U f)) := by
  let _ : ∀ u : U, Fintype (Extension (D.localTwist u) (Sharp.omega D u)) :=
    fun u => @Fintype.ofFinite _ ((A.action u).finite_extensions _)
  let ξ := A.locals V χ
  have he : B.value (B.globalProject χ f) =
      B.value (GlobalAction.enlarge B.unit U (B.project ξ f)) :=
    congrArg T.trace (B.refine_level hr h (B.project ξ f)).symm
  rw [he, B.expand_value, Finset.sum_eq_single (A.locals U χ)]
  · apply congrArg B.value
    change B.project _ _ = B.project (A.locals U χ) _
    funext u
    by_cases hm : u.val ∈ V
    · let v : V := ⟨u.val, hm⟩
      change (A.action u).project (B.reps u) (A.locals U χ u)
          (GlobalAction.enlarge B.unit U (B.project ξ f) u) =
        (A.action u).project (B.reps u) (A.locals U χ u) (GlobalAction.enlarge B.unit U f u)
      simp only [GlobalAction.enlarge, dite_eq_left hm]
      exact B.project_idem u (f v) (A.locals U χ u)
    · simp only [project, GlobalAction.enlarge, dite_eq_right hm]
  · intro ζ _ hζ
    by_contra hn
    obtain ⟨ψ, hψ, hζ'⟩ := B.supported hr h (A.large_mono h hv) ξ ζ f hn
    have hp : ψ = χ := A.unique_of_large Finset.Subset.rfl hv (funext fun u => hψ u)
    exact hζ (hζ'.symm.trans (congrArg (A.locals U) hp))
  · simp

end TensorSystem
end Sharp

theorem sharpLevels : SharpLevelsStatement.{w,z} := by
  intro F _ _ G _ _ D A M _ _ T ram B V U hr h hu f
  exact ⟨A.finite_of_large h hu, B.vanish hr h hu f, fun hv => B.decomposition hr hv f,
    fun hv => B.insert_units hr h hv f⟩

end Langlands.Stabilization.Spectral
