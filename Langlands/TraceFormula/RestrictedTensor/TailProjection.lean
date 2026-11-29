import Langlands.TraceFormula.RestrictedTensor.Tail
import Langlands.TraceFormula.RestrictedTensor.Projection
import Langlands.TraceFormula.RestrictedTensor.LocalOperator

/-!
# Projections onto the vectors fixed by the compact tails

Let `π` be an action of `G(𝔸_F)` on a complex Hilbert space `E` by isometries and fix open
subgroups `U v` of `G(F_v)` at the finite places.

* `tailProjection U π Σ` is the orthogonal projection onto the vectors fixed by
  `compactTail U Σ`; `placeProjection U π q` is the orthogonal projection onto the vectors fixed
  by `U q`, embedded at the place `q`.
* `tailProjection U π Σ` commutes with `π a` for every adelic point `a` commuting with all
  points of `compactTail U Σ` (`tailProjection_commute`), in particular for the archimedean
  points (`tailProjection_ofInfinite`) and for the points at a place of `Σ`
  (`tailProjection_ofPlace`).
* `placeProjection U π q` commutes with `π a` for every adelic point `a` commuting with all
  points of `U q` embedded at `q` (`placeProjection_commute`). A point at the place `q` itself
  satisfies this only when it centralizes `U q`; no commutation of `placeProjection U π q` with
  the operators of the other points at `q` is asserted.
* For `q ∉ Σ`, `tailProjection U π Σ = placeProjection U π q ∘ tailProjection U π (insert q Σ)`
  (`tailProjection_eq_placeProjection_comp`).
* If `U q` is compact, `placeProjection U π q` is the Hecke operator of the normalized indicator
  of `U q` for a Haar measure on `G(F_q)`, the orbit maps of the action at `q` being continuous
  (`placeProjection_eq_heckeOperator`).
* A twisting isometry carrying `compactTail U Σ` onto itself commutes with
  `tailProjection U π Σ` (`tailProjection_twist`).
-/

noncomputable section

universe u uE

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.RestrictedTensor

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Orthogonal projections onto two subspaces that commute compose to the orthogonal projection
onto the intersection. -/
theorem starProjection_inf_eq_comp (M₁ M₂ M : Submodule ℂ E) [M₁.HasOrthogonalProjection]
    [M₂.HasOrthogonalProjection] [M.HasOrthogonalProjection] (hM : M = M₁ ⊓ M₂)
    (hc : M₁.starProjection ∘L M₂.starProjection = M₂.starProjection ∘L M₁.starProjection) :
    M.starProjection = M₁.starProjection ∘L M₂.starProjection := by
  subst hM
  ext x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · refine Submodule.mem_inf.mpr ⟨M₁.starProjection_apply_mem _, ?_⟩
    rw [hc]
    exact M₂.starProjection_apply_mem _
  · have h1 := Submodule.starProjection_inner_eq_zero x w (Submodule.mem_inf.mp hw).2
    have h2 := Submodule.starProjection_inner_eq_zero (M₂.starProjection x) w
      (Submodule.mem_inf.mp hw).1
    have : x - (M₁.starProjection ∘L M₂.starProjection) x =
        (x - M₂.starProjection x) + (M₂.starProjection x - M₁.starProjection
          (M₂.starProjection x)) := by
      simp only [ContinuousLinearMap.comp_apply]
      abel
    rw [this, inner_add_left, h1, h2, add_zero]

variable {K₁ K₂ : Type*} [Group K₁] [Group K₂] {τ₁ : K₁ →* (E →L[ℂ] E)}
  {τ₂ : K₂ →* (E →L[ℂ] E)}

/-- Projections onto the fixed vectors of two commuting actions by bounded operators commute
if the first action is by isometries. -/
theorem fixedProjection_comm (hτ₁ : ∀ k x, ‖τ₁ k x‖ = ‖x‖)
    (hc : ∀ k₁ k₂, τ₁ k₁ ∘L τ₂ k₂ = τ₂ k₂ ∘L τ₁ k₁) :
    fixedProjection τ₁ ∘L fixedProjection τ₂ = fixedProjection τ₂ ∘L fixedProjection τ₁ := by
  have h1 : ∀ k, τ₁ k ∘L fixedProjection τ₂ = fixedProjection τ₂ ∘L τ₁ k := fun k =>
    comp_fixedProjection_of_commute (τ₁ k) (τ₁ k⁻¹) (inner_act_left hτ₁ k)
      (fun k₂ => hc k k₂) (fun k₂ => hc k⁻¹ k₂)
  have h2 := comp_fixedProjection_of_commute (τ := τ₁) (fixedProjection τ₂) (fixedProjection τ₂)
    (fun x y => Submodule.inner_starProjection_left_eq_right _ x y) (fun k => (h1 k).symm)
    (fun k => (h1 k).symm)
  exact h2.symm

end Generic

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))

local notation "Adeles" => AdelicGroupPoints F G

open scoped Classical

/-- The orthogonal projection onto the vectors fixed by `compactTail U places`. -/
def tailProjection (places : Finset (Langlands.Global.FinitePlace F)) : E →L[ℂ] E :=
  fixedProjection (π.comp (compactTail U places).subtype)

/-- The orthogonal projection onto the vectors fixed by `U q`, embedded at the place `q`. -/
def placeProjection (q : Langlands.Global.FinitePlace F) : E →L[ℂ] E :=
  fixedProjection ((π.comp (ofPlace F G (.inr q))).comp (U q).toSubgroup.subtype)

omit [IsAffine G.X.left] in
theorem tailProjection_apply_eq_self_iff {places : Finset (Langlands.Global.FinitePlace F)}
    {x : E} : tailProjection U π places x = x ↔ ∀ k ∈ compactTail U places, π k x = x :=
  (fixedProjection_eq_self_iff _).trans ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

omit [IsAffine G.X.left] in
theorem act_tailProjection (places : Finset (Langlands.Global.FinitePlace F))
    {k : Adeles} (hk : k ∈ compactTail U places) :
    π k ∘L tailProjection U π places = tailProjection U π places :=
  act_fixedProjection (π.comp (compactTail U places).subtype) ⟨k, hk⟩

theorem placeProjection_apply_eq_self_iff {q : Langlands.Global.FinitePlace F} {x : E} :
    placeProjection U π q x = x ↔ ∀ k ∈ U q, π (ofPlace F G (.inr q) k) x = x :=
  (fixedProjection_eq_self_iff _).trans ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

variable {π} (hπn : ∀ a x, ‖π a x‖ = ‖x‖)
include hπn

omit [IsAffine G.X.left] [CompleteSpace E] hπn in
private theorem act_comm_of_commute {a b : Adeles} (h : Commute a b) :
    π a ∘L π b = π b ∘L π a := by
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul, h.eq]

omit [IsAffine G.X.left] in
/-- An adelic point commuting with the compact tail commutes with its projection. -/
theorem tailProjection_commute (places : Finset (Langlands.Global.FinitePlace F)) (a : Adeles)
    (ha : ∀ k ∈ compactTail U places, Commute a k) :
    π a ∘L tailProjection U π places = tailProjection U π places ∘L π a :=
  comp_fixedProjection_of_commute (π a) (π a⁻¹) (inner_act_left hπn a)
    (fun k => act_comm_of_commute (ha k k.2))
    (fun k => act_comm_of_commute (ha k k.2).inv_left)

/-- An adelic point commuting with `U q` at `q` commutes with the place projection. -/
theorem placeProjection_commute (q : Langlands.Global.FinitePlace F) (a : Adeles)
    (ha : ∀ k ∈ U q, Commute a (ofPlace F G (.inr q) k)) :
    π a ∘L placeProjection U π q = placeProjection U π q ∘L π a :=
  comp_fixedProjection_of_commute (π a) (π a⁻¹) (inner_act_left hπn a)
    (fun k => act_comm_of_commute (ha k k.2))
    (fun k => act_comm_of_commute (ha k k.2).inv_left)

omit hπn in
theorem commute_ofPlace_of_mem_compactTail {places : Finset (Langlands.Global.FinitePlace F)}
    {p : Langlands.Global.FinitePlace F} (hp : p ∈ places)
    (g : PlaceGroupPoints F G (.inr p)) {k : Adeles} (hk : k ∈ compactTail U places) :
    Commute (ofPlace F G (.inr p) g) k :=
  IsotypicTrace.ofPlace_mul_comm F G p g
    ((IsotypicTrace.mem_awaySubgroup F G p).mpr (((mem_compactTail U).mp hk).2.1 p hp))

omit hπn in
theorem commute_ofInfinite_of_mem_compactTail {places : Finset (Langlands.Global.FinitePlace F)}
    (g : InfiniteAdelicGroupPoints F G) {k : Adeles} (hk : k ∈ compactTail U places) :
    Commute (ofInfinite F G g) k :=
  commute_infinite_of_projection_one F G g k ((mem_compactTail U).mp hk).1

theorem tailProjection_ofPlace {places : Finset (Langlands.Global.FinitePlace F)}
    {p : Langlands.Global.FinitePlace F} (hp : p ∈ places) (g : PlaceGroupPoints F G (.inr p)) :
    π (ofPlace F G (.inr p) g) ∘L tailProjection U π places =
      tailProjection U π places ∘L π (ofPlace F G (.inr p) g) :=
  tailProjection_commute U hπn places _ fun _ hk => commute_ofPlace_of_mem_compactTail U hp g hk

theorem tailProjection_ofInfinite (places : Finset (Langlands.Global.FinitePlace F))
    (g : InfiniteAdelicGroupPoints F G) :
    π (ofInfinite F G g) ∘L tailProjection U π places =
      tailProjection U π places ∘L π (ofInfinite F G g) :=
  tailProjection_commute U hπn places _ fun _ hk => commute_ofInfinite_of_mem_compactTail U g hk

omit [CompleteSpace E] hπn in
theorem fixedSubspace_compactTail_le {places places' : Finset (Langlands.Global.FinitePlace F)}
    (h : places ⊆ places') :
    fixedSubspace (π.comp (compactTail U places).subtype) ≤
      fixedSubspace (π.comp (compactTail U places').subtype) :=
  fun _ hx k => hx ⟨k, compactTail_anti U h k.2⟩

omit hπn in
/-- Enlarging the set of places enlarges the range of the tail projection. -/
theorem tailProjection_comp_of_subset {places places' : Finset (Langlands.Global.FinitePlace F)}
    (h : places ⊆ places') :
    tailProjection U π places' ∘L tailProjection U π places = tailProjection U π places := by
  ext x
  exact (fixedProjection_eq_self_iff _).mpr
    (fixedSubspace_compactTail_le U h (fixedProjection_mem _ x))

omit hπn in
theorem tailProjection_comp_of_subset' {places places' : Finset (Langlands.Global.FinitePlace F)}
    (h : places ⊆ places') :
    tailProjection U π places ∘L tailProjection U π places' = tailProjection U π places :=
  Submodule.starProjection_comp_starProjection_of_le (fixedSubspace_compactTail_le U h)

omit [IsAffine G.X.left] hπn in
theorem tailProjection_idem (places : Finset (Langlands.Global.FinitePlace F)) :
    tailProjection U π places ∘L tailProjection U π places = tailProjection U π places :=
  fixedProjection_idem _

omit hπn in
/-- Splitting off the component at a place outside `places` from a point of the compact tail. -/
theorem inv_ofPlace_mul_mem_compactTail {places : Finset (Langlands.Global.FinitePlace F)}
    {q : Langlands.Global.FinitePlace F} {k : Adeles} (hk : k ∈ compactTail U places) :
    (ofPlace F G (.inr q) (atPlace F G (.inr q) k))⁻¹ * k ∈ compactTail U (insert q places) := by
  obtain ⟨hinf, hS, hU⟩ := (mem_compactTail U).mp hk
  refine (mem_compactTail U).mpr ⟨?_, fun p hp => ?_, fun v hv => ?_⟩
  · rw [map_mul, map_inv, infinite_of_finitePlace, hinf, inv_one, one_mul]
  · rw [map_mul, map_inv]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [atPlace_ofPlace_same, inv_mul_cancel]
    · by_cases hpq : p = q
      · subst hpq
        rw [atPlace_ofPlace_same, inv_mul_cancel]
      · rw [atPlace_ofPlace_of_ne F G _ _ (fun h => hpq (Sum.inr_injective h)), inv_one, one_mul]
        exact hS p hp
  · have hvq : v ≠ q := fun h => hv (h ▸ Finset.mem_insert_self q places)
    rw [map_mul, map_inv, atPlace_ofPlace_of_ne F G _ _ (fun h => hvq (Sum.inr_injective h)),
      inv_one, one_mul]
    exact hU v fun h => hv (Finset.mem_insert_of_mem h)

omit hπn in
theorem ofPlace_mem_compactTail {places : Finset (Langlands.Global.FinitePlace F)}
    {q : Langlands.Global.FinitePlace F} (hq : q ∉ places) {k : PlaceGroupPoints F G (.inr q)}
    (hk : k ∈ U q) : ofPlace F G (.inr q) k ∈ compactTail U places := by
  refine (mem_compactTail U).mpr ⟨infinite_of_finitePlace F G q k, fun p hp => ?_, fun v hv => ?_⟩
  · have hpq : p ≠ q := fun h => hq (h ▸ hp)
    exact atPlace_ofPlace_of_ne F G _ _ (fun h => hpq (Sum.inr_injective h)) k
  · by_cases hvq : v = q
    · subst hvq
      rw [atPlace_ofPlace_same]
      exact hk
    · rw [atPlace_ofPlace_of_ne F G _ _ (fun h => hvq (Sum.inr_injective h))]
      exact (U v).one_mem

omit [CompleteSpace E] hπn in
theorem fixedSubspace_compactTail_eq_inf {places : Finset (Langlands.Global.FinitePlace F)}
    {q : Langlands.Global.FinitePlace F} (hq : q ∉ places) :
    fixedSubspace (π.comp (compactTail U places).subtype) =
      fixedSubspace ((π.comp (ofPlace F G (.inr q))).comp (U q).toSubgroup.subtype) ⊓
        fixedSubspace (π.comp (compactTail U (insert q places)).subtype) := by
  ext x
  simp only [Submodule.mem_inf, mem_fixedSubspace, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Subtype.forall]
  constructor
  · intro h
    exact ⟨fun k hk => h _ (ofPlace_mem_compactTail U hq hk),
      fun k hk => h k (compactTail_anti U (Finset.subset_insert q places) hk)⟩
  · rintro ⟨h1, h2⟩ k hk
    have hkq : atPlace F G (.inr q) k ∈ U q := ((mem_compactTail U).mp hk).2.2 q hq
    have hsplit : k = ofPlace F G (.inr q) (atPlace F G (.inr q) k) *
        ((ofPlace F G (.inr q) (atPlace F G (.inr q) k))⁻¹ * k) := (mul_inv_cancel_left _ k).symm
    rw [hsplit, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      h2 _ (inv_ofPlace_mul_mem_compactTail U hk), h1 _ hkq]

theorem placeProjection_comm_tailProjection {places : Finset (Langlands.Global.FinitePlace F)}
    {q : Langlands.Global.FinitePlace F} (hq : q ∈ places) :
    placeProjection U π q ∘L tailProjection U π places =
      tailProjection U π places ∘L placeProjection U π q := by
  refine fixedProjection_comm (fun k x => hπn _ x) fun k₁ k₂ => ?_
  exact act_comm_of_commute (commute_ofPlace_of_mem_compactTail U hq k₁ k₂.2)

/-- **Peeling off a place.** For `q ∉ places`, the tail projection of `places` is the place
projection at `q` composed with the tail projection of `insert q places`. -/
theorem tailProjection_eq_placeProjection_comp {places : Finset (Langlands.Global.FinitePlace F)}
    {q : Langlands.Global.FinitePlace F} (hq : q ∉ places) :
    tailProjection U π places = placeProjection U π q ∘L tailProjection U π (insert q places) :=
  starProjection_inf_eq_comp _ _ _ (fixedSubspace_compactTail_eq_inf U hq)
    (placeProjection_comm_tailProjection U hπn (Finset.mem_insert_self q places))

/-- For compact `U q`, a Haar measure on `G(F_q)` and continuous orbit maps at `q`, the place
projection is the Hecke operator of the normalized indicator of `U q`. -/
theorem placeProjection_eq_heckeOperator [∀ v : Langlands.Global.FinitePlace F,
      MeasurableSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F,
      SecondCountableTopology (PlaceGroupPoints F G (.inr v))]
    (q : Langlands.Global.FinitePlace F) (μq : Measure (PlaceGroupPoints F G (.inr q)))
    [μq.IsHaarMeasure] (hcont : ∀ x, Continuous fun y => π (ofPlace F G (.inr q) y) x)
    (hUc : IsCompact (U q : Set (PlaceGroupPoints F G (.inr q)))) :
    placeProjection U π q = heckeOperator μq π (ofPlace F G (.inr q)) hπn hcont
      (Hecke.HeckeAlgebra.toTestFunction μq (Hecke.HeckeAlgebra.normalizedIndicator μq (U q) hUc)) := by
  have hmeas : MeasurableSet ((U q).toSubgroup : Set (PlaceGroupPoints F G (.inr q))) :=
    (U q).isOpen.measurableSet
  have hint : Integrable (((U q).toSubgroup : Set (PlaceGroupPoints F G (.inr q))).indicator
      fun _ => (1 : ℂ)) μq :=
    (integrable_indicator_iff hmeas).mpr (integrableOn_const hUc.measure_lt_top.ne)
  have havg := integratedIsometricAction_indicator_subgroup μq (π.comp (ofPlace F G (.inr q)))
    (fun y x => hπn _ x) (fun x => (hcont x).aestronglyMeasurable) (U q).toSubgroup hmeas hint
  have hne := Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μq (U q) hUc
  ext x
  rw [heckeOperator_apply]
  have hpt : ∀ y, (Hecke.HeckeAlgebra.toTestFunction μq
      (Hecke.HeckeAlgebra.normalizedIndicator μq (U q) hUc)) y • π (ofPlace F G (.inr q) y) x =
      (μq.real (U q : Set (PlaceGroupPoints F G (.inr q))) : ℂ)⁻¹ •
        ((((U q).toSubgroup : Set (PlaceGroupPoints F G (.inr q))).indicator fun _ => (1 : ℂ)) y •
          (π.comp (ofPlace F G (.inr q))) y x) := by
    intro y
    change Hecke.HeckeAlgebra.normalizedIndicator μq (U q) hUc y • _ = _
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, mul_smul]
    rfl
  simp_rw [hpt]
  rw [integral_smul]
  have h2 := congrArg (fun T : E →L[ℂ] E => T x) havg
  simp only [Analysis.integratedIsometricAction_apply] at h2
  rw [h2, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  have hscalar : ∀ c : ℂ, c = 1 → placeProjection U π q x =
      c • fixedProjection ((π.comp (ofPlace F G (.inr q))).comp (U q).toSubgroup.subtype) x := by
    rintro c rfl
    rw [one_smul]
    rfl
  exact hscalar _ (inv_mul_cancel₀ hne)

omit [IsAffine G.X.left] hπn in
/-- **Twisting.** Let `Θ` be an automorphism with `Θ k ∈ compactTail U places` exactly when
`k ∈ compactTail U places`. A norm-preserving operator `I` with `I ∘ π a = π (Θ a) ∘ I` for all
`a` and with a bounded right inverse commutes with the tail projection. -/
theorem tailProjection_twist (places : Finset (Langlands.Global.FinitePlace F))
    (Θ : Adeles ≃* Adeles) (hΘ : ∀ k, Θ k ∈ compactTail U places ↔ k ∈ compactTail U places)
    (I Iinv : E →L[ℂ] E) (hIn : ∀ x, ‖I x‖ = ‖x‖) (hIinv : ∀ x, I (Iinv x) = x)
    (hI : ∀ a, I ∘L π a = π (Θ a) ∘L I) :
    I ∘L tailProjection U π places = tailProjection U π places ∘L I := by
  have hIinj : Function.Injective I := fun x y hxy => by
    have : ‖I (x - y)‖ = ‖x - y‖ := hIn _
    rw [map_sub, hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  have hIa (a : Adeles) (x : E) : I (π a x) = π (Θ a) (I x) := by
    rw [← ContinuousLinearMap.comp_apply, hI, ContinuousLinearMap.comp_apply]
  refine comp_fixedProjection_of_isometry I Iinv hIn hIinv (fun x hx k => ?_) (fun x hx k => ?_)
  · obtain ⟨k, hk⟩ := k
    change π k (I x) = I x
    have hk' : Θ.symm k ∈ compactTail U places := (hΘ _).mp (by simpa using hk)
    have := hIa (Θ.symm k) x
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this]
    exact congrArg I (hx ⟨_, hk'⟩)
  · obtain ⟨k, hk⟩ := k
    change π k (Iinv x) = Iinv x
    have hk' : Θ k ∈ compactTail U places := (hΘ k).mpr hk
    apply hIinj
    rw [hIa, hIinv]
    exact hx ⟨_, hk'⟩

omit hπn in
/-- Let the endomorphism `Θ` act on the component at each finite place `v` through an
automorphism `θ v` and on the archimedean component through an automorphism. If
`θ v x ∈ U v ↔ x ∈ U v` for `v ∉ places`, then `Θ k ∈ compactTail U places` exactly when
`k ∈ compactTail U places`. -/
theorem mem_compactTail_twist_iff (places : Finset (Langlands.Global.FinitePlace F))
    (Θ : Adeles →* Adeles)
    (θ : ∀ v : Langlands.Global.FinitePlace F,
      PlaceGroupPoints F G (.inr v) ≃* PlaceGroupPoints F G (.inr v))
    (θinf : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G)
    (hθ : ∀ v g, atPlace F G (.inr v) (Θ g) = θ v (atPlace F G (.inr v) g))
    (hθinf : ∀ g, infinite F G (Θ g) = θinf (infinite F G g))
    (hU : ∀ v ∉ places, ∀ x, θ v x ∈ U v ↔ x ∈ U v) (k : Adeles) :
    Θ k ∈ compactTail U places ↔ k ∈ compactTail U places := by
  simp only [mem_compactTail, hθ, hθinf, MulEquiv.map_eq_one_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun v hv => (hU v hv _).mp (h3 v hv)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun v hv => (hU v hv _).mpr (h3 v hv)⟩

end Langlands.TraceFormula.RestrictedTensor
