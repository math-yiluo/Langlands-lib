import Langlands.TraceFormula.RestrictedTensor.AlmostUnramified
import Langlands.TraceFormula.RestrictedTensor.UnitaryOccurrence
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-!
# The archimedean factor

Let `G` be an affine group scheme locally of finite type over a number field `F`, with compact
open subgroups `U p` and Haar measures on the groups `G(F_p)` at the finite places.
Let `π` be an isometric action of `G(𝔸_F)` with continuous orbit maps on a complex Hilbert space
`E`, and let `ρ p` be irreducible admissible representations of the `G(F_p)` whose occurrences
in `E` separate operators. Fix a finite set `Ebad` of finite places and rank-one endomorphisms
`e p = ψ p ⊗ w p`, smooth of finite rank (`IsSmoothFiniteRank`) with `ψ p (w p) = 1`, that are
the Hecke actions of the normalized indicators of `U p` for `p ∉ Ebad`. The operator
`Q = (∏_{p ∈ Ebad} Y_p (e p)) ∘ E_{Ebad}` (`unitProjection`) is an idempotent commuting with
the archimedean action. Its fixed space `M₀` (`unitSpace`) carries the restricted archimedean
action `σ` (`unitAction`), which is continuous. Assume moreover that the groups `G(F_p)` are
locally compact and totally disconnected, that `E` has no closed `π`-invariant subspaces other
than `0` and `E`, that every adelic point has its `v`-component in `U v` for all but finitely
many finite places `v`, and that the tail projection `E_{Ebad}` is nonzero. Then `σ` is
topologically irreducible (`unitAction_isTopologicallyIrreducible`), and every topologically
irreducible norm-preserving action of `G(F_∞)` on a Hilbert space with a nonzero bounded
intertwiner into `E` is isometrically equivalent to `σ` (`unitAction_isotypy`). If
`E_{Ebad} = 0` then `Q = 0` and `M₀ = 0`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.Archimedean

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe u uE uV uH

section Decomposition

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "Adeles" => AdelicGroupPoints F G

/-- **Splitting off finitely many places.** An adelic point `b` is the product of its components
at the places of a list `l` without repetitions, embedded at those places, and a point `k` that
is trivial at the places of `l` and agrees with `b` elsewhere. -/
theorem exists_list_split (l : List (Langlands.Global.FinitePlace F)) (hl : l.Nodup)
    (b : Adeles) :
    ∃ k : Adeles, b = (l.map fun p => ofPlace F G (.inr p) (atPlace F G (.inr p) b)).prod * k ∧
      infinite F G k = infinite F G b ∧ (∀ p ∈ l, atPlace F G (.inr p) k = 1) ∧
      ∀ v, v ∉ l → atPlace F G (.inr v) k = atPlace F G (.inr v) b := by
  induction l generalizing b with
  | nil => exact ⟨b, by simp, rfl, by simp, fun _ _ => rfl⟩
  | cons p l ih =>
    obtain ⟨hpl, hl⟩ := List.nodup_cons.mp hl
    set b' := (ofPlace F G (.inr p) (atPlace F G (.inr p) b))⁻¹ * b with hb'
    have hb'q : ∀ q, q ≠ p → atPlace F G (.inr q) b' = atPlace F G (.inr q) b := by
      intro q hq
      rw [hb', map_mul, map_inv,
        atPlace_ofPlace_of_ne F G _ _ (fun h => hq (Sum.inr_injective h)), inv_one, one_mul]
    have hb'p : atPlace F G (.inr p) b' = 1 := by
      rw [hb', map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]
    obtain ⟨k, hk, hkinf, hkl, hkoff⟩ := ih hl b'
    refine ⟨k, ?_, ?_, ?_, ?_⟩
    · have hmap : (l.map fun q => ofPlace F G (.inr q) (atPlace F G (.inr q) b')) =
          l.map fun q => ofPlace F G (.inr q) (atPlace F G (.inr q) b) :=
        List.map_congr_left fun q hq => by
          rw [hb'q q (fun h => hpl (h ▸ hq))]
      rw [List.map_cons, List.prod_cons, mul_assoc, ← hmap, ← hk, hb', mul_inv_cancel_left]
    · rw [hkinf, hb', map_mul, map_inv, infinite_of_finitePlace, inv_one, one_mul]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hkoff q hpl, hb'p]
      · exact hkl q hq
    · intro v hv
      rw [hkoff v (fun h => hv (List.mem_cons_of_mem _ h)),
        hb'q v (fun h => hv (h ▸ List.mem_cons_self))]

variable (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

open scoped Classical in
/-- **Decomposition along a compact tail.** Assume every adelic point has its `v`-component in
`U v` for all but finitely many finite places `v`. Then every adelic point `a` is
`ofInfinite (a_∞) · ∏_{p ∈ S} ofPlace (a_p) · k` with `k ∈ compactTail U S`, for some finite set
`S` of finite places containing a prescribed `S0`. -/
theorem exists_tail_decomposition
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (S0 : Finset (Langlands.Global.FinitePlace F)) (a : Adeles) :
    ∃ S : Finset (Langlands.Global.FinitePlace F), S0 ⊆ S ∧ ∃ k ∈ compactTail U S,
      a = ofInfinite F G (infinite F G a) *
        ((S.toList.map fun p => ofPlace F G (.inr p) (atPlace F G (.inr p) a)).prod * k) := by
  have hfin : {v | ¬ atPlace F G (.inr v) a ∈ U v}.Finite := Filter.eventually_cofinite.mp (hev a)
  refine ⟨S0 ∪ hfin.toFinset, Finset.subset_union_left, ?_⟩
  set S := S0 ∪ hfin.toFinset with hS
  set b := (ofInfinite F G (infinite F G a))⁻¹ * a with hb
  have hbp : ∀ v, atPlace F G (.inr v) b = atPlace F G (.inr v) a := fun v => by
    rw [hb, map_mul, map_inv, finitePlace_of_infinite, inv_one, one_mul]
  have hbinf : infinite F G b = 1 := by
    rw [hb, map_mul, map_inv, infinite_ofInfinite, inv_mul_cancel]
  obtain ⟨k, hk, hkinf, hkS, hkoff⟩ := exists_list_split S.toList (Finset.nodup_toList S) b
  refine ⟨k, (mem_compactTail U).mpr ⟨hkinf.trans hbinf,
    fun p hp => hkS p (Finset.mem_toList.mpr hp), fun v hv => ?_⟩, ?_⟩
  · rw [hkoff v (fun h => hv (Finset.mem_toList.mp h)), hbp]
    by_contra h
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.mpr h))
  · have hmap : (S.toList.map fun p => ofPlace F G (.inr p) (atPlace F G (.inr p) b)) =
        S.toList.map fun p => ofPlace F G (.inr p) (atPlace F G (.inr p) a) :=
      List.map_congr_left fun p _ => by rw [hbp]
    rw [← hmap, ← hk, hb, mul_inv_cancel_left]

end Decomposition

section UnitProjection

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
  (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
variable {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsAdmissible (ρ p))
variable (Ebad : Finset (Langlands.Global.FinitePlace F)) (ψ : ∀ p, Module.Dual ℂ (V p))
  (w : ∀ p, V p)

local notation "Adeles" => AdelicGroupPoints F G
local notation "ιp" => fun p : Langlands.Global.FinitePlace F => ofPlace F G (Sum.inr p)

open scoped Classical in
/-- The operator `Q = (∏_{p ∈ Ebad} Y_p (ψ p ⊗ w p)) ∘ E_{Ebad}`. -/
def unitProjection : E →L[ℂ] E :=
  localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) Ebad.toList
      (fun p => (ψ p).smulRight (w p)) ∘L tailProjection U π Ebad

/-- The fixed space `M₀ = {x | Q x = x}` of `unitProjection`. -/
abbrev unitSpace : Submodule ℂ E :=
  (ContinuousLinearMap.id ℂ E - unitProjection U μp π hπn hπc hρ Ebad ψ w).ker

theorem mem_unitSpace {x : E} :
    x ∈ unitSpace U μp π hπn hπc hρ Ebad ψ w ↔ unitProjection U μp π hπn hπc hρ Ebad ψ w x = x := by
  rw [LinearMap.mem_ker]
  change x - unitProjection U μp π hπn hπc hρ Ebad ψ w x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

variable (hirr : ∀ p, (ρ p).IsIrreducible)
  (hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p))
  (hψw : ∀ p, ψ p (w p) = 1)
  (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p)))
  (hunit : ∀ p, p ∉ Ebad → (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
    (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)))

include hirr he in
omit [∀ v, (μp v).IsHaarMeasure] [LocallyOfFiniteType G.X.hom] in
theorem isHecke_rankOne (p : Langlands.Global.FinitePlace F) [(μp p).IsHaarMeasure] :
    IsHeckeOperator (μp p) (ρ p) (hρ p).1 ((ψ p).smulRight (w p)) :=
  isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) (he p)

open scoped Classical in
include hsep hirr he hunit in
/-- `Q` does not depend on the finite set `S ⊇ Ebad` used to define it. -/
theorem unitProjection_eq_of_subset {S : Finset (Langlands.Global.FinitePlace F)}
    (hS : Ebad ⊆ S) :
    localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
        (fun p => (ψ p).smulRight (w p)) ∘L tailProjection U π S =
      unitProjection U μp π hπn hπc hρ Ebad ψ w :=
  localProd_comp_tailProjection_of_subset U hUc μp hπn hπc (fun p => (hρ p).1) hsep hS
    (fun p _ => isHecke_rankOne μp hρ ψ w hirr he p) (fun p _ hp => hunit p hp)

open scoped Classical in
include hsep hirr he in
/-- The product of local operators over a finite set commutes with its tail projection. -/
theorem localProd_comm_tailProjection (S : Finset (Langlands.Global.FinitePlace F)) :
    tailProjection U π S ∘L localProd μp π ιp hπn (continuous_ofPlace_orbit hπc)
        (fun p => (hρ p).1) S.toList (fun p => (ψ p).smulRight (w p)) =
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
        (fun p => (ψ p).smulRight (w p)) ∘L tailProjection U π S :=
  localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
    hsep (fun p _ => isHecke_rankOne μp hρ ψ w hirr he p) _
    fun _ hp g => (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm

open scoped Classical in
include hsep hirr he hψw in
/-- `Q` is idempotent. -/
theorem unitProjection_idem :
    unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L unitProjection U μp π hπn hπc hρ Ebad ψ w =
      unitProjection U μp π hπn hπc hρ Ebad ψ w := by
  have hH := isHecke_rankOne μp hρ ψ w hirr he
  unfold unitProjection
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (tailProjection U π Ebad),
    localProd_comm_tailProjection U μp π hπn hπc hρ ψ w hirr hsep he,
    ContinuousLinearMap.comp_assoc, tailProjection_idem, ← ContinuousLinearMap.comp_assoc,
    localProd_comp_localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) hsep
      ofPlace_act_comm (Finset.nodup_toList Ebad) (fun p _ => hH p) (fun p _ => hH p)]
  congr 2
  funext p
  rw [smulRight_mul_smulRight, hψw, one_smul]

omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] [CompleteSpace E] in
/-- Archimedean points commute with points at a finite place. -/
theorem act_ofInfinite_comm (p : Langlands.Global.FinitePlace F)
    (h : PlaceGroupPoints F G (.inr p)) (g : InfiniteAdelicGroupPoints F G) :
    π (ofInfinite F G g) ∘L π (ofPlace F G (.inr p) h) =
      π (ofPlace F G (.inr p) h) ∘L π (ofInfinite F G g) := by
  have hc : Commute (ofPlace F G (.inr p) h) (ofInfinite F G g) :=
    IsotypicTrace.ofPlace_mul_comm F G p h
      ((IsotypicTrace.mem_awaySubgroup F G p).mpr (finitePlace_of_infinite F G p g))
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
    hc.eq]

open scoped Classical in
include hsep hirr he in
/-- `Q` commutes with the archimedean action. -/
theorem unitProjection_ofInfinite (g : InfiniteAdelicGroupPoints F G) :
    π (ofInfinite F G g) ∘L unitProjection U μp π hπn hπc hρ Ebad ψ w =
      unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L π (ofInfinite F G g) := by
  unfold unitProjection
  rw [← ContinuousLinearMap.comp_assoc,
    localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
      hsep (fun p _ => isHecke_rankOne μp hρ ψ w hirr he p) _
      fun p _ h => act_ofInfinite_comm π p h g,
    ContinuousLinearMap.comp_assoc, tailProjection_ofInfinite U hπn Ebad g,
    ContinuousLinearMap.comp_assoc]

open scoped Classical in
include hsep hirr hψw he in
/-- For locally compact, totally disconnected local groups: `Q ≠ 0` as soon as the tail
projection of `Ebad` is nonzero. -/
theorem unitProjection_ne_zero
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (h0 : tailProjection U π Ebad ≠ 0) :
    unitProjection U μp π hπn hπc hρ Ebad ψ w ≠ 0 :=
  localProd_comp_ne_zero μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ hirr hsep ofPlace_act_comm
    (Finset.nodup_toList Ebad) hψw he (tailProjection U π Ebad)
    (fun _ hp g => (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm) h0

open scoped Classical in
include hsep hirr he hunit in
/-- **Compression by `Q`.** Assume every adelic point has its `v`-component in `U v` for all
but finitely many finite places `v` (`hev`). Then for every adelic point `a` there is a scalar
`c` with `Q ∘ π(a) ∘ Q = c · π(a_∞) ∘ Q`. -/
theorem unitProjection_sandwich
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (a : Adeles) : ∃ c : ℂ,
      unitProjection U μp π hπn hπc hρ Ebad ψ w ∘L π a ∘L
          unitProjection U μp π hπn hπc hρ Ebad ψ w =
        c • (π (ofInfinite F G (infinite F G a)) ∘L unitProjection U μp π hπn hπc hρ Ebad ψ w) := by
  have hH := isHecke_rankOne μp hρ ψ w hirr he
  obtain ⟨S, hS, k, hk, ha⟩ := exists_tail_decomposition U hev Ebad a
  rw [← unitProjection_eq_of_subset U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hS]
  set L := localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
    (fun p => (ψ p).smulRight (w p)) with hL
  set P := tailProjection U π S with hP
  set g := π (ofInfinite F G (infinite F G a)) with hg
  set Pr := (S.toList.map fun p => π (ofPlace F G (.inr p) (atPlace F G (.inr p) a))).prod
    with hPr
  have hπa : π a = g * (Pr * π k) := by
    conv_lhs => rw [ha]
    rw [map_mul, map_mul, map_list_prod, List.map_map]
    rfl
  have hkL : Commute (π k) L :=
    localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
      hsep (fun p _ => hH p) (π k) fun p hp h => by
        have hc := commute_ofPlace_of_mem_compactTail U (Finset.mem_toList.mp hp) h hk
        rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
          hc.eq]
  have hkP : π k * P = P := act_tailProjection U π S hk
  have hgL : Commute g L :=
    localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
      hsep (fun p _ => hH p) g fun p _ h => act_ofInfinite_comm π p h _
  have hgP : Commute g P := tailProjection_ofInfinite U hπn S _
  have hPrP : Commute Pr P := by
    refine Commute.list_prod_left _ _ fun X hX => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
    exact tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) _
  have hLP : Commute P L := localProd_comm_tailProjection U μp π hπn hπc hρ ψ w hirr hsep he S
  have hPP : P * P = P := tailProjection_idem U S
  have hsand := localProd_sandwich μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
    hsep ofPlace_act_comm (Finset.nodup_toList S) (fun p _ => hH p)
    (fun p => atPlace F G (.inr p) a)
  refine ⟨(S.toList.map fun p => ψ p (ρ p (atPlace F G (.inr p) a) (w p))).prod, ?_⟩
  change L * P * (π a * (L * P)) = _ • (g * (L * P))
  rw [hπa]
  calc L * P * (g * (Pr * π k) * (L * P))
      = L * (P * (g * (Pr * (π k * (L * P))))) := by simp only [mul_assoc]
    _ = L * (P * (g * (Pr * (L * P)))) := by
        rw [← mul_assoc (π k), hkL.eq, mul_assoc, hkP]
    _ = L * (g * (Pr * (P * (L * P)))) := by
        rw [hgP.symm.left_comm, hPrP.symm.left_comm]
    _ = L * (g * (Pr * (L * P))) := by
        rw [← mul_assoc P L, hLP.eq, mul_assoc, hPP]
    _ = g * ((L * (Pr * L)) * P) := by
        rw [hgL.symm.left_comm]
        simp only [mul_assoc]
    _ = _ := by
        rw [hsand, smul_mul_assoc, mul_smul_comm]

theorem unitProjection_apply_of_mem {x : E} (hx : x ∈ unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    unitProjection U μp π hπn hπc hρ Ebad ψ w x = x :=
  (mem_unitSpace U μp π hπn hπc hρ Ebad ψ w).mp hx

open scoped Classical in
include hsep hirr hψw he in
theorem unitProjection_mem (x : E) :
    unitProjection U μp π hπn hπc hρ Ebad ψ w x ∈ unitSpace U μp π hπn hπc hρ Ebad ψ w := by
  rw [mem_unitSpace]
  exact congrArg (fun T : E →L[ℂ] E => T x) (unitProjection_idem U μp π hπn hπc hρ Ebad ψ w hirr
    hsep hψw he)

open scoped Classical in
include hsep hirr he in
/-- `M₀` is invariant under the archimedean action. -/
theorem unitSpace_invariant (g : InfiniteAdelicGroupPoints F G) :
    ∀ x ∈ unitSpace U μp π hπn hπc hρ Ebad ψ w,
      (π.comp (ofInfinite F G).toMonoidHom) g x ∈ unitSpace U μp π hπn hπc hρ Ebad ψ w := by
  intro x hx
  rw [mem_unitSpace] at hx ⊢
  change unitProjection U μp π hπn hπc hρ Ebad ψ w (π (ofInfinite F G g) x) = π (ofInfinite F G g) x
  rw [← ContinuousLinearMap.comp_apply, ← unitProjection_ofInfinite U μp π hπn hπc hρ Ebad ψ w
    hirr hsep he g, ContinuousLinearMap.comp_apply, hx]

/-- The archimedean action on `M₀`. -/
def unitAction :
    InfiniteAdelicGroupPoints F G →* (unitSpace U μp π hπn hπc hρ Ebad ψ w →L[ℂ]
      unitSpace U μp π hπn hπc hρ Ebad ψ w) :=
  IsotypicTrace.restrictAction (π.comp (ofInfinite F G).toMonoidHom)
    (unitSpace U μp π hπn hπc hρ Ebad ψ w)
    (unitSpace_invariant U μp π hπn hπc hρ Ebad ψ w hirr hsep he)

theorem unitAction_apply (g : InfiniteAdelicGroupPoints F G)
    (x : unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    (unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he g x : E) = π (ofInfinite F G g) x := rfl

theorem unitAction_norm (g : InfiniteAdelicGroupPoints F G)
    (x : unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    ‖unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he g x‖ = ‖x‖ :=
  hπn _ (x : E)

theorem unitAction_continuous (x : unitSpace U μp π hπn hπc hρ Ebad ψ w) :
    Continuous fun g => unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he g x :=
  ((hπc x).comp (ofInfinite F G).continuous).subtype_mk _

/-- The archimedean action on `M₀` is a continuous representation. -/
theorem unitAction_isContinuousRepresentation :
    IsContinuousRepresentation (unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he) :=
  continuous_unitaryAction _ (unitAction_norm U μp π hπn hπc hρ Ebad ψ w hirr hsep he)
    (unitAction_continuous U μp π hπn hπc hρ Ebad ψ w hirr hsep he)

open scoped Classical in
include hirr hsep he hunit in
/-- **Irreducibility of `M₀`.** Assume every adelic point has its `v`-component in `U v` for all
but finitely many finite places `v` (`hev`), and `E` has no closed invariant subspaces other than
`0` and `E`. Then the closed subspaces of `M₀` invariant under the archimedean action are `0` and
`M₀`. -/
theorem unitSpace_irreducible
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (hirrE : ∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ a, ∀ x ∈ N, π a x ∈ N) →
      N = ⊥ ∨ N = ⊤) :
    ∀ N : Submodule ℂ E, N ≤ unitSpace U μp π hπn hπc hρ Ebad ψ w → IsClosed (N : Set E) →
      (∀ g, ∀ x ∈ N, (π.comp (ofInfinite F G).toMonoidHom) g x ∈ N) →
      N = ⊥ ∨ N = unitSpace U μp π hπn hπc hρ Ebad ψ w := by
  intro N hNQ hNc hNinv
  set Q := unitProjection U μp π hπn hπc hρ Ebad ψ w with hQ
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  apply le_antisymm hNQ
  obtain ⟨n₀, hn₀, hn₀0⟩ := (Submodule.ne_bot_iff N).mp hN
  have hQn : ∀ n ∈ N, Q n = n := fun n hn =>
    unitProjection_apply_of_mem U μp π hπn hπc hρ Ebad ψ w (hNQ hn)
  let W0 := Submodule.span ℂ {x : E | ∃ a, ∃ n ∈ N, x = π a n}
  let W := W0.topologicalClosure
  have hWinv : ∀ a, ∀ x ∈ W, π a x ∈ W := by
    intro a
    change W ≤ W.comap (π a : E →ₗ[ℂ] E)
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨b, n, hn, rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a * b, n, hn, ?_⟩)
      change π a (π b n) = π (a * b) n
      rw [map_mul]
      rfl
    · exact W0.isClosed_topologicalClosure.preimage (π a).continuous
  have hWtop : W = ⊤ := by
    refine (hirrE W W0.isClosed_topologicalClosure hWinv).resolve_left fun h => hn₀0 ?_
    have hmem : n₀ ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨1, n₀, hn₀, by rw [map_one]; rfl⟩)
    rw [h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hWle : W ≤ N.comap (Q : E →ₗ[ℂ] E) := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, n, hn, rfl⟩
      obtain ⟨c, hc⟩ := unitProjection_sandwich U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit
        hev a
      change Q (π a n) ∈ N
      have h := congrArg (fun T : E →L[ℂ] E => T n) hc
      simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply] at h
      rw [← hQ, hQn n hn] at h
      rw [h]
      exact N.smul_mem c (hNinv _ n hn)
    · exact hNc.preimage Q.continuous
  intro m hm
  have hm' := hWle (hWtop ▸ Submodule.mem_top : m ∈ W)
  have hQm : Q m = m := unitProjection_apply_of_mem U μp π hπn hπc hρ Ebad ψ w hm
  change Q m ∈ N at hm'
  rwa [hQm] at hm'

omit [CompleteSpace E] in
/-- A norm-preserving operator preserves inner products. -/
theorem inner_map_map_of_norm (T : E →L[ℂ] E) (hT : ∀ x, ‖T x‖ = ‖x‖) (x y : E) :
    inner ℂ (T x) (T y) = inner ℂ x y :=
  (⟨T.toLinearMap, hT⟩ : E →ₗᵢ[ℂ] E).inner_map_map x y

open scoped Classical in
include hirr hsep hψw he in
/-- For locally compact, totally disconnected local groups: `M₀` is nonzero as soon as the tail
projection of `Ebad` is nonzero. -/
theorem unitSpace_nontrivial
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (h0 : tailProjection U π Ebad ≠ 0) :
    Nontrivial (unitSpace U μp π hπn hπc hρ Ebad ψ w) := by
  obtain ⟨x, hx⟩ : ∃ x, unitProjection U μp π hπn hπc hρ Ebad ψ w x ≠ 0 := by
    by_contra! h
    exact unitProjection_ne_zero U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he h0
      (ContinuousLinearMap.ext h)
  exact ⟨⟨⟨_, unitProjection_mem U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he x⟩, 0,
    fun h => hx (congrArg Subtype.val h)⟩⟩

open scoped Classical in
include hirr hsep hψw he hunit in
/-- **The archimedean factor is topologically irreducible.** Assume every adelic point has its
`v`-component in `U v` for all but finitely many finite places `v` (`hev`), `E` has no closed
invariant subspaces other than `0` and `E`, and the tail projection `E_{Ebad}` is nonzero. Then
the archimedean action on `M₀` is topologically irreducible. -/
theorem unitAction_isTopologicallyIrreducible
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (hirrE : ∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ a, ∀ x ∈ N, π a x ∈ N) →
      N = ⊥ ∨ N = ⊤)
    (h0 : tailProjection U π Ebad ≠ 0) :
    IsTopologicallyIrreducible (unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he) :=
  ⟨unitSpace_nontrivial U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he h0,
    IsotypicTrace.restrictAction_irreducible _ _ _
      (unitSpace_irreducible U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hev hirrE)⟩

omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] in
/-- Every adelic point is an archimedean point times a point commuting with all archimedean
points. -/
theorem exists_ofInfinite_split (a : Adeles) :
    ∃ (y : InfiniteAdelicGroupPoints F G) (c : Adeles), a = (ofInfinite F G).toMonoidHom y * c ∧
      ∀ y', (ofInfinite F G).toMonoidHom y' * c = c * (ofInfinite F G).toMonoidHom y' := by
  refine ⟨infinite F G a, (ofInfinite F G (infinite F G a))⁻¹ * a, ?_, fun y' => ?_⟩
  · change a = ofInfinite F G (infinite F G a) * ((ofInfinite F G (infinite F G a))⁻¹ * a)
    rw [mul_inv_cancel_left]
  · have h1 : infinite F G ((ofInfinite F G (infinite F G a))⁻¹ * a) = 1 := by
      rw [map_mul, map_inv, infinite_ofInfinite, inv_mul_cancel]
    exact (commute_infinite_of_projection_one F G y' _ h1).eq

open scoped Classical in
include hirr hsep hψw he hunit in
/-- **Isotypy at the archimedean place.** Under the hypotheses of
`unitAction_isTopologicallyIrreducible` (`hev`, irreducibility of `E`, `E_{Ebad} ≠ 0`), every
topologically irreducible norm-preserving representation of `G(F_∞)` with a nonzero bounded
intertwiner into `E` is unitarily equivalent to the archimedean factor on `M₀`. -/
theorem unitAction_isotypy
    [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (hirrE : ∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ a, ∀ x ∈ N, π a x ∈ N) →
      N = ⊥ ∨ N = ⊤)
    (h0 : tailProjection U π Ebad ≠ 0)
    {K : Type uH} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (τ : InfiniteAdelicGroupPoints F G →* (K →L[ℂ] K)) (hτn : ∀ g x, ‖τ g x‖ = ‖x‖)
    (hτirr : IsTopologicallyIrreducible τ) (j : K →L[ℂ] E) (hj : j ≠ 0)
    (hjint : ∀ g x, j (τ g x) = π (ofInfinite F G g) (j x)) :
    ∃ U' : K ≃ₗᵢ[ℂ] unitSpace U μp π hπn hπc hρ Ebad ψ w,
      ∀ g x, U' (τ g x) = unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he g (U' x) := by
  have hnt := unitSpace_nontrivial U μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he h0
  let σ := unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he
  let M0 := unitSpace U μp π hπn hπc hρ Ebad ψ w
  let J : boundedIntertwiners σ (π.comp (ofInfinite F G).toMonoidHom) :=
    ⟨M0.subtypeL, fun g x => rfl⟩
  have hJ : J.val ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M0)
    intro h
    apply hx
    exact Subtype.ext (congrArg (fun T : M0 →L[ℂ] E => T x) h)
  have hspan := span_boundedIntertwiners_eq_top π (ofInfinite F G).toMonoidHom σ
    exists_ofInfinite_split hirrE J hJ
  exact unitary_isotypy (π.comp (ofInfinite F G).toMonoidHom) σ τ
    (fun g => inner_map_map_of_norm _ (hπn _))
    (fun g => inner_map_map_of_norm (E := M0) _ (unitAction_norm U μp π hπn hπc hρ Ebad ψ w hirr
      hsep he g))
    (fun g => inner_map_map_of_norm (E := K) _ (hτn g))
    (unitAction_isTopologicallyIrreducible U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit
      hev hirrE h0) hτirr hspan ⟨j, hjint⟩ hj

end UnitProjection

section RankOneData

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsAdmissible (ρ p))

/-- **Rank-one data.** Let the `ρ p` be irreducible and admissible and the `U p` compact. If the
`U p`-fixed vectors of `ρ p` form a line for `p ∉ Ebad`, there are
smooth finite-rank rank-one endomorphisms `ψ p ⊗ w p` with `ψ p (w p) = 1` at all finite places that are
the normalized indicators of `U p` for `p ∉ Ebad`. -/
theorem exists_rankOneData (hirr : ∀ p, (ρ p).IsIrreducible)
    (Ebad : Finset (Langlands.Global.FinitePlace F))
    (hdim : ∀ p ∉ Ebad, Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1) :
    ∃ (ψ : ∀ p, Module.Dual ℂ (V p)) (w : ∀ p, V p), (∀ p, ψ p (w p) = 1) ∧
      (∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p))) ∧
      ∀ p, p ∉ Ebad → (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
        (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)) := by
  have h : ∀ p, ∃ (ψ : Module.Dual ℂ (V p)) (w : V p), ψ w = 1 ∧
      IsSmoothFiniteRank (ρ p) (ψ.smulRight w) ∧
      (p ∉ Ebad → ψ.smulRight w = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
        (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p))) := by
    intro p
    by_cases hp : p ∈ Ebad
    · obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (hirr p)
      obtain ⟨K, hK, ψ, u, hr, h1⟩ := exists_rankOne_of_ne_zero (hρ p).1 hv
      exact ⟨ψ, u, h1, hr.isSmoothFiniteRank hK, fun h => absurd hp h⟩
    · have : Nontrivial (fixedVectors (ρ p) (U p).toSubgroup) :=
        Module.nontrivial_of_finrank_eq_succ (hdim p hp)
      obtain ⟨u, hu0⟩ := exists_ne (0 : fixedVectors (ρ p) (U p).toSubgroup)
      obtain ⟨ψ, hr, h1⟩ := exists_isRankOneAt (hρ p).1 (U p) (hUc p) u.2
        (fun h => hu0 (Subtype.ext h))
      exact ⟨ψ, u, h1, hr.isSmoothFiniteRank (hUc p), fun _ =>
        smulRight_eq_heckeAction_of_finrank_eq_one (μp p) (hρ p).1 (U p) (hUc p) (hdim p hp) hr h1⟩
  choose ψ w h1 h2 h3 using h
  exact ⟨ψ, w, h1, h2, h3⟩

end RankOneData

end Langlands.TraceFormula.RestrictedTensor
