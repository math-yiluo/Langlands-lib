import Langlands.TraceFormula.RestrictedTensor.Unramified
import Langlands.TraceFormula.RestrictedTensor.Split
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Representation.Unitary.RightHaarHermitianApproximationProof
import Langlands.Analysis.Local.HaarInversionDensityProof
import Langlands.Analysis.Local.ModularCharacterContinuity

/-!
# Almost all local factors have a fixed line

Let `G` be an affine group scheme locally of finite type over a number field `F` whose groups
`G(F_v)` at the finite places are locally compact and totally disconnected.
Let `π` be an action of `G(𝔸_F)` by isometries on a nonzero complex Hilbert space `E`, with
continuous orbit maps, whose integrated operators of compactly supported continuous functions
(for the Haar measure `Measure.haar`) are compact. Let `ρ p` be irreducible admissible
representations of the `G(F_p)` whose
occurrences in `E` separate operators. Let `U p` be a uniformly integral family of compact open
subgroups such that every adelic point has its `v`-component in `U v` for all but finitely many
finite places `v`. Then the `U p`-fixed vectors of `ρ p` form a line for all but finitely many
`p` (`finite_finrank_fixedVectors_ne_one`).

Auxiliary statements: compactness of boxes (`isCompact_box`), nonvanishing of some tail
projection (`exists_tailProjection_ne_zero`), and symmetry of a composition of commuting
symmetric operators (`isSymmetric_comp_of_commute`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.Analysis

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe u uE uV

section Symmetric

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The composition of two commuting symmetric operators is symmetric. -/
theorem isSymmetric_comp_of_commute {A B : E →L[ℂ] E} (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hB : (B : E →ₗ[ℂ] E).IsSymmetric) (hAB : A ∘L B = B ∘L A) :
    ((A ∘L B : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := fun x y => by
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.coe_coe A, hA, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.coe_coe B, hB, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply B A, ← hAB, ContinuousLinearMap.comp_apply]

end Symmetric

section Box

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

local notation "Adeles" => AdelicGroupPoints F G

open scoped Classical in
/-- **Compact boxes.** For a compact set `C` of `G(F_∞)`, compact sets `K p` of `G(F_p)` at the
places of a finite set `places`, and a uniformly integral family `U` of compact open subgroups,
the adelic points with `g_∞ ∈ C`, `g_p ∈ K p` for `p ∈ places` and `g_v ∈ U v` for the other
finite places form a compact set. -/
theorem isCompact_box (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (places : Finset (Langlands.Global.FinitePlace F))
    {C : Set (InfiniteAdelicGroupPoints F G)} (hC : IsCompact C)
    {K : ∀ p : Langlands.Global.FinitePlace F, Set (PlaceGroupPoints F G (.inr p))}
    (hK : ∀ p ∈ places, IsCompact (K p)) :
    IsCompact {g : Adeles | infinite F G g ∈ C ∧
      (∀ p ∈ places, atPlace F G (.inr p) g ∈ K p) ∧
      ∀ v, v ∉ places → atPlace F G (.inr v) g ∈ U v} := by
  let proj : ∀ o : Option places, Adeles →ₜ* SelectedGroup (G := G) o := selectedProjection
  let inc : ∀ o : Option places, SelectedGroup (G := G) o →ₜ* Adeles := selectedInsertion
  have hproj (o : Option places) (x : SelectedGroup (G := G) o) (o' : Option places) :
      proj o' (inc o x) = Pi.mulSingle (M := fun j => SelectedGroup (G := G) j) o x o' := by
    by_cases eq : o' = o
    · subst eq
      rw [Pi.mulSingle_eq_same]
      exact selectedProjection_insert _ _
    · rw [Pi.mulSingle_eq_of_ne eq]
      exact selectedProjection_insert_of_ne eq x
  have hpair : Pairwise fun o o' : Option places =>
      ∀ x y, Commute (inc o x) (inc o' y) := by
    intro o o' h x y
    apply selectedInsertion_commute_of_one
    change proj o (inc o' y) = 1
    rw [hproj, Pi.mulSingle_eq_of_ne h]
  let B : (o : Option places) → Set (SelectedGroup (G := G) o)
    | none => C
    | some p => K p.1
  have hB : ∀ o, IsCompact (B o) := by
    rintro (_ | p)
    · exact hC
    · exact hK p.1 p.2
  let M := (fun pr : (∀ o, SelectedGroup (G := G) o) × Adeles =>
      insertFactors inc hpair pr.1 * pr.2) ''
        ((Set.univ.pi B) ×ˢ (compactTail U places : Set Adeles))
  have hM : IsCompact M :=
    ((isCompact_univ_pi hB).prod (isCompact_compactTail U hUc hint places)).image
      (((insertFactors inc hpair).continuous.comp continuous_fst).mul continuous_snd)
  refine hM.of_isClosed_subset ?_ ?_
  · have h2 : IsClosed {g : Adeles | ∀ p ∈ places, atPlace F G (.inr p) g ∈ K p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun hp =>
        (hK p hp).isClosed.preimage (atPlace F G (.inr p)).continuous
    have h3 : IsClosed {g : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g ∈ U v} :=
      isClosed_tail U places
    simp only [Set.ofPred_and]
    exact (hC.isClosed.preimage (infinite F G).continuous).inter (h2.inter h3)
  · rintro g ⟨h1, h2, h3⟩
    let z := projectFactors proj g
    have hz (o : Option places) : proj o (insertFactors inc hpair z) = z o :=
      congrFun (project_insertFactors proj inc hpair hproj z) o
    have hins (v : Langlands.Global.FinitePlace F) (hv : v ∉ places) :
        atPlace F G (.inr v) (insertFactors inc hpair z) = 1 := by
      have h : (atPlace F G (.inr v)).toMonoidHom.comp (insertFactors inc hpair).toMonoidHom =
          1 := by
        apply MonoidHom.pi_ext
        intro o x
        change atPlace F G (.inr v) (insertFactors inc hpair (Pi.mulSingle o x)) = 1
        rw [insertFactors_single]
        exact atPlace_selectedInsertion hv o x
      exact DFunLike.congr_fun h z
    refine ⟨(z, (insertFactors inc hpair z)⁻¹ * g), ⟨fun o _ => ?_, ?_⟩,
      mul_inv_cancel_left _ _⟩
    · cases o with
      | none => exact h1
      | some p => exact h2 p.1 p.2
    · rw [SetLike.mem_coe, mem_compactTail]
      refine ⟨?_, fun p hp => ?_, fun v hv => ?_⟩
      · have h := hz none
        change infinite F G (insertFactors inc hpair z) = infinite F G g at h
        rw [map_mul, map_inv, h, inv_mul_cancel]
      · have h := hz (some ⟨p, hp⟩)
        change atPlace F G (.inr p) (insertFactors inc hpair z) = atPlace F G (.inr p) g at h
        rw [map_mul, map_inv, h, inv_mul_cancel]
      · rw [map_mul, map_inv, hins v hv, inv_one, one_mul]
        exact h3 v hv

end Box

section Nonvanishing

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))

/-- **A nonzero tail projection.** Let `G` be locally of finite type, `U` a uniformly integral
family of compact open subgroups, and `π` an action by isometries with continuous orbit maps on
a nonzero space. Then some compact tail has a nonzero fixed vector: average a nonzero vector over a compact tail inside the set where its orbit stays
within half its norm. -/
theorem exists_tailProjection_ne_zero
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
    {x : E} (hx : x ≠ 0) :
    ∃ places : Finset (Langlands.Global.FinitePlace F), tailProjection U π places ≠ 0 := by
  let N := {a : AdelicGroupPoints F G | ‖π a x - x‖ < ‖x‖ / 2}
  have hN : N ∈ 𝓝 (1 : AdelicGroupPoints F G) :=
    (isOpen_lt ((hπc x).sub continuous_const).norm continuous_const).mem_nhds (by
      change ‖π 1 x - x‖ < ‖x‖ / 2
      simpa only [map_one, one_apply_eq_self, sub_self, norm_zero] using
        half_pos (norm_pos_iff.mpr hx))
  obtain ⟨places, hsub⟩ := exists_compactTail_subset U hUc hint hN
  let K := compactTail U places
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_compactTail U hUc hint places)
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K)
  let : SecondCountableTopology K :=
    inferInstanceAs (SecondCountableTopology ↥(K : Set (AdelicGroupPoints F G)))
  let τ := π.comp K.subtype
  have hτn (k : K) (y : E) : ‖τ k y‖ = ‖y‖ := hπn k y
  have hτc (y : E) : Continuous fun k : K => τ k y := (hπc y).comp continuous_subtype_val
  let z := compactIsometricAverage K τ hτn hτc x
  have hzfix (k : K) : π k z = z := compactIsometricAverage_fixed K τ hτn hτc k x
  have hbound : ‖z - x‖ ≤ ‖x‖ / 2 := by
    let νK := compactProbabilityHaar K
    have hconst : (∫ _ : K, x ∂νK) = x := by
      rw [integral_const, probReal_univ, one_smul]
    have hdiff : z - x = ∫ k : K, (τ k x - x) ∂νK := by
      calc
        z - x = (∫ k : K, τ k x ∂νK) - ∫ _ : K, x ∂νK := by
          rw [hconst]
          exact congrArg (fun y : E => y - x) (compactIsometricAverage_apply K τ hτn hτc x)
        _ = _ := (integral_sub (compactIsometricOrbit_integrable K τ hτn hτc x)
          (integrable_const x)).symm
    rw [hdiff]
    have hnormIntegral : ‖∫ k : K, (τ k x - x) ∂νK‖ ≤ (‖x‖ / 2) * νK.real Set.univ :=
      (norm_integral_le_of_norm_le_const (C := ‖x‖ / 2)
        (f := fun k : K => τ k x - x) (.of_forall fun k => le_of_lt (hsub k.property)))
    simpa only [probReal_univ, mul_one] using hnormIntegral
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg] at hbound
    exact (not_le_of_gt (half_lt_self (norm_pos_iff.mpr hx))) hbound
  refine ⟨places, fun h0 => hz0 ?_⟩
  have h := (tailProjection_apply_eq_self_iff U π).mpr fun k hk => hzfix ⟨k, hk⟩
  rw [h0, zero_apply] at h
  exact h.symm

end Nonvanishing

section Finiteness

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F,
    TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
variable {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}

local notation "Adeles" => AdelicGroupPoints F G
local notation "ιp" => fun p : Langlands.Global.FinitePlace F => ofPlace F G (Sum.inr p)

open scoped Classical in
/-- **Almost all fixed spaces are lines.** Let `G` be affine and locally of finite type, with
the groups `G(F_v)` at the finite places locally compact and totally disconnected. Let `π` act
by isometries with continuous orbit maps, and suppose its integrated operators of compactly supported continuous functions (for
the Haar measure) are compact, and `E` is nonzero. Suppose the `U v` are compact and uniformly
integral, and every adelic point has its `v`-component in `U v` for all but finitely many `v`.
Let every `ρ p` be an irreducible admissible representation of `G(F_p)` whose occurrences in
`E`, through the embedding of `G(F_p)` into the adelic group, separate operators
(`OccurrencesSeparate`). Then for all but finitely many finite places `q` the `U q`-fixed
vectors of `ρ q` form a line. -/
theorem finite_finrank_fixedVectors_ne_one
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
    (hcompact : ∀ (f : C_c(Adeles, ℂ)) (hf : Integrable f Measure.haar),
      IsCompactOperator (integratedIsometricAction Measure.haar π hπn
        (fun x => (hπc x).aestronglyMeasurable) f hf))
    (hρ : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
    (hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p))
    {x : E} (hx : x ≠ 0) :
    {q | Module.finrank ℂ (fixedVectors (ρ q) (U q).toSubgroup) ≠ 1}.Finite := by
  let μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)) :=
    fun v => Measure.haar
  let μinf : Measure (InfiniteAdelicGroupPoints F G) := Measure.haar
  let ν : Measure Adeles := Measure.haar
  have hcont := continuous_ofPlace_orbit (F := F) (G := G) hπc
  have hcomm := ofPlace_act_comm (F := F) (G := G) (π := π)
  have hρs : ∀ p, IsSmooth (ρ p) := fun p => (hρ p).1
  -- a nonzero tail projection
  obtain ⟨S0, hE0⟩ := exists_tailProjection_ne_zero U π hUc hint hπn hπc hx
  -- rank-one data at every place
  have hrank : ∀ p, ∃ K : OpenSubgroup (PlaceGroupPoints F G (.inr p)),
      IsCompact (K : Set (PlaceGroupPoints F G (.inr p))) ∧
      ∃ (ψ : Module.Dual ℂ (V p)) (w : V p), IsRankOneAt (ρ p) K ψ w ∧ ψ w = 1 := fun p => by
    obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (hirr p)
    exact exists_rankOne_of_ne_zero (hρ p).1 hv
  choose K hK ψ w hψw hψw1 using hrank
  let eK : ∀ p, Module.End ℂ (V p) := fun p => Hecke.heckeAction (μp p) (ρ p) (hρ p).1
    (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (K p) (hK p))
  have heK : ∀ p, IsHeckeOperator (μp p) (ρ p) (hρs p) (eK p) := fun p =>
    isHeckeOperator_integratedAction (μp p) (ρ p) (hρ p).1
      (Hecke.HeckeAlgebra.toTestFunction (μp p)
        (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (K p) (hK p)))
  have heU : ∀ p, IsHeckeOperator (μp p) (ρ p) (hρs p) (Hecke.heckeAction (μp p) (ρ p) (hρ p).1
      (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p))) := fun p =>
    isHeckeOperator_integratedAction (μp p) (ρ p) (hρ p).1
      (Hecke.HeckeAlgebra.toTestFunction (μp p)
        (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)))
  have hloc : ∀ p, localOperator (μp p) π (ofPlace F G (.inr p)) hπn (hcont p) (hρs p) (eK p) =
      placeProjection K π p := fun p => localOperator_unit K hK μp hπn hπc hρs hsep p
  have hlocU : ∀ p, localOperator (μp p) π (ofPlace F G (.inr p)) hπn (hcont p) (hρs p)
      (Hecke.heckeAction (μp p) (ρ p) (hρ p).1
        (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p))) =
      placeProjection U π p := fun p => localOperator_unit U hUc μp hπn hπc hρs hsep p
  -- the product of the rank-one operators over `S0` does not kill the tail projection
  have hX0 := localProd_comp_ne_zero μp π ιp hπn hcont hρ hirr hsep hcomm
    (Finset.nodup_toList S0) hψw1 (fun p => IsRankOneAt.isSmoothFiniteRank (hK p) (hψw p))
    (tailProjection U π S0)
    (fun p hp g => (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm) hE0
  have hrk : ∀ p, IsHeckeOperator (μp p) (ρ p) (hρs p) ((ψ p).smulRight (w p)) := fun p =>
    (hψw p).isHecke (μp p) (hρ p) (hirr p) (K p) (hK p)
  let L := localProd μp π ιp hπn hcont hρs S0.toList eK
  have hLP0 : L ∘L tailProjection U π S0 ≠ 0 := by
    intro h
    apply hX0
    have hfac : localProd μp π ιp hπn hcont hρs S0.toList (fun p => (ψ p).smulRight (w p)) =
        localProd μp π ιp hπn hcont hρs S0.toList (fun p => (ψ p).smulRight (w p)) ∘L L := by
      rw [localProd_comp_localProd μp π ιp hπn hcont hρs hsep hcomm (Finset.nodup_toList S0)
        (fun p _ => hrk p) (fun p _ => heK p)]
      congr 1
      funext p
      exact (smulRight_mul_heckeAction (μp p) (hρ p).1 (K p) (hK p) (hψw p)).symm
    change localProd μp π ιp hπn hcont hρs S0.toList (fun p => (ψ p).smulRight (w p)) ∘L
      tailProjection U π S0 = 0
    rw [hfac, ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_zero]
  obtain ⟨y, hy⟩ : ∃ y, (L ∘L tailProjection U π S0) y ≠ 0 := by
    by_contra! h
    exact hLP0 (ContinuousLinearMap.ext h)
  -- an archimedean approximate identity
  let σ : InfiniteAdelicGroupPoints F G →* (E →L[ℂ] E) := π.comp (ofInfinite F G).toMonoidHom
  have hσi : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y := fun g =>
    (LinearMap.norm_map_iff_inner_map_map (σ g)).mp (fun z => hπn _ z)
  have hσc : ∀ x, Continuous fun g => σ g x := fun x => (hπc x).comp (ofInfinite F G).continuous
  obtain ⟨f, hf, hfprop, -, hsymm, htend, -⟩ := rightHaarHermitianApproximation μinf σ hσi hσc
  let Tn (n : ℕ) : E →L[ℂ] E := integratedIsometricAction μinf.inv σ (fun g x => hπn _ x)
    (fun x => (hσc x).stronglyMeasurable.aestronglyMeasurable)
    (fun g => (f n g : ℂ)) (hf n).ofReal
  obtain ⟨n, hn⟩ : ∃ n, Tn n ((L ∘L tailProjection U π S0) y) ≠ 0 := by
    by_contra! hall
    have ht : Tendsto (fun n => Tn n ((L ∘L tailProjection U π S0) y)) atTop
        (𝓝 ((L ∘L tailProjection U π S0) y)) := htend _
    simp only [hall] at ht
    exact hy (tendsto_nhds_unique ht tendsto_const_nhds)
  let b : C_c(InfiniteAdelicGroupPoints F G, ℂ) :=
    { toFun := fun g => (((Measure.modularCharacter g : ℝ≥0) : ℝ) : ℂ) * (f n g : ℂ)
      continuous_toFun :=
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
          Langlands.Haar.continuous_modularCharacter_of_locallyCompact)).mul
          (Complex.continuous_ofReal.comp (hfprop n).1)
      hasCompactSupport' := ((hfprop n).2.1.comp_left Complex.ofReal_zero).mul_left }
  have hb : Integrable b μinf := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  let X := integratedIsometricAction μinf σ (fun _ x => hπn _ x)
    (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable) b hb
  have hXT : X = Tn n := by
    ext v
    rw [integratedIsometricAction_apply]
    change _ = ∫ g, (f n g : ℂ) • σ g v ∂μinf.inv
    rw [(Langlands.Haar.haarInversionDensity _ μinf).1, integral_withDensity_eq_integral_smul
      Langlands.Haar.continuous_modularCharacter_of_locallyCompact.measurable]
    apply integral_congr_ae
    filter_upwards [] with g
    change ((((Measure.modularCharacter g : ℝ≥0) : ℝ) : ℂ) * (f n g : ℂ)) • σ g v =
      ((Measure.modularCharacter g : ℝ≥0) : ℝ) • ((f n g : ℂ) • σ g v)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rfl
  -- the test function
  obtain ⟨wS, hwS⟩ : ∃ wS : ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G (.inr p)), ∀ p, wS p =
        Hecke.HeckeAlgebra.toTestFunction (μp p)
          (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (K p) (hK p)) := ⟨_, fun _ => rfl⟩
  have hwS0 : ∀ p (h : PlaceGroupPoints F G (.inr p)), h ∉ (K p : Set _) → wS p h = 0 := by
    intro p h hh
    rw [hwS p]
    change Hecke.HeckeAlgebra.normalizedIndicator (μp p) (K p) (hK p) h = 0
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hh, mul_zero]
  have htail : IsClopen {g' : Adeles | ∀ v, v ∉ S0 → atPlace F G (.inr v) g' ∈ U v} :=
    ⟨isClosed_tail U S0, isOpen_tail U hev S0⟩
  let wfun : Adeles → ℂ := fun g => b (infinite F G g) *
    (∏ p : S0, wS p.1 (atPlace F G (.inr p.1) g)) *
    Set.indicator {g' : Adeles | ∀ v, v ∉ S0 → atPlace F G (.inr v) g' ∈ U v}
      (fun _ => (1 : ℂ)) g
  have hwcont : Continuous wfun := by
    have h1 : Continuous fun g : Adeles => b (infinite F G g) :=
      b.continuous.comp (infinite F G).continuous
    have h2 : Continuous fun g : Adeles => ∏ p : S0, wS p.1 (atPlace F G (.inr p.1) g) :=
      continuous_finsetProd _ fun p _ =>
        (SchwartzBruhat.continuous (wS p.1)).comp (atPlace F G (.inr p.1)).continuous
    have h3 : Continuous (Set.indicator
        {g' : Adeles | ∀ v, v ∉ S0 → atPlace F G (.inr v) g' ∈ U v} (fun _ => (1 : ℂ))) :=
      htail.continuous_indicator continuous_const
    exact (h1.mul h2).mul h3
  have hw_apply : ∀ g, wfun g = b (infinite F G g) *
      (∏ p : S0, wS p.1 (atPlace F G (.inr p.1) g)) *
      Set.indicator {g' : Adeles | ∀ v, v ∉ S0 → atPlace F G (.inr v) g' ∈ U v}
        (fun _ => (1 : ℂ)) g := fun g => rfl
  have hwsupp : HasCompactSupport wfun := by
    refine HasCompactSupport.intro (isCompact_box U hUc hint S0 b.hasCompactSupport
      (K := fun p => (K p : Set (PlaceGroupPoints F G (.inr p)))) fun p _ => hK p) ?_
    intro g hg
    rw [hw_apply]
    by_cases h1 : infinite F G g ∈ tsupport b
    · by_cases h2 : ∀ p ∈ S0, atPlace F G (.inr p) g ∈ K p
      · have h3 : g ∉ {g' : Adeles | ∀ v, v ∉ S0 → atPlace F G (.inr v) g' ∈ U v} :=
          fun h3 => hg ⟨h1, h2, h3⟩
        rw [Set.indicator_of_notMem h3, mul_zero]
      · push Not at h2
        obtain ⟨p, hp, hpK⟩ := h2
        have hprod : (∏ p : S0, wS p.1 (atPlace F G (.inr p.1) g)) = 0 :=
          Finset.prod_eq_zero (f := fun p : S0 => wS p.1 (atPlace F G (.inr p.1) g))
            (Finset.mem_univ ⟨p, hp⟩) (hwS0 p _ hpK)
        rw [hprod, mul_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, zero_mul]
  let wC : C_c(Adeles, ℂ) := ⟨⟨wfun, hwcont⟩, hwsupp⟩
  have hwint : Integrable wC ν := wC.continuous.integrable_of_hasCompactSupport wC.hasCompactSupport
  let T := integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) wC hwint
  have hTc : IsCompactOperator T := hcompact wC hwint
  obtain ⟨κ, hκ, -, hsplit⟩ := exists_tailSplit U hUc hint hev μp μinf ν S0
  have hLh : (S0.toList.map fun p => heckeOperator (μp p) π (ofPlace F G (.inr p)) hπn
      (fun x => (hπc x).comp (continuous_ofPlace F G _)) (wS p)).prod = L := by
    change _ = (S0.toList.map fun p => localOperator (μp p) π (ofPlace F G (.inr p)) hπn
      (hcont p) (hρs p) (eK p)).prod
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [hloc p, hwS p]
    exact (placeProjection_eq_heckeOperator K hπn p (μp p) (hcont p) (hK p)).symm
  have hTeq : T = L * (X * ((κ : ℂ) • tailProjection U π S0)) := by
    rw [← hLh]
    exact hsplit E π hπn hπc b hb wS hwint
  -- commutation relations
  have hXcomm : ∀ a : Adeles, (∀ g, Commute a (ofInfinite F G g)) → Commute (π a) X := by
    intro a ha
    have h := commute_integrate μinf σ (fun _ x => hπn _ x)
      (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable) (π a)
      (fun g => (ha g).map π) b
    rwa [integrate_eq _ _ _ _ _ hb] at h
  have hofPlace : ∀ (p : Langlands.Global.FinitePlace F) (h : PlaceGroupPoints F G (.inr p)) g,
      Commute (ofPlace F G (.inr p) h) (ofInfinite F G g) := fun p h g =>
    IsotypicTrace.ofPlace_mul_comm F G p h
      ((IsotypicTrace.mem_awaySubgroup F G p).mpr (finitePlace_of_infinite F G p g))
  have hLX : Commute L X := by
    have h := localProd_commute_of_commute μp π ιp hπn hcont hρs hsep (l := S0.toList)
      (fun p _ => heK p) X fun p _ g => ((hXcomm _ (hofPlace p g)).eq).symm
    exact h.symm
  have hLP : Commute L (tailProjection U π S0) := by
    have h := localProd_commute_of_commute μp π ιp hπn hcont hρs hsep (l := S0.toList)
      (fun p _ => heK p) (tailProjection U π S0)
      fun p hp g => (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) g).symm
    exact h.symm
  have hXP : Commute X (tailProjection U π S0) := by
    have h := commute_integrate μinf σ (fun _ x => hπn _ x)
      (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable)
      (tailProjection U π S0) (fun g => (tailProjection_ofInfinite U hπn S0 g).symm) b
    rw [integrate_eq _ _ _ _ _ hb] at h
    exact h.symm
  -- symmetry and nonvanishing of `T`
  have hLsym : ∀ l : List (Langlands.Global.FinitePlace F), l.Nodup →
      ((localProd μp π ιp hπn hcont hρs l eK : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    intro l hl
    induction l with
    | nil => exact fun _ _ => rfl
    | cons p l ih =>
      rw [localProd_cons]
      refine isSymmetric_comp_of_commute ?_ (ih (List.nodup_cons.mp hl).2) ?_
      · rw [hloc p]
        exact Submodule.starProjection_isSymmetric (K := _)
      · exact localOperator_comp_localProd μp π ιp hπn hcont hρs hsep hcomm
          (List.nodup_cons.mp hl).1 (heK p) fun q _ => heK q
  have hPsym : ((tailProjection U π S0 : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric :=
    Submodule.starProjection_isSymmetric (K := _)
  have hκPsym : ((((κ : ℂ) • tailProjection U π S0 : E →L[ℂ] E)) : E →ₗ[ℂ] E).IsSymmetric := by
    rw [ContinuousLinearMap.toLinearMap_smul]
    exact hPsym.smul (Complex.conj_ofReal κ)
  have hXsym : ((X : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    rw [hXT]
    exact (hsymm n).1
  have hTsym : T.IsSymmetric := by
    rw [hTeq]
    exact isSymmetric_comp_of_commute (hLsym _ (Finset.nodup_toList S0))
      (isSymmetric_comp_of_commute hXsym hκPsym (hXP.smul_right _).eq)
      (hLX.mul_right (hLP.smul_right _)).eq
  have hT0 : T ≠ 0 := by
    have hTy : T y = (κ : ℂ) • Tn n ((L ∘L tailProjection U π S0) y) := by
      rw [hTeq, ← hXT, ← mul_assoc, hLX.eq, mul_assoc, mul_smul_comm, mul_smul_comm,
        smul_apply]
      rfl
    intro h0
    rw [h0, zero_apply] at hTy
    exact hn ((smul_eq_zero.mp hTy.symm).resolve_left (by exact_mod_cast hκ.ne'))
  -- a nonzero finite-dimensional eigenspace
  obtain ⟨c, hc0, hW0, hWfd⟩ := exists_eigenspace T hTc hTsym hT0
  let W := Module.End.eigenspace T.toLinearMap c
  have : FiniteDimensional ℂ W := hWfd
  have hmemW : ∀ v, v ∈ W ↔ T v = c • v := fun v => Module.End.mem_eigenspace_iff
  have hT' : T = ((κ : ℂ) • tailProjection U π S0) * X * L := by
    rw [hTeq, (hLX.mul_right (hLP.smul_right _)).eq, (hXP.smul_right (κ : ℂ)).eq]
  have hPq : ∀ q, q ∉ S0 →
      placeProjection U π q * tailProjection U π S0 = tailProjection U π S0 := by
    intro q hq
    have hidem : placeProjection U π q ∘L placeProjection U π q = placeProjection U π q :=
      fixedProjection_idem _
    change placeProjection U π q ∘L tailProjection U π S0 = tailProjection U π S0
    rw [tailProjection_eq_placeProjection_comp U hπn hq, ← ContinuousLinearMap.comp_assoc, hidem]
  have hTfix : ∀ q, q ∉ S0 → placeProjection U π q * T = T := by
    intro q hq
    rw [hT', ← mul_assoc, ← mul_assoc, mul_smul_comm, hPq q hq]
  -- stability of the eigenspace at the places outside `S0`
  have hstable : ∀ q, q ∉ S0 → IsRankOneStable μp π ιp hπn hcont hρ U hUc q W := by
    intro q hq
    refine ⟨fun v hv => ?_, fun φ u hφu v hv => ?_⟩
    · have hv' : T v = c • v := (hmemW v).mp hv
      have hvT : v = c⁻¹ • T v := by rw [hv', smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hlocU q, hvT, map_smul]
      congr 1
      exact congrArg (fun S : E →L[ℂ] E => S v) (hTfix q hq)
    · have hv' : T v = c • v := (hmemW v).mp hv
      have hY := hφu.isHecke (μp q) (hρ q) (hirr q) (U q) (hUc q)
      let Y := localOperator (μp q) π (ofPlace F G (.inr q)) hπn (hcont q) (hρs q)
        (φ.smulRight u)
      have hYPq : Y ∘L placeProjection U π q = Y := by
        rw [← hlocU q, ← localOperator_mul (μp q) π (ofPlace F G (.inr q)) hπn (hcont q) (hρs q)
          (hsep q) hY (heU q), smulRight_mul_heckeAction (μp q) (hρ q).1 (U q) (hUc q) hφu]
      have hPqY : placeProjection U π q ∘L Y = Y := by
        rw [← hlocU q, ← localOperator_mul (μp q) π (ofPlace F G (.inr q)) hπn (hcont q) (hρs q)
          (hsep q) (heU q) hY, heckeAction_mul_smulRight (μp q) (hρ q).1 (U q) (hUc q) hφu]
      have hYE' : tailProjection U π (insert q S0) ∘L Y = Y ∘L tailProjection U π (insert q S0) :=
        localOperator_commute (μp q) π (ofPlace F G (.inr q)) hπn (hcont q) (hρs q) (hsep q) hY
          (tailProjection U π (insert q S0))
          fun g => (tailProjection_ofPlace U hπn (Finset.mem_insert_self q S0) g).symm
      have hYP0 : Commute Y (tailProjection U π S0) := by
        change Y ∘L tailProjection U π S0 = tailProjection U π S0 ∘L Y
        rw [tailProjection_eq_placeProjection_comp U hπn hq, ← ContinuousLinearMap.comp_assoc,
          hYPq, ContinuousLinearMap.comp_assoc, hYE', ← ContinuousLinearMap.comp_assoc, hPqY]
      have hYL : Commute Y L :=
        localOperator_comp_localProd μp π ιp hπn hcont hρs hsep hcomm
          (fun h => hq (Finset.mem_toList.mp h)) hY fun p _ => heK p
      have hYX : Commute Y X :=
        (localOperator_commute (μp q) π (ofPlace F G (.inr q)) hπn (hcont q) (hρs q) (hsep q) hY
          X fun g => ((hXcomm _ (hofPlace q g)).eq).symm).symm
      have hYT : Commute Y T := by
        rw [hTeq]
        exact hYL.mul_right (hYX.mul_right (hYP0.smul_right _))
      refine (hmemW _).mpr ?_
      change T (Y v) = c • Y v
      calc T (Y v) = (T * Y) v := rfl
        _ = (Y * T) v := (congrArg (fun S : E →L[ℂ] E => S v) hYT.eq).symm
        _ = Y (c • v) := by rw [← hv']; rfl
        _ = c • Y v := map_smul _ _ _
  -- counting dimensions
  have hfin := finite_of_finiteDimensional μp π ιp hπn hcont hρ hirr hsep hcomm U hUc W hW0
    {q | q ∉ S0 ∧ 2 ≤ Module.finrank ℂ (fixedVectors (ρ q) (U q).toSubgroup)}
    fun q hq => ⟨hq.2, hstable q hq.1⟩
  refine (S0.finite_toSet.union hfin).subset fun q hq => ?_
  by_cases hqS : q ∈ S0
  · exact Or.inl hqS
  · refine Or.inr ⟨hqS, ?_⟩
    have hq1 : Module.finrank ℂ (fixedVectors (ρ q) (U q).toSubgroup) ≠ 1 := hq
    have hq0 : Module.finrank ℂ (fixedVectors (ρ q) (U q).toSubgroup) ≠ 0 := by
      intro h0
      have := (hρ q).2 (U q)
      have hbot : fixedVectors (ρ q) (U q).toSubgroup = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hzero : Hecke.heckeAction (μp q) (ρ q) (hρ q).1
          (Hecke.HeckeAlgebra.normalizedIndicator (μp q) (U q) (hUc q)) = 0 := by
        ext v
        have hv := Hecke.heckeAction_normalizedIndicator_mem (μp q) (ρ q) (hρ q).1 (U q) (hUc q) v
        rw [hbot, Submodule.mem_bot] at hv
        exact hv
      have hPq0 : placeProjection U π q = 0 := by
        rw [← hlocU q, hzero]
        have h := localOperator_smul (μp q) π (ofPlace F G (.inr q)) hπn (hcont q) (hρs q)
          (hsep q) 0 (heU q)
        rw [zero_smul, zero_smul] at h
        exact h
      apply hE0
      rw [tailProjection_eq_placeProjection_comp U hπn hqS, hPq0, ContinuousLinearMap.zero_comp]
    omega

end Finiteness

end Langlands.TraceFormula.RestrictedTensor
