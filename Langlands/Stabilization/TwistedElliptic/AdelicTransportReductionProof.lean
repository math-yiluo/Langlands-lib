import Langlands.Stabilization.TwistedElliptic.AdelicTransportSteps
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerClosedProof
import Langlands.GroupScheme.IntegralLinearEmbedding.ClosedEmbedding
import Langlands.Global.AdelicGroupPolish

/-! # Proof of the reduction of the transport to adelic inner forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u v

namespace TraceDensity

variable {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
  {K : Type u} [NontriviallyNormedField K] {n : ℕ}

/-- If two measures agree in the sense of `Agrees`, and so do the first and a multiple `c` of
the second, and both measures are calibrated on their subgroups, then `c = 1`. -/
theorem eq_one_of_agrees {M : B → Matrix (Fin n) (Fin n) K} {mult : ℕ} {S T : Subgroup B}
    {C : Set B} {mx my : Measure B} {c : ℝ≥0}
    (h : Agrees M mult S T C mx my) (h' : Agrees M mult S T C mx (c • my))
    (hS : Calibrated M mult S C mx) (hT : Calibrated M mult T C my) : c = 1 := by
  obtain ⟨d₁, c₁, c₂, h₁, h₂, hA⟩ := h
  obtain ⟨d₂, c₃, c₄, h₃, h₄, hB⟩ := h'
  have L₁ := hS d₂ d₁ c₃ c₁ h₃ h₁
  have L₂ := hT d₁ d₂ c₂ c₄ h₂ h₄
  have p₁ := c₁.density_pos mult h₁
  have p₂ := c₂.density_pos mult h₂
  have p₃ := c₃.density_pos mult h₃
  have p₄ := c₄.density_pos mult h₄
  have hprod := ((tendsto_const_nhds (x := (c : ℝ))).mul L₂).mul hA |>.mul L₁
  have hev := hA.eventually_ne (div_pos p₂ p₁).ne'
  have hB' := hB.congr' (f₂ := fun r => (c : ℝ) *
      ((my (c₄.tube C r)).toReal / (my (c₂.tube C r)).toReal) *
      ((my (c₂.tube C r)).toReal / (mx (c₁.tube C r)).toReal) *
      ((mx (c₁.tube C r)).toReal / (mx (c₃.tube C r)).toReal)) (by
    filter_upwards [hev] with r hr
    obtain ⟨hb, ha⟩ := div_ne_zero_iff.mp hr
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal]
    simp only [div_eq_mul_inv]
    calc (c : ℝ) * (my (c₄.tube C r)).toReal * ((mx (c₃.tube C r)).toReal)⁻¹
        = (c : ℝ) * (my (c₄.tube C r)).toReal *
            (((my (c₂.tube C r)).toReal)⁻¹ * (my (c₂.tube C r)).toReal) *
            (((mx (c₁.tube C r)).toReal)⁻¹ * (mx (c₁.tube C r)).toReal) *
            ((mx (c₃.tube C r)).toReal)⁻¹ := by
          rw [inv_mul_cancel₀ hb, inv_mul_cancel₀ ha]; ring
      _ = _ := by ring)
  have heq := tendsto_nhds_unique hprod hB'
  have hq : 0 < c₄.density mult / c₃.density mult := div_pos p₄ p₃
  have e : (c : ℝ) * (c₄.density mult / c₂.density mult) *
      (c₂.density mult / c₁.density mult) * (c₁.density mult / c₃.density mult) =
      (c : ℝ) * (c₄.density mult / c₃.density mult) := by
    field_simp
  have : (c : ℝ) * (c₄.density mult / c₃.density mult) =
      1 * (c₄.density mult / c₃.density mult) := by
    rw [← e, heq, one_mul]
  have := mul_right_cancel₀ hq.ne' this
  exact_mod_cast this

end TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {I G H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

theorem eq_one_of_compare {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    {S T : Subgroup (AdelicGroupPoints F H)} {C : Set (AdelicGroupPoints F H)}
    {mx my : AdelicMeasure H} {c : ℝ≥0} {p : Place F}
    (h : Compare ρ S T C mx my p) (h' : Compare ρ S T C mx (c • my) p)
    (hS : CalibratedAt ρ S C mx p) (hT : CalibratedAt ρ T C my p) : c = 1 := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact eq_one_of_agrees h h' hS hT
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact eq_one_of_agrees h h' hS hT

theorem exists_transfer {B : Type v} [Group B] [TopologicalSpace B] {S T : Subgroup B}
    (h : S = T) (C : Set S) (hc : IsCompact C) (hn : C ∈ 𝓝 1) :
    ∃ C' : Set T, IsCompact C' ∧ C' ∈ 𝓝 1 ∧ Subtype.val '' C' = Subtype.val '' C := by
  subst h
  exact ⟨C, hc, hn, rfl⟩

end TraceDensity

namespace AdelicPair

open TraceDensity

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

theorem isTransport_iff (m : P.Family) :
    P.IsTransport m ↔ ∃ da, IsConnectedTamagawa da ∧ P.TransportsFrom da m := by
  constructor
  · rintro ⟨h1, ⟨da, hda, h2⟩, h3, h4⟩
    exact ⟨da, hda, h1, h2, h3, h4⟩
  · rintro ⟨da, hda, h1, h2, h3, h4⟩
    exact ⟨h1, ⟨da, hda, h2⟩, h3, h4⟩

theorem push_injective (x : P.Rep) :
    Function.Injective (fun dm : Measure (P.stab x) => dm.map Subtype.val) := by
  intro dm dm' h
  have hm : MeasurableEmbedding (Subtype.val : P.stab x → AdelicGroupPoints F P.H) :=
    MeasurableEmbedding.subtype_coe (P.isClosed_stab x).measurableSet
  have h' : dm.map Subtype.val = dm'.map Subtype.val := h
  have := congrArg (Measure.comap (Subtype.val : P.stab x → AdelicGroupPoints F P.H)) h'
  simpa only [hm.comap_map] using this

theorem exists_eq_smul (x : P.Rep) (dm dm' : Measure (P.stab x)) [dm.IsHaarMeasure]
    [dm'.IsHaarMeasure] : ∃ c : ℝ≥0, dm' = c • dm := by
  have := P.reductive.isAffineHom
  have := P.reductive.smooth
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : LocallyCompactSpace (P.stab x) :=
    (P.isClosed_stab x).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (AdelicGroupPoints F P.H) :=
    AdelicGroupPoints.secondCountableTopology F P.H
  have : SecondCountableTopology (P.stab x) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul dm' dm⟩

theorem exists_compact_away (x : P.Rep) (p : Place F) :
    ∃ C : Set (away (P.stab x) p), IsCompact C ∧ C ∈ 𝓝 1 := by
  have := P.reductive.isAffineHom
  have := P.reductive.smooth
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have hker : IsClosed ((AdelicGroupPoints.atPlace F P.H p).toMonoidHom.ker :
      Set (AdelicGroupPoints F P.H)) :=
    isClosed_singleton.preimage (map_continuous (AdelicGroupPoints.atPlace F P.H p))
  have hc : IsClosed (away (P.stab x) p : Set (AdelicGroupPoints F P.H)) :=
    (P.isClosed_stab x).inter hker
  have : LocallyCompactSpace (away (P.stab x) p) :=
    hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds (1 : away (P.stab x) p)
  exact ⟨C, hC, hn⟩

omit [NumberField F] in
theorem exists_closedRepresentation :
    ∃ (n : ℕ) (ρ : MatrixRepresentation P.H (Fin n)), IsClosedSubgroup ρ := by
  have := P.reductive.isAffineHom
  have := P.reductive.smooth
  exact IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid F P.H inferInstance
    inferInstance inferInstance

theorem push_smul (m : P.Family) (x : P.Rep) (c : ℝ≥0) :
    (c • m x).map Subtype.val = c • P.push m x :=
  Measure.map_smul c measurable_subtype_coe.aemeasurable

theorem conj_map_injective (g : AdelicGroupPoints F P.H) :
    Function.Injective (fun dm : AdelicMeasure P.H => dm.map (fun a => g⁻¹ * a * g)) := by
  intro dm dm' h
  have := P.reductive.isAffineHom
  have := P.reductive.smooth
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have hc : Continuous (fun a : AdelicGroupPoints F P.H => g⁻¹ * a * g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hc' : Continuous (fun a : AdelicGroupPoints F P.H => g * a * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h' := congrArg (Measure.map (fun a : AdelicGroupPoints F P.H => g * a * g⁻¹)) h
  simp only at h'
  rw [Measure.map_map hc'.measurable hc.measurable,
    Measure.map_map hc'.measurable hc.measurable] at h'
  have hid : (fun a : AdelicGroupPoints F P.H => g * a * g⁻¹) ∘ (fun a => g⁻¹ * a * g) = id := by
    funext a; simp [mul_assoc]
  rwa [hid, Measure.map_id, Measure.map_id] at h'

theorem conjStep_iff {m m' : P.Family} (hm : P.IsTransport m) (hm' : P.IsTransport m')
    {x y : P.Rep} (h : P.ConjStep x y) : m x = m' x ↔ m y = m' y := by
  obtain ⟨g, hg⟩ := h
  have hy := hm.2.2.1 x y g hg
  have hy' := hm'.2.2.1 x y g hg
  constructor
  · intro hx
    apply P.push_injective y
    show P.push m y = P.push m' y
    rw [hy, hy']
    simp only [push, hx]
  · intro hxy
    apply P.push_injective x
    show P.push m x = P.push m' x
    apply P.conj_map_injective g
    show (P.push m x).map _ = (P.push m' x).map _
    rw [← hy, ← hy']
    simp only [push, hxy]

theorem placeStep {m m' : P.Family} (hm : P.IsTransport m) (hm' : P.IsTransport m')
    (hL : AdelicTubeRatioStatement.{u}) {x y : P.Rep} (h : P.PlaceStep x y)
    (hx : m x = m' x) : m y = m' y := by
  obtain ⟨p, hp⟩ := h
  have := (hm.1 y).1
  have := (hm'.1 y).1
  obtain ⟨c, hc⟩ := P.exists_eq_smul y (m y) (m' y)
  obtain ⟨n, ρ, hρ⟩ := P.exists_closedRepresentation
  obtain ⟨C, hCc, hCn⟩ := P.exists_compact_away x p
  obtain ⟨C', hC'c, hC'n, hC'⟩ := exists_transfer hp C hCc hCn
  have h₁ := hm.2.2.2 x y p hp n ρ hρ C hCc hCn
  have h₂ := hm'.2.2.2 x y p hp n ρ hρ C hCc hCn
  have hpx : P.push m' x = P.push m x := by
    show (m' x).map Subtype.val = (m x).map Subtype.val
    rw [hx]
  have hpy : P.push m' y = c • P.push m y := by
    show (m' y).map Subtype.val = c • (m y).map Subtype.val
    rw [hc]
    exact Measure.map_smul c measurable_subtype_coe.aemeasurable
  rw [hpx, hpy] at h₂
  have hLx := hL R P x (m x) (hm.1 x).1 p n ρ hρ C hCc hCn
  have hLy := hL R P y (m y) (hm.1 y).1 p n ρ hρ C' hC'c hC'n
  rw [hC'] at hLy
  have hc1 := eq_one_of_compare ρ h₁ h₂ hLx hLy
  rw [hc, hc1, one_smul]

theorem base_eq {m m' : P.Family} (hm : P.IsTransport m) (hm' : P.IsTransport m')
    (hCT : ConnectedTamagawaStatement.{u}) (x : P.Rep) (hx : x.val = 1) : m x = m' x := by
  obtain ⟨da, hda, hb⟩ := hm.2.1
  obtain ⟨da', hda', hb'⟩ := hm'.2.1
  obtain ⟨db, -, huniq⟩ := (hCT P.connected).2.2.2
  have hdd : da = da' := (huniq da hda).trans (huniq da' hda').symm
  apply P.push_injective x
  show P.push m x = P.push m' x
  rw [hb x hx, hb' x hx, hdd]

theorem invariant_one : P.Invariant 1 := by
  intro σ
  rw [map_one, inv_one, mul_one]
  exact one_mem _

end AdelicPair

/-- `ConnectedTamagawaStatement` and the three inputs of `AdelicTransportSteps` imply
`AdelicTransportStatement`. -/
theorem adelicTransportReduction : AdelicTransportReductionStatement.{u} := by
  intro hCT hE hU hL F _ _ G hG θ p hp R P
  refine ⟨fun x => P.isClosed_stab x, ?_⟩
  obtain ⟨db, hdb, -⟩ := (hCT P.connected).2.2.2
  have hHaar : db.IsHaarMeasure := by
    obtain ⟨-, t, ht, -⟩ := hdb
    exact ht.1
  obtain ⟨m, hm⟩ := hE R P db hHaar
  have hm₀ : P.IsTransport m := (P.isTransport_iff m).2 ⟨db, hdb, hm⟩
  refine ⟨m, hm₀, fun m' hm' => ?_⟩
  let x₀ : P.Rep := ⟨1, P.invariant_one⟩
  have key : ∀ a b, Relation.EqvGen P.Step a b → (m a = m' a ↔ m b = m' b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases h with h | ⟨q, hq⟩
      · exact P.conjStep_iff hm₀ hm' h
      · exact ⟨P.placeStep hm₀ hm' hL ⟨q, hq⟩, P.placeStep hm₀ hm' hL ⟨q, hq.symm⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  funext x
  exact ((key x₀ x (hU R P x₀ x rfl)).1 (P.base_eq hm₀ hm' hCT x₀ rfl)).symm

end Langlands.Stabilization.TwistedElliptic
