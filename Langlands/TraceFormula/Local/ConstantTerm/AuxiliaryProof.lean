import Langlands.TraceFormula.Local.ConstantTerm.CompactProof
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.TraceFormula.Local.ConstantTerm.Auxiliary

/-! # Central characters, support and comparison of auxiliary constant terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

namespace AuxiliaryChart

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} {P : LeviChart B C}
  {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] {X₁ : Type v} [TopologicalSpace X₁]
  {M₁ : Type w} [Group M₁] [TopologicalSpace M₁] {Y₁ : Type z} [TopologicalSpace Y₁]
  {B₁ : TwistedSpace G₁ X₁} {C₁ : TwistedSpace M₁ Y₁} {Z : Type w} [CommGroup Z]
  (A : AuxiliaryChart P B₁ C₁ Z)

/-- Every lift computes the same action, since the kernel acts trivially by conjugation. -/
theorem act_lift (g : G₁) (x : X₁) : A.act (A.π g) x = B₁.conj g x := by
  let s := Function.surjInv A.surjective (A.π g)
  have h : A.π s = A.π g := Function.surjInv_eq A.surjective _
  obtain ⟨a, ha⟩ := (A.kernel (g⁻¹ * s)).mp (by rw [map_mul, map_inv, h, inv_mul_cancel])
  have hs : s = g * A.i (A.c a) := by rw [ha, mul_inv_cancel_left]
  change B₁.conj s x = _
  rw [hs, B₁.conj_mul, A.conjCenter]

/-- Joint continuity descends along the open quotient `π × id`. -/
theorem continuous_act [IsTopologicalGroup G₁] :
    Continuous (fun q : G × X₁ => A.act q.1 q.2) := by
  have hπ : IsOpenQuotientMap A.π := ⟨A.surjective, A.π.continuous, A.openMap⟩
  have h := hπ.prodMap (IsOpenQuotientMap.id (X := X₁))
  rw [h.isQuotientMap.continuous_iff]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, A.act_lift]
  exact ParabolicChart.continuous_conj B₁ A.ambient

/-- Projecting lifted conjugation gives ordinary twisted conjugation downstairs. -/
theorem project_act (g : G) (x : X₁) : A.πX (A.act g x) = B.conj g (A.πX x) := by
  obtain ⟨g, rfl⟩ := A.surjective g
  rw [A.act_lift, TwistedSpace.conj, A.projectRight, A.projectLeft, map_inv]
  rfl

/-- Lifted conjugation commutes with left translation by the central kernel. -/
theorem act_center (a : Z) (g : G) (x : X₁) :
    A.act g (B₁.left (A.i (A.c a)) x) = B₁.left (A.i (A.c a)) (A.act g x) := by
  obtain ⟨g, rfl⟩ := A.surjective g
  rw [A.act_lift, A.act_lift, TwistedSpace.conj, ← B₁.mul_left, ← A.central,
    B₁.mul_left, B₁.commute]
  rfl

/-- The point where the auxiliary integral evaluates the test varies continuously. -/
theorem continuous_argument [IsTopologicalGroup G₁] :
    Continuous (fun z : Y₁ × (P.U × P.K) =>
      A.act z.2.2.val (B₁.right (A.j z.1) (A.σ z.2.1))) :=
  A.continuous_act.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
    (A.ambient.continuous_right.comp ((A.continuousJ.comp continuous_fst).prodMk
      (A.σ.continuous.comp (continuous_fst.comp continuous_snd)))))

/-- The projected argument is the argument of the downstairs constant term at `πY y`. -/
theorem project_argument (y : Y₁) (q : P.U × P.K) :
    A.πX (A.act q.2.val (B₁.right (A.j y) (A.σ q.1))) =
      B.conj q.2.val (B.right (P.j (A.πY y)) q.1.val) := by
  rw [A.project_act, A.projectRight, A.projectJ, A.lift]

end AuxiliaryChart

/-- Central translation multiplies the auxiliary constant term by the inverse character. -/
theorem auxiliaryCentral : AuxiliaryCentralStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ X _ M _ _ _ Y _ B C P G₁ _ _ X₁ _ M₁ _ _ Y₁ _ B₁ C₁ Z _ A dg dm
    ω χ f hf a y
  have hπ : A.πY y = A.πY (C₁.left (A.c a) y) := (A.fiberY _ _).mpr ⟨a, rfl⟩
  have h (q : P.U × P.K) :
      (ω q.2.val : ℂ) * f (A.act q.2.val (B₁.right (A.j (C₁.left (A.c a) y)) (A.σ q.1))) =
        (((χ a)⁻¹ : ℂˣ) : ℂ) * ((ω q.2.val : ℂ) *
          f (A.act q.2.val (B₁.right (A.j y) (A.σ q.1)))) := by
    rw [A.left, B₁.commute, A.act_center, hf, mul_left_comm]
  unfold AuxiliaryChart.constantTerm
  rw [← hπ]
  simp_rw [h]
  rw [integral_const_mul, mul_left_comm]

/-- For an open surjection from a locally compact space, a single compact subset of the
source meets every fiber above a given compact set. -/
theorem compact_lifts {X : Type v} [TopologicalSpace X] [LocallyCompactSpace X]
    {Y : Type z} [TopologicalSpace Y] {π : X → Y} (ho : IsOpenMap π)
    (hs : Function.Surjective π) {T : Set Y} (hT : IsCompact T) :
    ∃ S : Set X, IsCompact S ∧ T ⊆ π '' S := by
  choose K hK hn using (fun x : X => exists_compact_mem_nhds x)
  have hc : T ⊆ ⋃ x, π '' interior (K x) := by
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hn x), rfl⟩
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover _ (fun x => ho _ isOpen_interior) hc
  refine ⟨⋃ x ∈ t, K x, t.finite_toSet.isCompact_biUnion (fun x _ => hK x), ?_⟩
  intro y hy
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact ⟨z, Set.mem_iUnion₂.mpr ⟨x, hx, interior_subset hz⟩, rfl⟩

/-- A compact bound downstairs gives absolute convergence, continuity and compact support
modulo the central action upstairs. -/
theorem auxiliaryCompact : AuxiliaryCompactStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P G₁ _ _ _ X₁ _ M₁ _ _ Y₁ _ _
    B₁ C₁ Z _ A dg _ dm _ ω hω f hf hs
  obtain ⟨S, hS, hfs⟩ := hs
  obtain ⟨y₀⟩ := C.nonempty
  let : LocallyCompactSpace Y :=
    (C.chartHomeomorph P.leviTopological y₀).symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨du, hdu, dk, hdk, he⟩ := (iwasawaMeasure P.toIwasawaChart dg dm).1.1
  obtain ⟨T, U₀, hT, hU, hb⟩ := P.compact_bounds hS
  have hK : IsCompact (U₀ ×ˢ (Set.univ : Set P.K)) := hU.prod isCompact_univ
  let F := fun y (q : P.U × P.K) =>
    (ω q.2.val : ℂ) * f (A.act q.2.val (B₁.right (A.j y) (A.σ q.1)))
  have hF : Continuous (Function.uncurry F) := by
    have hχ : Continuous (fun g => (ω g : ℂ)) := Units.continuous_val.comp hω
    exact (hχ.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
      (hf.comp A.continuous_argument)
  have hmem : ∀ y q, F y q ≠ 0 → A.πY y ∈ T ∧ q.1 ∈ U₀ := by
    intro y q h
    apply hb _ q.1 q.2
    rw [← A.project_argument]
    exact hfs _ (right_ne_zero_of_mul h)
  have hoff : ∀ y q, q ∉ U₀ ×ˢ (Set.univ : Set P.K) → F y q = 0 := by
    intro y q h
    exact by_contra fun h' => h ⟨(hmem y q h').2, Set.mem_univ _⟩
  unfold AuxiliaryChart.constantTerm
  rw [he]
  refine ⟨fun y => ?_, ?_, ?_⟩
  · exact (hF.comp (continuous_const (y := y) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (hoff y))
  · have hroot : Continuous (fun y => (NNReal.sqrt (P.modulus y) : ℂ)) := by
      have hc : Continuous P.modulus :=
        (modulusStatement P).1.subtype_mk (fun y => (P.modulus y).property)
      fun_prop
    exact (hroot.comp A.continuousY).mul (continuousOn_univ.mp
      (continuousOn_integral_of_compact_support (f := F) (μ := du.prod dk) hK
        hF.continuousOn (fun y q _ => hoff y q)))
  · obtain ⟨Ω, hΩ, hΩT⟩ := compact_lifts A.openY A.surjectiveY hT
    refine ⟨Ω, hΩ, fun y hy => ?_⟩
    have ht : A.πY y ∈ T := by
      by_contra h
      have hz : F y = 0 := by
        funext q
        exact by_contra fun h' => h (hmem y q h').1
      apply hy
      change _ * (∫ q, F y q ∂du.prod dk) = 0
      simp [hz]
    obtain ⟨y', hy', he'⟩ := hΩT ht
    obtain ⟨a, ha⟩ := (A.fiberY y y').mp he'.symm
    exact ⟨a, ha.symm ▸ hy'⟩

open scoped CategoryTheory.MonObj

/-- For compatible charts and trivial ambient weight the two auxiliary integrals agree. -/
theorem auxiliaryComparison : AuxiliaryComparisonStatement.{u} := by
  intro F _ _ _ _ H J M N _ _ _ _ _ _ _ _ θ φ σ ψ E B L S Z _ P A h du hdu dk hdk
    hD hπ hj hY hσ dg _ dm _ hi f y
  have he := (iwasawaMeasure P.toIwasawaChart dg dm).2.1 (du.prod dk)
    ⟨du, hdu, dk, hdk, rfl⟩ hi
  have hact (g : rationalPoints H) (x : rationalPoints J) :
      A.act g x = S.action.act g x := by
    obtain ⟨g, rfl⟩ := A.surjective g
    rw [A.act_lift, hπ, S.action.lifted]
  -- Generalize the radical map so its domain varies with the downstairs chart.
  suffices ∀ (D : ParabolicChart (rationalTwist θ) (rationalTwist σ)),
      P.parabolicChart h du dk = D → ∀ ρ : D.U → rationalPoints J,
      (∀ (u : P.U) (hu : u.val ∈ D.U), A.σ u = ρ ⟨u.val, hu⟩) →
      A.constantTerm dg dm 1 f.val y = (D.root (B.project y) : ℂ) *
        ∫ z : D.U × D.K, f.val (S.action.act z.2.val
          ((rationalTwist φ).right (L.up.chart.j y) (ρ z.1))) ∂D.du.prod D.dk from
    this _ hD (fun u => (L.radical u).val) hσ
  rintro _ rfl ρ hρ
  have hρ' : (fun u => A.σ u) = ρ := funext fun u => hρ u u.property
  unfold AuxiliaryChart.constantTerm
  rw [← he, hY, hj]
  simp only [hact, ← hρ', MonoidHom.one_apply, Units.val_one, one_mul]
  rfl

/-- Central equivariance, support and comparison for the normalized auxiliary constant term. -/
theorem auxiliaryStatement : AuxiliaryStatement.{u,v,w,z} :=
  ⟨auxiliaryCentral, auxiliaryCompact, auxiliaryComparison⟩

end Langlands.TraceFormula.Local.ConstantTerm
