import Langlands.Stabilization.TwistedElliptic.InnerVolume
import Langlands.Analysis.Local.QuotientConjugateProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Orbitwise Tamagawa volumes on the special space for a fixed inner model -/

open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration Langlands.Analysis

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace Enlargement.Inner

variable (Y : P.Inner D)

/-- Conjugation `k ↦ h⁻¹ k h` from the stabilizer of `x` onto that of `x'`, when `x'` lies in the
coset of `x ψ₁(h)`. -/
noncomputable def conjStabilizer [IsAffine Y.B.X.left] {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) :
    Y.stabilizer x ≃ₜ* Y.stabilizer x' where
  toFun k := ⟨h⁻¹ * k * h, (Y.mem_stabilizer_of_mk_eq hx _).mpr (by simp [mul_assoc])⟩
  invFun k := ⟨h * k * h⁻¹, (Y.mem_stabilizer_of_mk_eq hx k).mp k.2⟩
  left_inv k := Subtype.ext (by simp [mul_assoc])
  right_inv k := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem conjStabilizer_apply [IsAffine Y.B.X.left] {x x' : WidePoints P.H}
    {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) (k : Y.stabilizer x) :
    (Y.conjStabilizer hx k).val = h⁻¹ * k.val * h :=
  rfl

variable {Y} in
/-- Change of representative: the orbit data at `x` give the orbit data at a point `x'` of the
coset of `x ψ₁(h)`, provided the stabilizer of `x'` is closed and the transport condition is
carried along by the conjugation `k ↦ h⁻¹ k h`. -/
theorem MeasuredOrbit.of_mk_eq {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h))
    (hc : IsClosed (Y.stabilizer x' : Set (AdelicGroupPoints F Y.B)))
    (hcov : ∀ (m : Measure (Y.stabilizer x)) (e : Y.stabilizer x ≃ₜ* Y.stabilizer x'),
      (∀ a, (e a).val = h⁻¹ * a.val * h) → Y.IsTransport x m → Y.IsTransport x' (m.map e))
    {dx : P.Volume D} {db : AdelicMeasure Y.B} (hdb : db.IsMulLeftInvariant)
    (hm : Y.MeasuredOrbit dx db x) : Y.MeasuredOrbit dx db x' := by
  let := dx.topology
  let := Y.reductive.isAffineHom
  let : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : Smooth Y.B.X.hom := Y.reductive.smooth
  have : LocallyOfFiniteType Y.B.X.hom := inferInstance
  let : ∀ z : WidePoints P.H, MeasurableSpace (Y.Orbit z) := fun _ => borel _
  have : ∀ z : WidePoints P.H, BorelSpace (Y.Orbit z) := fun _ => ⟨rfl⟩
  obtain ⟨m, ν, e, hinv, hmt, he, hge, hν, hνdx⟩ := hm
  let c := Y.conjStabilizer hx
  have hmt' := hcov m c (Y.conjStabilizer_apply hx) hmt
  have : (m.map c).IsHaarMeasure := hmt'.1
  have : (m.map c).IsMulRightInvariant := hmt'.2.1
  obtain ⟨q, hq, hν', -⟩ := conjugateMeasure (AdelicGroupPoints F Y.B) (Y.stabilizer x)
    (Y.stabilizer x') hc h⁻¹ c (fun a => by rw [inv_inv]; rfl) db m (m.map c)
    ⟨(map_continuous c).measurable, rfl⟩ ν hν
  have hqs : ∀ g, q.symm (Y.orbitMap x' g) = Y.orbitMap x (h * g) := fun g => by
    rw [Homeomorph.symm_apply_eq]
    simp only [orbitMap, hq, inv_mul_cancel_left]
  unfold MeasuredOrbit
  refine ⟨m.map c, ν.map q, e ∘ q.symm, inferInstance, hmt', he.comp q.symm.isOpenEmbedding,
    fun g => ?_, hν', fun s hs => ?_⟩
  · rw [Function.comp_apply, hqs, hge, Y.mk_acts_of_mk_eq hx g]
  · rw [Measure.map_apply q.measurable hs, hνdx _ (q.measurable hs), Set.image_comp,
      q.image_symm]

/-- Existence for a fixed inner model: a volume satisfying `Measures` exists, given a countable
set of admissible representatives meeting every orbit, a Tamagawa measure on the adelic points
of the inner group which is also right invariant, closed stabilizers, a transported measure at
each representative, and the covariance of the transport condition under a change of
representative. -/
theorem exists_measures
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {T : Set (WidePoints P.H)} (hT : T.Countable) (hTa : ∀ x ∈ T, P.Admissible D x)
    (hTc : ∀ a : P.Space D, ∃ x ∈ T, ∃ g, a.val = Quotient.mk _ (Y.acts x g))
    {db : AdelicMeasure Y.B} (hdb : IsConnectedTamagawa db) (hu : db.IsMulRightInvariant)
    (hc : ∀ x : WidePoints P.H, P.Admissible D x →
      IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    (htr : ∀ x ∈ T, ∃ m : Measure (Y.stabilizer x), Y.IsTransport x m)
    (hcov : ∀ (x x' : WidePoints P.H) (h : AdelicGroupPoints F Y.B), P.Admissible D x →
      (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) = Quotient.mk _ (Y.acts x h) →
      ∀ (m : Measure (Y.stabilizer x)) (e : Y.stabilizer x ≃ₜ* Y.stabilizer x'),
        (∀ a, (e a).val = h⁻¹ * a.val * h) → Y.IsTransport x m → Y.IsTransport x' (m.map e)) :
    ∃ dx : P.Volume D, Y.Measures dx := by
  let := Y.reductive.isAffineHom
  let : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : Smooth Y.B.X.hom := Y.reductive.smooth
  have : LocallyOfFiniteType Y.B.X.hom := inferInstance
  let : ∀ z : WidePoints P.H, MeasurableSpace (Y.Orbit z) := fun _ => borel _
  have : ∀ z : WidePoints P.H, BorelSpace (Y.Orbit z) := fun _ => ⟨rfl⟩
  have hHaar : db.IsHaarMeasure := by
    obtain ⟨_, _, ⟨h, -⟩, -⟩ := hdb
    exact h
  have : db.Regular := inferInstance
  have key : ∀ x ∈ T, ∃ (m : Measure (Y.stabilizer x)) (ν : Measure (Y.Orbit x)),
      Y.IsTransport x m ∧ ∃ _ : m.IsMulRightInvariant, IsCompatible (Y.stabilizer x) db m ν := by
    intro x hx
    obtain ⟨m, hm⟩ := htr x hx
    have : m.IsHaarMeasure := hm.1
    have : m.IsMulRightInvariant := hm.2.1
    have : LocallyCompactSpace (Y.stabilizer x) := (hc x (hTa x hx)).locallyCompactSpace
    have : TopologicalSpace.PseudoMetrizableSpace (AdelicGroupPoints F Y.B) := inferInstance
    have : TopologicalSpace.PseudoMetrizableSpace (Y.stabilizer x) :=
      IsInducing.subtypeVal.pseudoMetrizableSpace
    have : SecondCountableTopology (Y.stabilizer x) :=
      TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F Y.B) Subtype.val
    have : SigmaCompactSpace (Y.stabilizer x) := inferInstance
    have : IsLocallyFiniteMeasure m := inferInstance
    have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
    obtain ⟨ν, hν⟩ := compatibleMeasureExists (Y.stabilizer x) (hc x (hTa x hx)) db m
    exact ⟨m, ν, hm, inferInstance, hν⟩
  choose m ν hmt hinv hν using key
  have : Countable T := hT.to_subtype
  have : Countable (Y.orbitSets hD T hTa) := (Set.countable_range _).to_subtype
  let r := fun S : Y.orbitSets hD T hTa => Y.orbitRep hD S
  let t : TopologicalSpace (P.Space D) := Y.orbitTopology hD
  let : MeasurableSpace (P.Space D) := borel (P.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  let e := fun S : Y.orbitSets hD T hTa => Y.orbitSpace hD (hTa _ (r S).2)
  let νS := fun S : Y.orbitSets hD T hTa => ν (r S).1 (r S).2
  let dx : P.Volume D := ⟨t, glueMeasure e νS⟩
  have hpart : IsOpenPartition e :=
    Y.isOpenPartition_orbitSpace hD hTc t fun x hx => Y.isOpenEmbedding_orbitSpace hD hx
  have hrep : ∀ S, Y.MeasuredOrbit dx db (r S).1 := by
    intro S
    unfold MeasuredOrbit
    exact ⟨m _ (r S).2, νS S, e S, hinv _ (r S).2, hmt _ (r S).2,
      Y.isOpenEmbedding_orbitSpace hD _, fun g => rfl, hν _ (r S).2,
      fun s hs => (hpart.glueMeasure_image νS S hs).symm⟩
  have hrepr : ∀ x', P.Admissible D x' → ∃ (S : Y.orbitSets hD T hTa) (k : AdelicGroupPoints F Y.B),
      (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) = Quotient.mk _ (Y.acts (r S).1 k) := by
    intro x' hx'
    obtain ⟨a, ha⟩ := (hD x').mp hx'
    obtain ⟨x₁, hx₁, g, hg⟩ := hTc a
    let S : Y.orbitSets hD T hTa := ⟨_, ⟨x₁, hx₁⟩, rfl⟩
    have hmem : a ∈ Set.range (Y.orbitSpace hD (hTa _ (r S).2)) := by
      rw [Y.range_orbitRep hD S]
      exact ⟨Y.orbitMap x₁ g, Subtype.ext (by rw [orbitSpace_orbitMap, hg])⟩
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨k, rfl⟩ := Quotient.exists_rep b
    exact ⟨S, k, ha.trans (congrArg Subtype.val hb).symm⟩
  refine ⟨dx, ?_⟩
  unfold Measures
  refine ⟨⟨T, hT, hTa, hTc⟩, db, hdb, fun x' hx' => ?_⟩
  obtain ⟨S, k, hk⟩ := hrepr x' hx'
  exact (hrep S).of_mk_eq hk (hc x' hx') (hcov _ _ k (hTa _ (r S).2) hk)
    hHaar.toIsMulLeftInvariant

/-- Uniqueness for a fixed inner model: two volumes satisfying `Measures` coincide, given
closed stabilizers and the uniqueness of the transported measures and of the Tamagawa measure
on the adelic points of the inner group. -/
theorem eq_of_measures
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    (hc : ∀ x : WidePoints P.H, P.Admissible D x →
      IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    (htu : ∀ x : WidePoints P.H, P.Admissible D x → ∀ m m' : Measure (Y.stabilizer x),
      Y.IsTransport x m → Y.IsTransport x m' → m = m')
    (hdbu : ∀ db db' : AdelicMeasure Y.B, IsConnectedTamagawa db → IsConnectedTamagawa db' →
      db = db')
    {dx dx' : P.Volume D} (h : Y.Measures dx) (h' : Y.Measures dx') : dx = dx' := by
  have htop : dx.topology = dx'.topology :=
    (Y.topology_eq_of_measures hD h).trans (Y.topology_eq_of_measures hD h').symm
  obtain ⟨⟨T, hT, hTa, hTc⟩, db, hdb, hm⟩ := h
  obtain ⟨-, db', hdb', hm'⟩ := h'
  obtain rfl := hdbu db db' hdb hdb'
  obtain ⟨t, vol⟩ := dx
  obtain ⟨t', vol'⟩ := dx'
  dsimp only at htop
  subst htop
  let := t
  let := Y.reductive.isAffineHom
  let : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : Smooth Y.B.X.hom := Y.reductive.smooth
  have : LocallyOfFiniteType Y.B.X.hom := inferInstance
  let : MeasurableSpace (P.Space D) := borel (P.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  let : ∀ z : WidePoints P.H, MeasurableSpace (Y.Orbit z) := fun _ => borel _
  have : ∀ z : WidePoints P.H, BorelSpace (Y.Orbit z) := fun _ => ⟨rfl⟩
  have key : ∀ (x : WidePoints P.H) (hx : P.Admissible D x), ∃ ν : Measure (Y.Orbit x),
      IsOpenEmbedding (Y.orbitSpace hD hx) ∧
      (∀ s, MeasurableSet s → ν s = vol (Y.orbitSpace hD hx '' s)) ∧
      ∀ s, MeasurableSet s → ν s = vol' (Y.orbitSpace hD hx '' s) := by
    intro x hx
    obtain ⟨m, ν, e, hinv, hmt, he, hge, hν, hνμ⟩ := hm x hx
    obtain ⟨m', ν', e', hinv', hmt', -, hge', hν', hνμ'⟩ := hm' x hx
    rw [Y.eq_orbitSpace hD hx e hge] at he hνμ
    rw [Y.eq_orbitSpace hD hx e' hge'] at hνμ'
    obtain rfl := htu x hx m m' hmt hmt'
    have : m.IsHaarMeasure := hmt.1
    obtain rfl := hν.unique (hc x hx) hν'
    exact ⟨ν, he, hνμ, hνμ'⟩
  have : Countable T := hT.to_subtype
  have : Countable (Y.orbitSets hD T hTa) := (Set.countable_range _).to_subtype
  let r := fun S : Y.orbitSets hD T hTa => Y.orbitRep hD S
  have hpart := Y.isOpenPartition_orbitSpace hD (hT := hTa) hTc t
    fun x hx => (key x hx).choose_spec.1
  let νS := fun S : Y.orbitSets hD T hTa => (key _ (hTa _ (r S).2)).choose
  have hμ : vol = glueMeasure _ νS :=
    hpart.eq_glueMeasure fun S s hs => ((key _ (hTa _ (r S).2)).choose_spec.2.1 s hs).symm
  have hμ' : vol' = glueMeasure _ νS :=
    hpart.eq_glueMeasure fun S s hs => ((key _ (hTa _ (r S).2)).choose_spec.2.2 s hs).symm
  rw [hμ.trans hμ'.symm]

end Enlargement.Inner

end Langlands.Stabilization.TwistedElliptic
