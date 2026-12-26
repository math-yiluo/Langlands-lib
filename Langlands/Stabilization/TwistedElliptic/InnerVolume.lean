import Langlands.Stabilization.TwistedElliptic.InnerOrbit
import Langlands.Analysis.OpenPartitionMeasure
import Langlands.Analysis.Local.QuotientMass
import Langlands.Group.LeftQuotient
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral
import Langlands.Global.AdelicGroupPolish

/-! # Regularity of a Tamagawa volume on the special space -/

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

/-- The orbits of the representatives in `T`, as sets of points of the special space. -/
def orbitSets
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    (T : Set (WidePoints P.H)) (hT : ∀ x ∈ T, P.Admissible D x) :
    Set (Set (P.Space D)) :=
  Set.range fun x : T => Set.range (Y.orbitSpace hD (hT x.1 x.2))

/-- A representative in `T` of an orbit of `orbitSets`. -/
noncomputable def orbitRep
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {T : Set (WidePoints P.H)} {hT : ∀ x ∈ T, P.Admissible D x}
    (S : Y.orbitSets hD T hT) : T :=
  S.2.choose

theorem range_orbitRep
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {T : Set (WidePoints P.H)} {hT : ∀ x ∈ T, P.Admissible D x}
    (S : Y.orbitSets hD T hT) :
    Set.range (Y.orbitSpace hD (hT _ (Y.orbitRep hD S).2)) = S.1 :=
  S.2.choose_spec

/-- Orbit maps at one representative of each orbit through `T` partition the special space,
for every topology making the orbit maps open embeddings. -/
theorem isOpenPartition_orbitSpace
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {T : Set (WidePoints P.H)} {hT : ∀ x ∈ T, P.Admissible D x}
    (hTc : ∀ a : P.Space D, ∃ x ∈ T, ∃ g, a.val = Quotient.mk _ (Y.acts x g))
    (t : TopologicalSpace (P.Space D))
    (ht : ∀ (x : WidePoints P.H) (hx : P.Admissible D x),
      @IsOpenEmbedding _ _ _ t (Y.orbitSpace hD hx)) :
    @IsOpenPartition _ _ (fun S : Y.orbitSets hD T hT => Y.Orbit (Y.orbitRep hD S).1) t _
      (fun S => Y.orbitSpace hD (hT _ (Y.orbitRep hD S).2)) := by
  refine ⟨fun S => ht _ _, fun S S' hSS' => ?_, fun a => ?_⟩
  · refine Set.disjoint_iff_inter_eq_empty.mpr ?_
    by_contra hne
    obtain ⟨a, ha, ha'⟩ := Set.nonempty_iff_ne_empty.mpr hne
    apply hSS'
    apply Subtype.ext
    rw [← Y.range_orbitRep hD S, ← Y.range_orbitRep hD S']
    exact (range_orbitSpace_eq_of_mem hD _ _ ha' ha)
  · obtain ⟨x, hxT, g, hg⟩ := hTc a
    let S : Y.orbitSets hD T hT := ⟨_, ⟨x, hxT⟩, rfl⟩
    refine ⟨S, ?_⟩
    rw [Y.range_orbitRep hD S]
    exact ⟨Y.orbitMap x g, Subtype.ext (by rw [orbitSpace_orbitMap, hg])⟩

/-- A Tamagawa volume is regular: the special space is Hausdorff, locally compact and second
countable, and its measure is regular, finite on compacts and positive on open sets. The
stabilizers of admissible points are assumed closed. -/
theorem regular_of_measures
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    (hc : ∀ x : WidePoints P.H, P.Admissible D x →
      IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    {dx : P.Volume D} (h : Y.Measures dx) : dx.Regular := by
  obtain ⟨⟨T, hT, hTa, hTc⟩, db, -, hm⟩ := h
  let := dx.topology
  let := Y.reductive.isAffineHom
  let : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : Smooth Y.B.X.hom := Y.reductive.smooth
  have : LocallyOfFiniteType Y.B.X.hom := inferInstance
  let : MeasurableSpace (P.Space D) := borel (P.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  let : ∀ x : WidePoints P.H, MeasurableSpace (Y.Orbit x) := fun _ => borel _
  have : ∀ x : WidePoints P.H, BorelSpace (Y.Orbit x) := fun _ => ⟨rfl⟩
  have key : ∀ (x : WidePoints P.H) (hx : P.Admissible D x), ∃ dq : Measure (Y.Orbit x),
      IsOpenEmbedding (Y.orbitSpace hD hx) ∧ dq.Regular ∧ dq.IsOpenPosMeasure ∧
      ∀ s, MeasurableSet s → dq s = dx.measure (Y.orbitSpace hD hx '' s) := by
    intro x hx
    obtain ⟨m, dq, e, hinv, -, he, hge, hcomp, hdq⟩ := hm x hx
    rw [Y.eq_orbitSpace hD hx e hge] at he hdq
    exact ⟨dq, he, hcomp.regular, hcomp.isOpenPosMeasure, hdq⟩
  have : Countable T := hT.to_subtype
  have : Countable (Y.orbitSets hD T hTa) := (Set.countable_range _).to_subtype
  let r := fun S : Y.orbitSets hD T hTa => Y.orbitRep hD S
  let ν : ∀ S : Y.orbitSets hD T hTa, Measure (Y.Orbit (r S).1) :=
    fun S => (key _ (hTa _ (r S).2)).choose
  have hν : ∀ S, (ν S).Regular ∧ (ν S).IsOpenPosMeasure ∧
      ∀ s, MeasurableSet s → ν S s = dx.measure (Y.orbitSpace hD (hTa _ (r S).2) '' s) :=
    fun S => (key _ (hTa _ (r S).2)).choose_spec.2
  have hpart := Y.isOpenPartition_orbitSpace hD (hT := hTa) hTc dx.topology
    (fun x hx => (key x hx).choose_spec.1)
  have heq : dx.measure = glueMeasure _ ν :=
    hpart.eq_glueMeasure fun S s hs => ((hν S).2.2 s hs).symm
  have : ∀ S : Y.orbitSets hD T hTa, T2Space (Y.Orbit (r S).1) :=
    fun S => leftQuotient_t2Space _ (hc _ (hTa _ (r S).2))
  have : ∀ S : Y.orbitSets hD T hTa, LocallyCompactSpace (Y.Orbit (r S).1) :=
    fun S => leftQuotient_locallyCompactSpace _
  have : ∀ S : Y.orbitSets hD T hTa, SecondCountableTopology (Y.Orbit (r S).1) :=
    fun S => TraceFormula.leftQuotient_secondCountableTopology _
  have : ∀ S, (ν S).Regular := fun S => (hν S).1
  have : ∀ S, (ν S).IsOpenPosMeasure := fun S => (hν S).2.1
  have hreg : dx.measure.Regular := heq ▸ hpart.regular_glueMeasure
  refine ⟨hpart.t2Space, hpart.locallyCompactSpace, hpart.secondCountableTopology, hreg,
    inferInstance, heq ▸ hpart.isOpenPosMeasure_glueMeasure⟩

end Enlargement.Inner

end Langlands.Stabilization.TwistedElliptic
