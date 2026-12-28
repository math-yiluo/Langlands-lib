import Langlands.Stabilization.StandardModel.CentralClassWeights
import Langlands.Stabilization.StandardModel.TwoCosetImage
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.LocalAtTarget

/-! # Lifting connected components through finite central quotients -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.FiniteComponentLift

open Endoscopy.Parameter Coefficient CentralClassWeights SigmaRecursion

section Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

private theorem covers [PreconnectedSpace Y] (ho : IsOpenMap f) (hc : IsClosedMap f)
    {U} (hu : IsClopen U) (hne : Set.Nonempty U) : f '' U = Set.univ :=
  IsClopen.eq_univ ⟨hc _ hu.1,ho _ hu.2⟩ (hne.image _)

theorem lift [PreconnectedSpace Y] (ho : IsOpenMap f) (hc : IsClosedMap f)
    (x : X) (hf : Finite (f ⁻¹' {f x})) (y : Y) :
    ∃ t ∈ connectedComponent x, f t = y := by
  let I := (f ⁻¹' {f x} : Set X)
  let W := {U : Set X // IsClopen U ∧ x ∈ U}
  have sl (U V : W) (he : (Subtype.val : I → X) ⁻¹' U.val ⊆ Subtype.val ⁻¹' V.val) :
      U.val ⊆ V.val := by
    intro z hz
    by_contra hn
    have hm := covers ho hc (U.property.1.diff V.property.1) ⟨z,hz,hn⟩
    obtain ⟨u,hu,hu'⟩ := (show f x ∈ f '' (U.val \ V.val) by rw [hm]; trivial)
    exact hu.2 (he (a := (⟨u,hu'⟩ : I)) hu.1)
  let _ : Finite W := Finite.of_injective (fun U : W => (Subtype.val : I → X) ⁻¹' U.val)
    fun U V he => Subtype.ext (Set.Subset.antisymm (sl U V he.le) (sl V U he.ge))
  let P := ⋂ U : W, U.val
  have hp : IsClopen P := isClopen_iInter_of_finite (fun U : W => U.property.1)
  have hx : x ∈ P := Set.mem_iInter.mpr (fun U : W => U.property.2)
  have hmin (U : Set X) (hu : IsClopen U) (hx' : x ∈ U) : P ⊆ U :=
    Set.iInter_subset (fun V : W => V.val) ⟨U,hu,hx'⟩
  have hconn : IsPreconnected P := by
    apply isPreconnected_iff_preconnectedSpace.mpr
    apply preconnectedSpace_iff_clopen.mpr
    intro U hu
    have hv : IsClopen (Subtype.val '' U : Set X) :=
      ⟨hp.1.isClosedMap_subtype_val _ hu.1,hp.2.isOpenMap_subtype_val _ hu.2⟩
    by_cases h : x ∈ Subtype.val '' U
    · right
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨w,hw,he⟩ := hmin _ hv h z.property
      exact (Subtype.ext he : w = z) ▸ hw
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun z hz => hmin _ hv.compl h z.property ⟨z,hz,rfl⟩
  obtain ⟨z,hz,he⟩ := (show y ∈ f '' P by rw [covers ho hc hp ⟨x,hx⟩]; trivial)
  exact ⟨z,hconn.subset_connectedComponent hx hz,he⟩

end Topology

section Group

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] {q : G →* H}

theorem closed_map (hs : Function.Surjective q) (ht : Continuous q) (ho : IsOpenMap q)
    [Finite q.ker] : IsClosedMap q := by
  intro S hS
  have he : q ⁻¹' (q '' S) = ⋃ z : q.ker, (fun x => x * z.val) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      have hz : x⁻¹ * y ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
      exact Set.mem_iUnion.mpr ⟨⟨_,hz⟩,show x * (x⁻¹ * y) ∈ S by simpa using hy⟩
    · intro h
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
      exact ⟨x * z.val,hz,by rw [map_mul,MonoidHom.mem_ker.mp z.property,mul_one]⟩
  apply (ho.isQuotientMap ht hs).isCoinducing.isClosed_preimage.mp
  rw [he]
  exact isClosed_iUnion_of_finite fun _ => hS.preimage (continuous_id.mul continuous_const)

theorem lift_subgroup (hs : Function.Surjective q) (ht : Continuous q) (ho : IsOpenMap q)
    [Finite q.ker] (K : Subgroup H) [PreconnectedSpace K] (y : K) :
    ∃ x ∈ connectedComponent (1 : K.comap q), q x.val = y.val := by
  let f : K.comap q →* K := (q.comp (K.comap q).subtype).codRestrict K fun x => x.property
  have hf : Finite (f ⁻¹' {f 1}) := by
    let g (z : f ⁻¹' {f 1}) : q.ker :=
      ⟨z.val.val,MonoidHom.mem_ker.mpr (congrArg (fun k : K => k.val)
        ((show f z.val = f 1 from z.property).trans (map_one f)))⟩
    exact Finite.of_injective g fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun u : q.ker => u.val) h))
  have hfo : IsOpenMap f := ho.restrictPreimage (K : Set H)
  have hfc : IsClosedMap f := (closed_map hs ht ho).restrictPreimage (K : Set H)
  obtain ⟨x,hx,he⟩ := lift hfo hfc 1 hf y
  exact ⟨x,hx,congrArg (fun k : K => k.val) he⟩

end Group

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}

theorem closed (ha : Algebraic A) : IsClosed (A : Set (ComplexGL n)) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply ha
  intro p hp
  have hc : Continuous fun y : ComplexGL n =>
      MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p :=
    (MvPolynomial.continuous_eval p).comp (show Continuous
      (fun (y : ComplexGL n) (ij : Fin n × Fin n) => y.val ij.1 ij.2) from
        continuous_pi fun ij => Units.continuous_val.matrix_elem ij.1 ij.2)
  exact closure_minimal (t := {y : ComplexGL n |
    MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0})
    (fun y hy => hp y hy) (isClosed_eq hc continuous_const) hx

theorem continuous {q : A →* B} (hq : CentralQuotient q) : Continuous q := by
  have hv : Continuous (fun x => (q x).val.val) :=
    continuous_matrix fun i j => (hq.2.2 i j).continuous
  have ht : Continuous (fun x => (q x).val) := by
    refine Units.continuous_iff.mpr ⟨hv, ?_⟩
    simp_rw [← Subgroup.coe_inv, ← map_inv]
    exact hv.comp continuous_inv
  exact ht.subtype_mk _

private instance gl_compact (k : ℕ) : LocallyCompactSpace (ComplexGL k) := by
  let _ : LocallyCompactSpace (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → ℂ))
  exact inferInstanceAs (LocallyCompactSpace (Matrix (Fin k) (Fin k) ℂ)ˣ)

private instance gl_countable (k : ℕ) : SecondCountableTopology (ComplexGL k) := by
  let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem open_map (ha : Algebraic A) (hb : Algebraic B) {q : A →* B}
    (hq : CentralQuotient q) : IsOpenMap q := by
  let _ : LocallyCompactSpace A := (closed ha).locallyCompactSpace
  let _ : LocallyCompactSpace B := (closed hb).locallyCompactSpace
  let _ : SecondCountableTopology A :=
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ A)).secondCountableTopology
  exact q.isOpenMap_of_sigmaCompact hq.1 (continuous hq)

private theorem preconnected (s : A) : PreconnectedSpace (L s) := by
  let T := Subgroup.connectedComponentOfOne (cent A s.val)
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_connectedComponent (x := (1 : cent A s.val)))
  let f : T → L s := fun x =>
    ⟨⟨x.val.val,le_cent s x.val.property⟩,⟨x.val,x.property,rfl⟩⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a,ha,he⟩ := y.property
    exact ⟨⟨a,ha⟩,Subtype.ext (Subtype.ext he)⟩
  rw [preconnectedSpace_iff_univ,← Set.range_eq_univ.mpr hs]
  exact isPreconnected_range hf

variable {q : A →* B}

private theorem image_le (hb : Eligible B) (hq : CentralQuotient q) (s : A) :
    (L s).map q ≤ L (q s) := by
  let i := Subgroup.inclusion (le_cent s)
  let f : cent A s.val → cent B (q s).val := fun x => ⟨(q (i x)).val,by
    refine ⟨by rw [hb.2.1]; exact (q (i x)).property,?_⟩
    have he : i x * s = s * i x :=
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property.2)
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (show q (i x) * q s = q s * q (i x) by rw [← map_mul,he,map_mul])⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hf : Continuous f :=
    (continuous_subtype_val.comp ((continuous hq).comp hi)).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,he⟩ := hx
  have he' : i a = x := Subtype.ext he
  have hm : f a ∈ connectedComponent (f 1) := hf.mapsTo_connectedComponent 1 ha
  rw [h1] at hm
  exact ⟨f a,hm,congrArg (fun u => (q u).val) he'⟩

private theorem lift_commutes [Finite q.ker] (s : A)
    (x : (L (q s)).comap q) (hx : x ∈ connectedComponent 1) :
    x.val * s = s * x.val := by
  let K := (L (q s)).comap q
  let f (a : K) : q.ker := ⟨a.val * s * (s * a.val)⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one]
    exact Subgroup.mem_centralizer_singleton_iff.mp (L_le (q s) a.property)⟩
  have hf : Continuous f := ((continuous_subtype_val.mul continuous_const).mul
    (continuous_const.mul continuous_subtype_val).inv).subtype_mk _
  have he : f 1 = 1 := Subtype.ext (by simp [f])
  have hm : f x ∈ connectedComponent (f 1) := hf.mapsTo_connectedComponent 1 hx
  have ho : f x = 1 := by simpa [he] using hm
  exact mul_inv_eq_one.mp (congrArg (fun z : q.ker => z.val) ho)

theorem image (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q) (s : A) :
    (L s).map q = L (q s) := by
  refine le_antisymm (image_le hb hq s) ?_
  let _ := ker_finite ha hq
  let _ := preconnected (q s)
  let K := (L (q s)).comap q
  let T := Subgroup.connectedComponentOfOne K
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_connectedComponent (x := (1 : K)))
  let f : T → cent A s.val := fun x => ⟨x.val.val.val, by
    refine ⟨by rw [ha.2.1]; exact x.val.val.property,?_⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (lift_commutes s x.val x.property))⟩
  have hf : Continuous f := (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  intro y hy
  obtain ⟨x,hx,he⟩ := lift_subgroup hq.1 (continuous hq)
    (open_map ha.1.1 hb.1.1 hq) (L (q s)) ⟨y,hy⟩
  let t : T := ⟨x,hx⟩
  have hm := hf.mapsTo_connectedComponent 1
    (show t ∈ connectedComponent (1 : T) by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  exact ⟨x.val,⟨f t,hm,rfl⟩,he⟩

end Langlands.Stabilization.StandardModel.FiniteComponentLift
