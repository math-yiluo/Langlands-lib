import Langlands.Stabilization.StandardModel.ComponentSlice

/-! Finiteness of the elliptic classes in an arbitrary component. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ComponentTransversal

open Endoscopy.Parameter Coefficient SigmaRecursion TorsionCoset ComponentSlice
  LaurentImage ComponentCentralizer

variable {n d k : ℕ} {G T : Subgroup (ComplexGL n)} {s r : ComplexGL n}

theorem power_fibres (hk : 0 < k) {E : Set (Points d)}
    (hf : ((fun w => w^k) '' E).Finite) : E.Finite := by
  let _ : NeZero k := ⟨hk.ne'⟩
  apply Set.Finite.of_finite_fibers (fun w => w^k) hf
  rintro _ ⟨z,_,rfl⟩
  let A := E ∩ (fun w => w^k) ⁻¹' ({z^k} : Set (Points d))
  let f (w : A) (i) : rootsOfUnity k ℂ := ⟨w.val i / z i,by
    apply (mem_rootsOfUnity _ _).mpr
    have h : w.val^k = z^k := w.property.2
    rw [div_pow,show w.val i ^ k = z i ^ k from congrFun h i,div_self']⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f fun x y h => Subtype.ext (funext fun i =>
    div_left_inj.mp (congrArg Subtype.val (congrFun h i)))

theorem finite_of_center (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T)
    (hl : T ≤ neutral (cent G s)) (P : ComplexGL n → Prop)
    (C : ComplexGL n → Subgroup (ComplexGL n))
    (ht : ∀ t ∈ T, T ≤ C (s*t))
    (hc : ∀ y, C y ≤ Subgroup.centralizer {y})
    (hf : ∀ y, P y → Finite (EllipticLift.Z (C y))) :
    {x | x ∈ coset s T ∧ P x}.Finite := by
  obtain ⟨I,hI,key,hkey⟩ := EllipticTorus.patterns c
  let f (z) := (c.coord z).val
  let E := {z | P (s*f z)}
  have hi : Function.Injective f := fun _ _ h => c.coord.injective (Subtype.ext h)
  have hf : E.Finite := by
    apply Set.Finite.of_finite_fibers (fun z => key (z^k)) (Set.toFinite _)
    rintro _ ⟨z,hz,rfl⟩
    let Z := EllipticLift.Z (C (s*f z))
    have : Finite Z := hf _ hz
    apply power_fibres hk
    refine ((Set.toFinite (Z : Set _)).preimage hi.injOn).subset ?_
    rintro _ ⟨w,⟨_,hw⟩,rfl⟩
    have he : key (w^k) = key (z^k) := hw
    have hC : f (w^k) ∈ C (s*f z) := ht _ (c.coord z).property (c.coord (w^k)).property
    refine ⟨hC,Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    have hs : Commute s (f z) := (Subgroup.mem_centralizer_singleton_iff.mp
      (neutral_le_self _ (hl (c.coord z).property)).2).symm
    have hx' : Commute x (s*f z) := Subgroup.mem_centralizer_singleton_iff.mp (hc _ hx)
    have h := hx'.pow_right k
    rw [hs.mul_pow,hp,one_mul] at h
    apply Subgroup.mem_centralizer_singleton_iff.mp
    apply hkey (z^k) (w^k) he.symm
    rw [map_pow,Subgroup.coe_pow]
    exact Subgroup.mem_centralizer_singleton_iff.mpr h
  refine (hf.image (fun z => s*f z)).subset ?_
  rintro _ ⟨⟨t,ht,rfl⟩,he⟩
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
  have e : f z = t := congrArg Subtype.val hz
  exact ⟨z,show P (s*f z) by rwa [e],congrArg (s * ·) e⟩

theorem finite (ha : Algebraic G) (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T)
    (hl : T ≤ neutral (cent G s)) : {x | x ∈ coset s T ∧ Elliptic G x}.Finite := by
  refine finite_of_center hk hp c hl (Elliptic G) (cent G)
    (fun _ ht => (within c hl ht).trans (neutral_le_self _)) (fun _ => inf_le_right) ?_
  intro x hx
  let _ := hx.2
  exact EllipticLift.finite_Z EllipticTorus.weyl (algebraic ha _)

theorem torsion_of_elliptic (ha : Algebraic G) (hs : s ∈ G) (he : Elliptic G s) :
    IsOfFinOrder s := by
  obtain ⟨k,hk,hp⟩ := torsion ha hs he.2
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,Nat.pos_of_ne_zero (by exact_mod_cast hk),hp⟩

theorem reps (hr : Reductive G) (hg : r ∈ G) : ∃ R, EllReps G (Component G r) R := by
  have mem (x) (hx : x ∈ Component G r) : x ∈ G := by
    simpa using G.mul_mem (neutral_le_self G (show x*r⁻¹ ∈ neutral G from hx)) hg
  by_cases h : ∃ s ∈ Component G r, Elliptic G s
  · obtain ⟨s,hs,he⟩ := h
    have hsf := torsion_of_elliptic hr.1 (mem s hs) he
    obtain ⟨k,hk,hp⟩ := hsf.exists_pow_eq_one
    obtain ⟨Q⟩ := MaximalTorus.exists_based (neutral (cent G s))
    have hQ := Q.le.trans (neutral_le_self _)
    apply ConnectedTransversal.transversal (finite hr.1 hk hp Q.chart hQ)
    · rintro _ ⟨⟨t,ht,rfl⟩,he'⟩
      refine ⟨?_,he'⟩
      have hst := SigmaUnionReduction.right_mul (mem s hs) (neutral_le_self _ (hQ ht)).1
      exact SigmaUnionReduction.same.mp (hst.trans (SigmaUnionReduction.same.mpr hs))
    · intro x hx he'
      obtain ⟨P⟩ := MaximalTorus.exists_based (neutral (cent G x))
      have hx' : x ∈ Component G s := by rwa [SigmaUnionReduction.same.mpr hs]
      obtain ⟨a,ha,_,ht⟩ := overlap hr (mem x hx) (mem s hs) hx'
        (torsion_of_elliptic hr.1 (mem x hx) he') hsf P Q
      exact ⟨_,⟨ht,conjugate hr.1 (mem x hx) he' a ha⟩,a,ha,rfl⟩
  · exact ⟨∅,by simp,fun x hx he => False.elim (h ⟨x,hx,he⟩)⟩

theorem enumeration : SigmaReductions.EnumerationInput := fun _ hr =>
  ⟨MaximalTorus.exists_weyl hr,fun _ _ hg => reps hr hg⟩

theorem enumerations : SigmaEnumerations := by
  intro m H hr U hU
  obtain ⟨D⟩ := MaximalTorus.exists_weyl hr
  exact ⟨⟨SigmaReductions.restrictUnion hU D⟩,
    SigmaReductions.union_ell TorusTransport.conjugacy hr D hU (fun _ hg => reps hr hg)⟩

open SigmaMatrixReduction ConnectedTransversal

theorem finite_input : SigmaReductions.FiniteCenterInput (system connected) := by
  apply CentralQuotientReduction.finite_input
  exact EllipticLift.geometry enumeration (system connected)
    (fun ha hb _ hq => WeylQuotient.comparison TorusTransport.conjugacy
      (TorusImageProof.torus_image enumeration) ha hb hq _ _)
    (CentralizerReductive.centralizers enumeration)

theorem quotient : SigmaQuotient constants := SigmaReductions.quotient _ finite_input

theorem compare (hr : Reductive G) {S : Set (ComplexGL n)} (hS : ComponentUnion G S)
    (h : InnerComponent.Sample G S) (D : WeylFibre G S) {R} (hR : EllReps G S R) :
    iWeight D = eWeight constants G R := by
  obtain ⟨D',R',hR',he⟩ := h
  exact (WeylIndependence.independent TorusTransport.conjugacy hr hS D D').2.trans
    (he.trans (EllipticIndependence.independent support quotient hR' hR))

theorem connected_compare (hr : Reductive G) (hc : neutral G = G) (D : WeylFibre G G)
    {R} (hR : EllReps G G R) : iWeight D = eWeight constants G R :=
  compare hr (full_union G) (InnerComponent.connected_sample hr hc) D hR

end Langlands.Stabilization.StandardModel.ComponentTransversal
