import Langlands.Stabilization.StandardModel.SigmaReductions
import Langlands.Stabilization.StandardModel.WeylIndependence
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Vanishing of the two expansions for connected groups with infinite centre -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.InfiniteCenter

open Endoscopy.Parameter Coefficient SigmaUnionReduction SigmaReductions

variable {n : ℕ} {G A B : Subgroup (ComplexGL n)}

theorem ratios {X Y : Type} [Infinite X] [Finite Y] (f : X → Y) (u : X → ComplexGL n)
    (hu : Function.Injective u) (h : ∀ x y, f x = f y → (u x)⁻¹ * u y ∈ A) : Infinite A := by
  obtain ⟨j,hj⟩ := Finite.exists_infinite_fiber f
  let I := (f ⁻¹' {j} : Set X)
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let g (a : I) : A := ⟨(u i.val)⁻¹ * u a.val, h _ _
    ((show f i.val = j from i.property).trans (show f a.val = j from a.property).symm)⟩
  exact Infinite.of_injective g fun _ _ he => Subtype.ext
    (hu (mul_left_cancel (congrArg (fun x : A => x.val) he)))

private theorem neutral_infinite (ht : TorusConjugacy)
    (he : ∀ H : Subgroup (ComplexGL n), Reductive H → Nonempty (WeylFibre H H))
    (hr : Reductive G) [Infinite G] : Infinite (neutral G) := by
  obtain ⟨D⟩ := he G hr
  let _ := D.finite
  choose f hf using fun x : G => hits ht hr D x.property
  refine ratios f Subtype.val Subtype.val_injective ?_
  intro x y h
  have hc : Component G x.val = Component G y.val := by rw [← hf,← hf y,h]
  have hm := same.mp hc.symm
  simpa [mul_assoc] using WeylIndependence.conj_mem (G.inv_mem x.property) hm

private def center (G : Subgroup (ComplexGL n)) := G ⊓ Subgroup.centralizer (G : Set _)

private theorem center_infinite [Infinite (Subgroup.center G)] : Infinite (center G) := by
  let f (x : Subgroup.center G) : center G := ⟨x.val.val, x.val.property,
    Subgroup.mem_centralizer_iff.mpr (fun y hy =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp x.property ⟨y,hy⟩))⟩
  exact Infinite.of_injective f fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : center G => x.val) h))

private theorem center_reductive (hr : Reductive G) : Reductive (center G) := by
  constructor
  · intro x hx
    refine ⟨hr.1 x (fun p hp => hx p fun z hz => hp z hz.1),Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    exact ParameterImage.algebraic_commutes _ _ _ hx fun z hz =>
      Subgroup.mem_centralizer_iff.mp hz.2 y hy
  · intro U hu ha hc _ hp
    refine hr.2 U (hu.trans inf_le_left) ha hc ?_ hp
    intro g hg u h
    rw [Subgroup.mem_centralizer_iff.mp (hu h).2 g hg,mul_inv_cancel_right]
    exact h

theorem neutral_mono (h : A ≤ B) : neutral A ≤ neutral B := by
  rintro _ ⟨x,hx,rfl⟩
  have hc : Continuous (Subgroup.inclusion h) := continuous_subtype_val.subtype_mk _
  have hm := hc.mapsTo_connectedComponent 1 hx
  rw [map_one] at hm
  exact ⟨_,hm,rfl⟩

theorem not_elliptic (ht : TorusConjugacy)
    (he : ∀ H : Subgroup (ComplexGL n), Reductive H → Nonempty (WeylFibre H H))
    (hr : Reductive G) (hc : neutral G = G) [Infinite (Subgroup.center G)]
    {x} (hx : x ∈ G) : ¬Elliptic G x := by
  let _ := center_infinite (G := G)
  let _ := neutral_infinite ht he (center_reductive hr)
  have h : center G ≤ cent G x := by
    rw [cent,hc]
    exact inf_le_inf_left _ (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hx))
  let C := neutral (cent G x)
  have hm (y : neutral (center G)) : (⟨y.val,neutral_mono h y.property⟩ : C) ∈ Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨z,t,_,rfl⟩
    obtain ⟨a,_,ha⟩ := y.property
    apply Subtype.ext
    have ht' : t.val ∈ G := by
      have hx' := t.property.1
      rwa [hc] at hx'
    have he' := Subgroup.mem_centralizer_iff.mp a.property.2 t.val ht'
    change a.val = y.val at ha
    rw [ha] at he'
    exact he'
  let f (y : neutral (center G)) : Subgroup.center C := ⟨_,hm y⟩
  have hi : Infinite (Subgroup.center C) := Infinite.of_injective f fun _ _ he' =>
    Subtype.ext (congrArg (fun z : Subgroup.center C => z.val.val) he')
  exact fun h' => hi.not_finite h'.2

private theorem fixed_power {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (z : Fin d → ℂˣ) (h : ∀ a, torusCharacter (M.mulVec a) z = 1) (i : Fin d) :
    z i ^ M.det.natAbs = 1 := by
  apply pow_natAbs_eq_one.mpr
  have he := h (M.adjugate.mulVec (Pi.single i 1))
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  unfold torusCharacter at he
  rw [Finset.prod_eq_single i] at he
  · apply Units.ext
    simpa using he
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem fixed_finite (D : WeylFibre G G) (w : D.W)
    (hd : (D.action w - 1).det ≠ 0) :
    Finite (D.base.T ⊓ Subgroup.centralizer {D.rep w} : Subgroup (ComplexGL n)) := by
  let T := D.base.T ⊓ Subgroup.centralizer {D.rep w}
  let d := (D.action w - 1).det.natAbs
  let _ : NeZero d := ⟨Int.natAbs_ne_zero.mpr hd⟩
  let z (x : T) := D.base.chart.coord.symm ⟨x.val,x.property.1⟩
  have hz (x : T) (a) : torusCharacter ((D.action w - 1).mulVec a) (z x) = 1 := by
    have hm : D.rep w * (D.base.chart.coord (z x)).val =
        (D.base.chart.coord (z x)).val * D.rep w := by
      simp only [z,MulEquiv.apply_symm_apply]
      exact (Subgroup.mem_centralizer_singleton_iff.mp x.property.2).symm
    have hp := D.induced w a (z x) (z x) hm
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_add_neg,WeylCoordinates.character_add,hp,
      ← WeylCoordinates.character_add,add_neg_cancel]
    simp [torusCharacter]
  let f (x : T) (i) : rootsOfUnity d ℂ :=
    ⟨z x i,(mem_rootsOfUnity _ _).mpr (fixed_power _ (hz x) i)⟩
  apply Finite.of_injective f
  intro x y he
  have he' : z x = z y := funext fun i => congrArg Subtype.val (congrFun he i)
  exact Subtype.ext (congrArg (fun t : D.base.T => t.val)
    (D.base.chart.coord.symm.injective he'))

theorem singular [Infinite (Subgroup.center G)] (D : WeylFibre G G) (w : D.W) :
    (D.action w - 1).det = 0 := by
  let _ := D.finite
  let _ := center_infinite (G := G)
  have hn (z : center G) : z.val ∈ Subgroup.normalizer (D.base.T : Set _) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro t
    constructor
    · intro ht
      have hg : t ∈ G := by obtain ⟨x,_,rfl⟩ := D.base.le ht; exact x.property
      rwa [← Subgroup.mem_centralizer_iff.mp z.property.2 t hg,mul_inv_cancel_right]
    · intro ht
      have hg : z.val * t * z.val⁻¹ ∈ G := by
        obtain ⟨x,_,he⟩ := D.base.le ht
        exact he ▸ x.property
      have ht' : t ∈ G := by
        simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem z.property.1) hg) z.property.1
      rwa [← Subgroup.mem_centralizer_iff.mp z.property.2 t ht',mul_inv_cancel_right] at ht
  choose f hf using fun z : center G => (D.complete z.val z.property.1 (hn z)).exists
  by_contra hd
  apply (ratios f Subtype.val Subtype.val_injective ?_).not_finite (fixed_finite D w hd)
  intro x y he
  have hx := hf x
  rw [he] at hx
  refine ⟨by simpa [mul_assoc] using D.base.T.mul_mem (D.base.T.inv_mem hx) (hf y),?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_iff.mp ((center G).mul_mem ((center G).inv_mem x.property)
      y.property).2 _ (D.mem w).1).symm

theorem vanish (ht : TorusConjugacy) (he : EnumerationInput) (hr : Reductive G)
    (hc : neutral G = G) [Infinite (Subgroup.center G)] (D : WeylFibre G G)
    {R} (hR : EllReps G G R) (σ : Sigma) : iWeight D = eWeight σ G R := by
  have hem : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs =>
    not_elliptic ht (fun H h => (he H h).1) hr hc (hR.1 s hs).1 (hR.1 s hs).2
  simp [iWeight,weylWeight,singular D,eWeight,hem]

end Langlands.Stabilization.StandardModel.InfiniteCenter
