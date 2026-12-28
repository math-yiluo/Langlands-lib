import Langlands.Stabilization.StandardModel.ComponentFamily

/-! Conjugating torsion elements of a component into a common torus translate. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ComponentSlice

open Endoscopy.Parameter Coefficient SigmaRecursion TorsionCoset EllipticIndependence
  ComponentCentralizer

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {s t r : ComplexGL n}

theorem torus_neutral (c : TorusChart T) {H : Subgroup (ComplexGL n)} (hl : T ≤ H) :
    T ≤ neutral H := by
  let f (z) : H := ⟨(c.coord z).val,hl (c.coord z).property⟩
  have hf : Continuous f := (TorusTransport.continuous c).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  intro x hx
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
  have h := hf.mapsTo_connectedComponent 1 (show z ∈ connectedComponent (1 : LaurentImage.Points c.rank)
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [h1] at h
  exact ⟨f z,h,congrArg Subtype.val hz⟩

theorem within (c : TorusChart T) (hl : T ≤ neutral (cent G s)) (ht : t ∈ T) :
    T ≤ neutral (cent G (s*t)) := by
  apply torus_neutral c
  intro y hy
  have h := neutral_le_self _ (hl hy)
  refine ⟨h.1,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  rw [← mul_assoc,Subgroup.mem_centralizer_singleton_iff.mp h.2,mul_assoc,
    WeylCoordinates.commutes c hy ht,mul_assoc]

theorem transport_torus {U : Subgroup (ComplexGL n)} (c : TorusChart T) (d : TorusChart U)
    (hl : T ≤ neutral (cent G s)) (hl' : U ≤ neutral (cent G r)) {u x}
    (ht : t ∈ T) (hu : u ∈ U) (hx : x ∈ neutral G) (he : x*(s*t)*x⁻¹ = r*u)
    (hm : neutral (cent G (s*t)) ≤ T) (hm' : neutral (cent G (r*u)) ≤ U) :
    SigmaUnionReduction.Carries T U x := by
  have h := carries_neutral (carries_cent hx (s*t))
  rwa [he,le_antisymm hm (within c hl ht),le_antisymm hm' (within d hl' hu)] at h

theorem overlap (hr : Reductive G) (hs : s ∈ G) (hr' : r ∈ G) (he : s ∈ Component G r)
    (hsf : IsOfFinOrder s) (hrf : IsOfFinOrder r)
    (P : BasedTorus (neutral (cent G s))) (Q : BasedTorus (neutral (cent G r))) :
    ∃ x ∈ neutral G, SigmaUnionReduction.Carries P.T Q.T x ∧ x*s*x⁻¹ ∈ coset r Q.T := by
  obtain ⟨k,hk,hp⟩ := hsf.exists_pow_eq_one
  obtain ⟨l,hl,hq⟩ := hrf.exists_pow_eq_one
  have hC := reductive hr hs (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0) hp
  have hD := reductive hr hr' (by exact_mod_cast hl.ne' : (l : ℂ) ≠ 0) hq
  have hP := P.le.trans (neutral_le_self _)
  have hQ := Q.le.trans (neutral_le_self _)
  obtain ⟨I,F,hF⟩ := ComponentFamily.family hr.1 hr' hs he hk hp P.chart hP
    (MaximalTorus.centralizer hC P.chart P.le P.maximal)
  obtain ⟨J,H,hH⟩ := ComponentFamily.family hr.1 hr' hr' (by simp [Component]) hl hq Q.chart hQ
    (MaximalTorus.centralizer hD Q.chart Q.le Q.maximal)
  obtain ⟨φ,ψ,h⟩ := F.common H (CentralQuotientReduction.neutral_idem G)
  obtain ⟨a,ha,t,ht,hm,ha'⟩ := hF φ
  obtain ⟨b,hb,u,hu,hm',hb'⟩ := hH ψ
  have e : a*(s*t)*a⁻¹ = b*(r*u)*b⁻¹ := by
    apply mul_left_cancel (a := r⁻¹)
    apply Units.ext
    ext i j
    exact (ha' (i,j)).symm.trans ((h (i,j)).trans (hb' (i,j)))
  let x := b⁻¹*a
  have hx := (neutral G).mul_mem ((neutral G).inv_mem hb) ha
  have ex : x*(s*t)*x⁻¹ = r*u := by
    calc
      _ = b⁻¹*(a*(s*t)*a⁻¹)*b := by unfold x; group
      _ = r*u := by rw [e]; group
  have hc := transport_torus P.chart Q.chart hP hQ ht hu hx ex hm hm'
  refine ⟨x,hx,hc,u*(x*t*x⁻¹)⁻¹,Q.T.mul_mem hu (Q.T.inv_mem ((hc t).mp ht)),?_⟩
  rw [← mul_assoc,← ex]
  group

theorem conjugate (ha : Algebraic G) (hs : s ∈ G) (he : Elliptic G s) (x) (hx : x ∈ neutral G) :
    Elliptic G (x*s*x⁻¹) := by
  have h := neutral_le_self _ hx
  apply (elliptic ha (G.mul_mem (G.mul_mem h hs) (G.inv_mem h))).mpr
  let _ := he.2
  exact Finite.of_equiv _ (Subgroup.centerCongr
    (transport (carries_neutral (carries_cent hx s)))).toEquiv

end Langlands.Stabilization.StandardModel.ComponentSlice
