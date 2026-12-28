import Langlands.Stabilization.TwistedElliptic.MarkedFrame
import Langlands.Stabilization.TwistedElliptic.MarkedReflection
import Langlands.GroupScheme.Reductive.DominantMultipleRootData

/-! # Fixed cocharacters and transport of the coroot lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}

theorem mem_span_iff (g : T.Geom) (v : X T.R.T) :
    v ∈ g.P.corootSpan ℤ ↔ ∃ z : X T.R.Tsc, z ≫ geomTorusMap T.R.r = v := by
  have h : T.choice.corootImage (AlgebraicClosure F) = g.P.corootSpan ℤ :=
    T.choice.corootImage_eq_corootSpan L.quasiSplit.isConnectedReductive g.isRootDatum
  rw [← h]
  constructor
  · rintro ⟨ν, rfl⟩
    refine ⟨ν ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.inv, ?_⟩
    change (ν ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.inv) ≫
      (CommGroupScheme.baseChange (toAlgebraicClosure F)).map (Additive.ofMul T.R.r) =
      ν ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.choice.scToTorus
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_inv_r]
  · rintro ⟨z, rfl⟩
    refine ⟨z ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.hom, ?_⟩
    change (z ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.scIsoC.hom) ≫
      (CommGroupScheme.baseChange (toAlgebraicClosure F)).map T.choice.scToTorus =
      z ≫ (CommGroupScheme.baseChange (toAlgebraicClosure F)).map (Additive.ofMul T.R.r)
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_hom_scToTorus]

theorem mem_span (g : T.Geom) (ν : X T.Usc) : toTorusX ν ∈ g.P.corootSpan ℤ :=
  (mem_span_iff g _).mpr ⟨ν ≫ geomTorusMap T.j, Category.assoc _ _ _⟩

theorem push_injective (T : EndoscopicTorus L) : Function.Injective (push T) := by
  obtain ⟨g⟩ := T.nonempty_geom
  let := g.reduced
  apply (injective_iff_map_eq_zero _).mpr
  intro ν hν
  apply toTorusX_injective (T := T)
  rw [map_zero]
  apply g.P.flip.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero (mem_span g ν)
  change g.P.CorootForm (toTorusX ν) (toTorusX ν) = 0
  rw [g.P.corootForm_apply_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp := pairing_normRoot (g.orbitOf i) ν
  rw [hν, map_zero, eq_comm, mul_eq_zero] at hp
  have hn := (g.orbitProperties.2.1 (g.orbitOf i).toRoot).1
  have h := hp.resolve_left (by exact_mod_cast hn.ne')
  change g.P.toLinearMap (g.P.root i) (toTorusX ν) * g.P.toLinearMap (g.P.root i) (toTorusX ν) = 0
  rw [g.toLinearMap_eq, ← g.idx_orbitOf i, g.root_idx]
  change latticePairing (geometric T.R.T) _ (ν ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r) * _ = 0
  rw [← pairing_resCh, show resCh (g.orbitOf i).α = (g.orbitOf i).toRoot.restricted from rfl, h, zero_mul]

namespace Frame

variable (B : Frame T S)

omit [CharZero F] in
def symm : Frame S T where
  t := B.t.symm
  e := B.e.symm
  twist := by dsimp; rw [Iso.comp_inv_eq, Category.assoc, B.twist, Iso.inv_hom_id_assoc]
  norm := by dsimp; rw [Iso.comp_inv_eq, Category.assoc, B.norm, Iso.inv_hom_id_assoc]
  roots := by
    intro p
    rw [B.roots]
    simp

omit [CharZero F] in
theorem fixed (ν : X T.Usc) : toTorusX ν ≫ geomTorusMap T.twistT.hom = toTorusX ν := by
  change (ν ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r) ≫ geomTorusMap T.twistT.hom =
    ν ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r
  rw [Category.assoc, Category.assoc, ← r_twist_geom, ← Category.assoc (geomTorusMap T.j),
    ← geomTorusMap_comp, T.j_twist]

omit [CharZero F] in
theorem map_span (g : T.Geom) (k : S.Geom) (v : X T.R.T) (hv : v ∈ g.P.corootSpan ℤ) :
    v ≫ B.t.hom ∈ k.P.corootSpan ℤ := by
  change v ∈ Submodule.span ℤ (Set.range g.P.coroot) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    have h := (B.roots (g.P.root i, g.P.coroot i)).mp (by rw [g.pairs_eq]; exact ⟨i,rfl⟩)
    rw [k.pairs_eq] at h
    obtain ⟨j,hj⟩ := h
    exact Submodule.subset_span ⟨j, congrArg Prod.snd hj⟩
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hv hw
  | smul n v _ hv => rw [Preadditive.zsmul_comp]; exact Submodule.smul_mem _ n hv

theorem exists_map (ν : X T.Usc) : ∃ z : X S.Usc, toTorusX z = toTorusX ν ≫ B.t.hom := by
  obtain ⟨g⟩ := T.nonempty_geom
  obtain ⟨k⟩ := S.nonempty_geom
  obtain ⟨z,hz⟩ := (mem_span_iff k _).mp (B.map_span g k _ (mem_span g ν))
  have hz' : z ≫ geomTorusMap S.twistSc.hom = z := by
    apply S.r_injective
    change (z ≫ geomTorusMap S.twistSc.hom) ≫ geomTorusMap S.R.r = z ≫ geomTorusMap S.R.r
    rw [Category.assoc, r_twist_geom, ← Category.assoc, hz, Category.assoc, ← B.twist,
      ← Category.assoc, fixed]
  obtain ⟨u,hu⟩ := S.exists_j_factor z hz'
  exact ⟨u, by change u ≫ geomTorusMap S.j ≫ geomTorusMap S.R.r = _; rw [← Category.assoc,hu,hz]⟩

def move (ν : X T.Usc) : X S.Usc := (B.exists_map ν).choose

theorem move_spec (ν : X T.Usc) : toTorusX (B.move ν) = toTorusX ν ≫ B.t.hom :=
  (B.exists_map ν).choose_spec

theorem move_push (ν : X T.Usc) : push S (B.move ν) = push T ν ≫ B.e.hom := by
  change toTorusX (B.move ν) ≫ geomTorusMap S.norm = (toTorusX ν ≫ geomTorusMap T.norm) ≫ B.e.hom
  rw [B.move_spec, Category.assoc, Category.assoc, B.norm]

theorem move_symm (ν : X T.Usc) : B.symm.move (B.move ν) = ν := by
  apply push_injective T
  rw [B.symm.move_push, B.move_push]
  change (push T ν ≫ B.e.hom) ≫ B.e.inv = _
  simp

def linear : X T.Usc ≃ₗ[ℤ] X S.Usc where
  toFun := B.move
  invFun := B.symm.move
  left_inv := B.move_symm
  right_inv := B.symm.move_symm
  map_add' := by
    intro ν z
    apply push_injective S
    rw [B.move_push, map_add, map_add, B.move_push, B.move_push, Preadditive.add_comp]
  map_smul' := by
    intro n ν
    apply push_injective S
    simp only [B.move_push, map_smul, RingHom.id_apply, Preadditive.zsmul_comp]

end Frame

end Langlands.Stabilization.TwistedElliptic.MarkedIndex
