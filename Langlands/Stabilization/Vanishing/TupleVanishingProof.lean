import Langlands.Stabilization.Vanishing.TupleVanishing
import Langlands.Stabilization.Vanishing.OrbitCancellationProof
import Langlands.Stabilization.Vanishing.LiftOrbitsProof

/-! # Vanishing of the contribution of a single active tuple -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

theorem LeviDirections.splits {I E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : Submodule ℝ E} {W : I → Submodule ℝ E} {D : BasedDatum.{0,0,0}}
    {Γ : Type} [Group Γ] {A : LeviCentres D Γ I} (L : LeviDirections U W A)
    {inc : ∀ i, U ≤ W i} (h : Function.Bijective (splittingDiagonal U W inc)) : A.Splits E L.c := by
  refine ⟨L.small, ?_⟩
  let P := fun (u : Submodule ℝ E) (w : I → Submodule ℝ E) =>
    ∃ i : ∀ k, u ≤ w k, Function.Bijective (splittingDiagonal u w i)
  change P ((torusDirections D A.common).comap L.c)
    (fun i => (torusDirections D (A.central i)).comap L.c)
  rw [L.common, show (fun i => (torusDirections D (A.central i)).comap L.c) = W from
    funext L.middle]
  exact ⟨inc, h⟩

private theorem sum_zero_of_orbits {Q X : Type*} [Fintype Q] (act : Q → X → X) (S : Finset X)
    (horb : OrbitSum act S) (stable : ∀ x ∈ S, ∀ a, act a x ∈ S)
    (f : X → ℂ) (h : ∀ x, ∑ a, f (act a x) = 0) : ∑ x ∈ S, f x = 0 := by
  classical
  obtain ⟨U, sub, _, _, he⟩ := horb
  let g := fun x => if x ∈ S then f x else 0
  have eq (x) (hx : x ∈ S) : g x = f x := ite_eq_left hx
  rw [Finset.sum_congr rfl (fun x hx => (eq x hx).symm), he g (fun x hx => ite_eq_right hx)]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.sum_congr rfl (fun a _ => eq _ (stable x (sub hx) a))]
  exact h x

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {Λ T : Type*} [CommGroup T] {pos : Λ → T}
  {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ} {C : ZCover S}

namespace PlacedTuple.Transfers

variable {M : PlacedTuple r V pos} (Y : M.Transfers J ambient C)

theorem term_eq (d : Y.Forms) (l : M.Image) (x : M.Fibre l) :
    Y.term d x.val = (Y.fibre l).evaluate (d l) x := by
  obtain ⟨x, hx⟩ := x
  subst l
  rfl

theorem sum_zero (hr : IsLeviIn r) (missing : ¬ ComesFrom S.twist r) (hs : M.Active)
    (shift : M.A.quotient →* T) (rep : M.OnRepresentatives shift) [Fintype M.A.quotient]
    (l : M.Image) (x : M.A.quotient → Λ) (hx : ∀ a, M.label (x a) = l)
    (hp : ∀ a, pos (x a) = pos (x 1) * shift a) (d : Y.Forms) (f : J.Test) :
    ∑ a, Y.term d (x a) f = 0 := by
  let u : M.A.quotient → M.Fibre l := fun a => ⟨x a, hx a⟩
  have hc := orbitCancellation r hr missing (Finset.nonempty_coe_sort.mp inferInstance)
    M.A M.q M.sc.c (M.sc.splits hs) M.arith (fun x : M.Fibre l => pos x.val) shift
    (Y.fibre l) C (Y.comparison shift rep l)
  rw [Finset.sum_congr rfl (fun a _ => LinearMap.congr_fun (Y.term_eq d l (u a)) f)]
  exact hc.2.2 u hp (d l) f

end PlacedTuple.Transfers

private def inAmbient {G : Type*} [CommGroup G] (K H : Subgroup G) :
    (K ⧸ H.subgroupOf K) →* (G ⧸ H) :=
  QuotientGroup.map (H.subgroupOf K) H K.subtype le_rfl

set_option maxHeartbeats 1200000 in
theorem PlacedTuple.reduce (M : PlacedTuple r V pos) (hs : M.Active) {D H : Type*}
    (term : D → Λ → H → ℂ)
    (cancel : ∀ shift, M.OnRepresentatives shift → ∀ [Fintype M.A.quotient]
      (l : M.Image) (x : M.A.quotient → Λ), (∀ a, M.label (x a) = l) →
      (∀ a, pos (x a) = pos (x 1) * shift a) → ∀ d f, ∑ a, term d (x a) f = 0) :
    Finite M.A.quotient ∧ ∃ shift : M.A.quotient →* T, M.OnRepresentatives shift ∧
      ∀ U : Finset Λ, (∀ x ∈ U, ∀ a, ∀ y, pos y = pos x * shift a → y ∈ U) →
      ∀ d f, ∑ x ∈ U, term d x f = 0 := by
  obtain ⟨_, hf, j, _, hj, act, hact, one, _, _, proj, orbits⟩ :=
    liftOrbits M.A M.B M.cover M.ordinary.c (M.ordinary.splits hs) M.s M.decomposition
  let inc : M.B.quotient →* (DualTorus M.D ⧸ (M.B.params M.s).fixedG) :=
    inAmbient M.B.joint (M.B.params M.s).fixedG
  let shift := M.coord.toMonoidHom.comp (inc.comp j)
  have rep : M.OnRepresentatives shift := by
    intro z
    obtain ⟨y, hy, he⟩ := hj z
    change M.coord (inc (j (M.A.classOf z))) = _
    rw [he, ← hy]
    rfl
  refine ⟨hf, shift, rep, ?_⟩
  intro U stable d f
  let _ : Fintype M.A.quotient := Fintype.ofFinite _
  let move := fun a x => act (j a) x
  let point := M.mark.symm
  have position (x) (a) : pos (point (move a x)) = pos (point x) * shift a := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, hy, he⟩ := hj z
    change pos (M.mark.symm (act (j (M.A.classOf z)) x)) = pos (M.mark.symm x) * shift (M.A.classOf z)
    rw [M.position, M.position, M.mark.apply_symm_apply, M.mark.apply_symm_apply,
      he, hact, hy, map_mul, rep z]
  have label (x) (a) : M.label (point (move a x)) = M.label (point x) := by
    apply Subtype.ext
    funext i
    change (M.B.projection M.s i (M.decomposition i)).project (M.mark (M.mark.symm (act (j a) x))) =
      (M.B.projection M.s i (M.decomposition i)).project (M.mark (M.mark.symm x))
    rw [M.mark.apply_symm_apply, M.mark.apply_symm_apply, proj]
  let g := fun x => term d (point x) f
  have eq : ∑ x ∈ U.map M.mark.toEmbedding, g x = ∑ x ∈ U, term d x f := by
    rw [Finset.sum_map]
    simp only [g, point, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  rw [← eq]
  apply sum_zero_of_orbits move _ (orbits _) _ g
  · intro x
    apply cancel shift rep (M.label (point x)) (fun a => point (move a x))
      (label x) _ d f
    intro a
    change pos (point (move a x)) = pos (point (act (j 1) x)) * shift a
    rw [map_one, one, position]
  · intro x hx a
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_map.mpr ⟨point (move a (M.mark y)), ?_, M.mark.apply_symm_apply _⟩
    apply stable y hy a
    simpa only [point, Equiv.symm_apply_apply] using position (M.mark y) a

end Langlands.Stabilization.Vanishing

namespace Langlands.Stabilization.Vanishing

/-! The main theorem is stated outside the scope of the section variables
above, with the binders and universe names of `TupleVanishingStatement`
in their order. -/

theorem tupleVanishing.{u_3, u_4} {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (hr : IsLeviIn r) (missing : ¬ ComesFrom S.twist r)
    {Λ : Type u_3} {T : Type u_4} [CommGroup T] (pos : Λ → T) (M : PlacedTuple r V pos) (hs : M.Active)
    {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ} {C : ZCover S}
    (Y : M.Transfers J ambient C) : TupleVanishingStatement r hr missing pos M hs Y :=
  M.reduce hs (fun d x f => Y.term d x f) (Y.sum_zero hr missing hs)

end Langlands.Stabilization.Vanishing
