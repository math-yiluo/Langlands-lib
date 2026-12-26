import Langlands.Stabilization.TwistedElliptic.MatrixTwist
import Langlands.Stabilization.TwistedElliptic.RationalPairing

/-! # The global coefficient lattices from matrix realizations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic Elliptic.GaloisTransfer
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {W : Type u} [Group W] {n : ℕ} {p : W →* Gal(AlgebraicClosure F/F)}
  {R : Subgroup (ComplexGL n × W)}

local notation "K" => AlgebraicClosure F

/-- A Galois dual model for the kernel of an extension over `W`. Conjugation
by any lift agrees on the kernel with a lift in the Galois model. The latter
lift can absorb an arbitrary inner automorphism of the kernel. -/
structure MatrixRealization (p : W →* Gal(AlgebraicClosure F/F))
    (G : GroupScheme (Spec (CommRingCat.of F))) (R : Subgroup (ComplexGL n × W)) where
  extension : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F))
  connected : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
    (extension : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))
  model : DualModel F G ⟨n, extension, connected⟩
  dual_eq : (⟨n, extension, connected⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual =
    R.comap (MonoidHom.inl _ W)
  outer : ∀ x ∈ R, ∃ g, (g, p x.2) ∈ extension ∧
    ∀ y ∈ R.comap (MonoidHom.inl _ W), x.1 * y * x.1⁻¹ = g * y * g⁻¹

namespace MatrixRealization

abbrev kernel (R : Subgroup (ComplexGL n × W)) := R.comap (MonoidHom.inl _ W)

abbrev centre (R : Subgroup (ComplexGL n × W)) :=
  kernel R ⊓ Subgroup.centralizer (kernel R : Set (ComplexGL n))

variable (M : MatrixRealization p G R) (hG : IsConnectedReductive G) (a : Choice F G)

variable [NumberField F]

include hG in
theorem central (x : ComplexGL n) :
    x ∈ centre R ↔ ∃ z, toScDual a z = 1 ∧ M.model.embed a z = x := by
  have h := mem_center_iff M.model hG a x
  unfold Endoscopy.Data.center at h
  rw [M.dual_eq] at h
  exact h

/-- The dual centre, evaluated on the cocharacter quotient of the specified torus. -/
def coordinates : CentreModel p R (centre R) :=
  let C := dualCentreModel a (M.model.isDual a).1 (M.model.isDual a).2.2.1 _
    (M.central hG a) M.extension
    (conj_eq_of_lift a M.extension (kernel R)
      (fun _ hb _ hb' h => by
        rw [show kernel R = _ from M.dual_eq.symm]
        exact inv_mul_mem_dual_of_mem (L := ⟨n, M.extension, M.connected⟩) hb hb' h)
      (M.model.isDual a).2.2.2.2.2
      (fun z hz y hy => Subgroup.mem_centralizer_iff.mp
        ((M.central hG a _).mpr ⟨z, hz, rfl⟩).2 y hy))
  { M := C.M
    fg := C.fg
    ρ := C.ρ
    smooth := C.smooth
    eval := C.eval
    inducing := C.inducing
    action := by
      intro b hb x
      obtain ⟨g, hg, he⟩ := M.outer b hb
      obtain ⟨y, hy, hy'⟩ := C.action (g, p b.2) hg x
      exact ⟨y, hy.trans (he x.val x.property.1).symm, hy'⟩ }

theorem embed_eval (x : centre R) :
    M.model.embed a (liftChar a ((M.coordinates hG a).eval x)) = x.val := by
  let e := MulEquiv.ofBijective (centreOfChar _ (M.central hG a))
    (centreOfChar_bijective (M.model.isDual a).1 _ (M.central hG a))
  exact congrArg Subtype.val (e.apply_symm_apply x)

end MatrixRealization

variable [NumberField F] [TopologicalSpace W]
  {L : QuasiSplitChart F} {T : EndoscopicTorus L} {H : GroupScheme (Spec (CommRingCat.of F))}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}

/-- Matrix data for the coefficient comparison at a marked torus. The twist on
its dual must be realized in the twisted coset of the ambient dual group. -/
structure MatrixPairing (T : EndoscopicTorus L) (H : GroupScheme (Spec (CommRingCat.of F)))
    (U : EndoscopicDatum B b) where
  projection : W →* Gal(AlgebraicClosure F/F)
  continuous : Continuous projection
  dense : DenseRange projection
  elliptic : U.IsElliptic
  cocycle : IsCocycle B.toMatrixLGroup b
  ambient : MatrixRealization projection L.group B.group
  target : MatrixRealization projection H U.group
  reductive : IsConnectedReductive H
  choiceH : Choice F H
  lift : ComplexGL B.n
  mem : lift * B.twist⁻¹ ∈ B.dual
  conjugates : ∀ z, lift * ambient.model.embed T.choice z * lift⁻¹ =
    ambient.model.embed T.choice (T.dualTwist z)

namespace MatrixPairing

variable (P : MatrixPairing T H U)

/-- The ambient torus with the normalizing matrix chosen in the twisted coset. -/
def matrixTwist : T.MatrixTwist B.n where
  j := P.ambient.model.embed T.choice
  faithful := (P.ambient.model.isDual T.choice).1
  diagonal := (P.ambient.model.isDual T.choice).2.2.1
  lift := P.lift
  conjugates := P.conjugates

/-- Evaluation on the ambient centre, using the marked torus. -/
def ambientCentre : CentreModel P.projection B.group (center B.toMatrixLGroup) :=
  P.ambient.coordinates L.quasiSplit.isConnectedReductive T.choice

theorem twist (z : center B.toMatrixLGroup) : ∃ y : center B.toMatrixLGroup,
    y.val = B.twist * z.val * B.twist⁻¹ ∧
    ∀ m, P.ambientCentre.eval y (ofAdd m) = P.ambientCentre.eval z (ofAdd (T.centrePull m)) := by
  let κ := (P.ambientCentre.eval z).comp T.centrePull.toLinearMap.toAddMonoidHom.toMultiplicative
  let y := P.ambientCentre.eval.symm κ
  have hy : P.ambientCentre.eval y = κ := P.ambientCentre.eval.apply_symm_apply κ
  refine ⟨y, ?_, fun m => DFunLike.congr_fun hy (ofAdd m)⟩
  have h : P.lift * z.val * P.lift⁻¹ = y.val := by
    have hc := P.conjugates (liftChar T.choice (P.ambientCentre.eval z))
    have he : T.dualTwist (liftChar T.choice (P.ambientCentre.eval z)) =
        liftChar T.choice (P.ambientCentre.eval y) := by
      rw [hy]
      exact MonoidHom.ext fun _ => rfl
    rw [he] at hc
    exact (congrArg (fun v => P.lift * v * P.lift⁻¹)
      (P.ambient.embed_eval L.quasiSplit.isConnectedReductive T.choice z).symm).trans
      (hc.trans (P.ambient.embed_eval L.quasiSplit.isConnectedReductive T.choice y))
  have hcomm : P.lift * B.twist⁻¹ * y.val = y.val * (P.lift * B.twist⁻¹) :=
    Subgroup.mem_centralizer_iff.mp y.property.2 _ P.mem
  calc y.val = (P.lift * B.twist⁻¹)⁻¹ * ((P.lift * B.twist⁻¹) * y.val) :=
        (inv_mul_cancel_left _ _).symm
    _ = B.twist * z.val * B.twist⁻¹ := by rw [hcomm, ← h]; group

/-- Both centre models and the twist on the moving split lattice. -/
def globalData : GlobalData F U where
  elliptic := P.elliptic
  cocycle := P.cocycle
  projection := P.projection
  continuous := P.continuous
  dense := P.dense
  G := P.ambientCentre
  H := P.target.coordinates P.reductive P.choiceH
  pull := T.centrePull
  twist := P.twist
  θ := T.splitPull
  descends := T.splitPull_apply
  semisimple := P.matrixTwist.split_semisimple

variable {θ : G ≅ G} (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G)
  (hx : MarkedCharacters.Extends L.quasiSplit.isConnectedReductive T.R.t)

/-- Integral pairing for the original group, transported by inner descent. -/
def pairing : RationalPairing θ P.globalData where
  pair := T.innerPair D hG
  injective := T.innerPair_injective D hG
  invariant := T.innerPair_range D hG hx
  adjoint := T.innerPair_adjoint D hG

include D hG hx in
theorem jacobian_eq : jacobian θ = (j P.globalData : ℝ) :=
  (P.pairing D hG hx).coordinates.jacobian_eq

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
