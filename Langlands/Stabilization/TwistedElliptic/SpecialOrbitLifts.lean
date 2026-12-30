import Langlands.Stabilization.TwistedElliptic.InnerPairs
import Langlands.Stabilization.TwistedElliptic.AdelicOrbitPairingProof
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors
import Langlands.Stabilization.TwistedElliptic.TranslateLawsProof
import Langlands.Stabilization.TwistedElliptic.SpecialOrbitalReduction
import Langlands.Stabilization.TwistedElliptic.CriterionHasseChart

/-! # Pairs in the derived cover and enlarged torus with inner descent

The construction of `InnerPairs` applied to the central enlargement, with the
original lifted cochain acting on the unchanged simply connected cover.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing Topology

universe u

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.OrbitLift

open GroupScheme Global Adelic
open InnerDescent (closureSpec galMap geometric lift_near_one)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  (P : Enlargement M R) {D : TwistedInnerForm θ L}
  {A B : Over (Spec (CommRingCat.of F))}

theorem coverH : IsSimplyConnectedDerivedCover (R.dG ≫ P.j) R.πG :=
  P.toAdelicPair.ambient_derivedCover

private theorem descent_conj : LiftedConjugation.Descent (R.πG ≫ R.dG ≫ P.j) (center P.H) := by
  refine ⟨(coverH P).isSimplyConnectedCover.isSimplyConnected.isSemisimple, ?_,
    fun hz _ => commute_of_mem_center hz _⟩
  intro V x hx
  apply (coverH P).isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
  have : Mono (R.dG ≫ P.j).hom.hom := (coverH P).isDerivedSubgroup.1.mono_overHom
  rw [← cancel_mono (R.dG ≫ P.j).hom.hom, MonObj.one_comp, Category.assoc]
  exact hx

private theorem cover (h : A ⟶ P.H.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ A) (k : V ⟶ R.CG.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ h) * (k ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹ ∈ (center P.H).carrier V := by
  obtain ⟨V, p, hf, hs, hl, w, k, hw, he⟩ := LiftedConjugation.connectedLift (coverH P) h
  refine ⟨V, p, k, hf, hs, hl, ?_⟩
  rw [he, Grp.comp_hom_hom R.πG (R.dG ≫ P.j), mul_inv_cancel_right]
  exact hw

private theorem pull_ratio (h : A ⟶ P.H.X) (k : A ⟶ R.CG.X)
    (hk : h * (k ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹ ∈ (center P.H).carrier A) (p : B ⟶ A) :
    (p ≫ h) * ((p ≫ k) ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹ ∈ (center P.H).carrier B := by
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using (center P.H).comp_mem p hk

/-- The conjugate on an arbitrary test scheme is determined by all local lifts. -/
private theorem exists_conjugate (h : A ⟶ P.H.X) (a : A ⟶ R.CG.X) :
    ∃ y : A ⟶ R.CG.X, ∀ {V : Over (Spec (CommRingCat.of F))} (p : V ⟶ A) (k : V ⟶ R.CG.X),
      (p ≫ h) * (k ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹ ∈ (center P.H).carrier V → p ≫ y = k * (p ≫ a) * k⁻¹ := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover P h
  obtain ⟨y, hy⟩ := CocycleTorsor.exists_desc p (k * (p ≫ a) * k⁻¹) (by
    intro W r s hrs
    have hr := pull_ratio P _ _ hk r
    rw [← Category.assoc r p, hrs, Category.assoc] at hr
    simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hrs]
    exact (descent_conj P).independent hr (pull_ratio P _ _ hk s) _)
  refine ⟨y, ?_⟩
  intro U r l hl'
  obtain ⟨W, j, i, hjf, hjs, hjl, he⟩ := LiftedConjugation.pullCover p r hf hs hl
  have : Epi j := Over.epi_of_epi_left _
  apply (cancel_epi j).mp
  have hi := pull_ratio P _ _ hk i
  rw [← Category.assoc i p, ← he, Category.assoc] at hi
  rw [← Category.assoc j r, he, Category.assoc, hy, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, ← Category.assoc i p, ← he, Category.assoc, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv]
  exact (descent_conj P).independent hi (pull_ratio P _ _ hl' j) _

/-- Conjugation through the derived cover, functorial in the test. -/
def conj (h : A ⟶ P.H.X) (a : A ⟶ R.CG.X) := (exists_conjugate P h a).choose

theorem conj_spec (h : A ⟶ P.H.X) (a : A ⟶ R.CG.X) (p : B ⟶ A) (k : B ⟶ R.CG.X)
    (hk : (p ≫ h) * (k ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹ ∈ (center P.H).carrier B) :
    p ≫ conj P h a = k * (p ≫ a) * k⁻¹ := (exists_conjugate P h a).choose_spec p k hk

theorem conj_pull (h : A ⟶ P.H.X) (a : A ⟶ R.CG.X) (p : B ⟶ A) :
    p ≫ conj P h a = conj P (p ≫ h) (p ≫ a) := by
  obtain ⟨V, s, k, hf, hs, hl, hk⟩ := cover P (p ≫ h)
  have : Epi s := Over.epi_of_epi_left _
  apply (cancel_epi s).mp
  rw [← Category.assoc, conj_spec P h a (s ≫ p) k (by rwa [Category.assoc]),
    conj_spec P _ _ s k hk, Category.assoc]

theorem conj_one (a : A ⟶ R.CG.X) : conj P 1 a = a := by
  have h := conj_spec P 1 a (𝟙 A) 1 (by
    rw [Category.id_comp, MonObj.one_comp, inv_one, one_mul]; exact one_mem _)
  simpa only [Category.id_comp, one_mul, inv_one, mul_one] using h

theorem conj_mul (h : A ⟶ P.H.X) (a b : A ⟶ R.CG.X) :
    conj P h (a * b) = conj P h a * conj P h b := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover P h
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  rw [MonObj.comp_mul, conj_spec P _ _ p k hk, conj_spec P _ _ p k hk,
    conj_spec P _ _ p k hk, MonObj.comp_mul]
  group

theorem conj_central (h : A ⟶ P.H.X) {a : A ⟶ R.CG.X} (ha : a ∈ (center R.CG).carrier A) :
    conj P h a = a := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover P h
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  rw [conj_spec P _ _ p k hk, ← (mem_center.mp ha V p k).eq, mul_inv_cancel_right]

theorem conj_proj (h : A ⟶ P.H.X) (a : A ⟶ R.CG.X) :
    conj P h a ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom = h * (a ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * h⁻¹ := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover P h
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  rw [← Category.assoc, conj_spec P _ _ p k hk, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, ← Category.assoc p a]
  let z := (p ≫ h) * (k ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹
  have hc : Commute z ((k * (p ≫ a) * k⁻¹) ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) := commute_of_mem_center hk _
  calc
    _ = z * ((k * (p ≫ a) * k⁻¹) ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * z⁻¹ := by rw [hc.eq, mul_inv_cancel_right]
    _ = _ := by simp only [z, MonObj.mul_comp, GrpObj.inv_comp]; group

theorem conj_wide (h : WidePoints P.H) (a : WidePoints R.CG) :
    P.EnlConj h a (conj P h a) := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover P h
  exact ⟨V, p, k, hf, hs, hl, hk, conj_spec P h a p k hk⟩

/-- The change of the covering coordinate at a fixed torus coordinate. -/
def shift (h : A ⟶ P.H.X) (X a : A ⟶ R.CG.X) := a⁻¹ * X * conj P h a

theorem shift_pull (h : A ⟶ P.H.X) (X a : A ⟶ R.CG.X) (p : B ⟶ A) :
    p ≫ shift P h X a = shift P (p ≫ h) (p ≫ X) (p ≫ a) := by
  rw [shift, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, conj_pull, shift]

theorem shift_mul (h : A ⟶ P.H.X) (X a b : A ⟶ R.CG.X) :
    shift P h (shift P h X a) b = shift P h X (a * b) := by
  simp only [shift, conj_mul, mul_inv_rev, mul_assoc]

theorem shift_congr (h : A ⟶ P.H.X) (X : A ⟶ R.CG.X) {a b : A ⟶ R.CG.X}
    (hab : a * b⁻¹ ∈ (center R.CG).carrier A) : shift P h X a = shift P h X b := by
  have he : shift P h X (a * b⁻¹) = X := by
    rw [shift, conj_central P h hab, mul_assoc, ← (commute_of_mem_center hab X).eq,
      inv_mul_cancel_left]
  have hu := shift_mul P h X (a * b⁻¹) b
  rw [he, inv_mul_cancel_right] at hu
  exact hu.symm

theorem shift_proj (h : A ⟶ P.H.X) (X a : A ⟶ R.CG.X) (u : A ⟶ P.H.X)
    (ha : u * (a ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹ ∈ (center P.H).carrier A) :
    (shift P h X a ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * h =
      u⁻¹ * ((X ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * h) * u := by
  rw [shift, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, conj_proj]
  have hc := (commute_of_mem_center ha ((X ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * h)).eq
  calc
    _ = u⁻¹ * ((u * (a ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom)⁻¹) *
          ((X ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * h)) * (a ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) := by group
    _ = _ := by rw [hc]; group

abbrev pairs := R.CG.X ⊗ P.T.toGrp.X
abbrev space := pairs P ⊗ closureSpec F
abbrev pair : space P ⟶ pairs P := fst _ _
abbrev coeff : space P ⟶ closureSpec F := snd _ _
def cov : space P ⟶ R.CG.X := pair P ≫ fst _ _
def tor : space P ⟶ P.T.toGrp.X := pair P ≫ snd _ _

theorem space_ext {a b : A ⟶ space P} (h : a ≫ cov P = b ≫ cov P)
    (k : a ≫ tor P = b ≫ tor P) (l : a ≫ coeff P = b ≫ coeff P) : a = b := by
  refine CartesianMonoidalCategory.hom_ext a b ?_ l
  refine CartesianMonoidalCategory.hom_ext (a ≫ pair P) (b ≫ pair P) ?_ ?_
  · simpa only [cov, Category.assoc] using h
  · simpa only [tor, Category.assoc] using k

def unit : closureSpec F ⟶ space P := lift (lift 1 1) (𝟙 _)

theorem unit_cov : unit P ≫ cov P = 1 := by simp [unit, cov, pair]
theorem unit_tor : unit P ≫ tor P = 1 := by simp [unit, tor, pair]
theorem unit_coeff : unit P ≫ coeff P = 𝟙 _ := lift_snd _ _

variable (U : Gal F → Geom R.CG)

/-- Twist by a lift of the conjugating cochain on the cover, leaving the
torus coordinate unchanged. -/
def twist (σ : Gal F) : space P ⟶ space P :=
  lift (lift (shift P (tor P ≫ P.t.hom.hom) (cov P) (coeff P ≫ U σ)) (tor P))
    (coeff P ≫ galMap σ)

theorem twist_coeff (σ : Gal F) : twist P U σ ≫ coeff P = coeff P ≫ galMap σ := lift_snd _ _
theorem twist_cov (σ : Gal F) : twist P U σ ≫ cov P =
    shift P (tor P ≫ P.t.hom.hom) (cov P) (coeff P ≫ U σ) := by
  unfold twist cov pair
  rw [lift_fst_assoc, lift_fst]
theorem twist_tor (σ : Gal F) : twist P U σ ≫ tor P = tor P := by
  unfold twist tor pair
  rw [lift_fst_assoc, lift_snd]

theorem twist_unit (σ : Gal F) : unit P ≫ twist P U σ = galMap σ ≫ unit P := by
  apply space_ext P
  · rw [Category.assoc, twist_cov, shift_pull, ← Category.assoc (unit P) (tor P),
      unit_tor, MonObj.one_comp,
      unit_cov, Category.assoc, unit_cov, MonObj.comp_one, shift, conj_one, mul_one, inv_mul_cancel]
  · rw [Category.assoc, twist_tor, unit_tor, Category.assoc, unit_tor, MonObj.comp_one]
  · rw [Category.assoc, twist_coeff, ← Category.assoc, unit_coeff, Category.id_comp,
      Category.assoc, unit_coeff, Category.comp_id]

variable {U}

theorem twist_lc (hU : R.IsInnerLift D U) : IsLocallyConstant (fun σ => twist P U σ ≫ pair P) := by
  simp only [twist, pair, lift_fst]
  exact hU.1.comp (fun a => lift (shift P (tor P ≫ P.t.hom.hom) (cov P) (coeff P ≫ a)) (tor P))

omit [NumberField F] in
private theorem galMap_mul (σ τ : Gal F) : galMap (σ * τ) = galMap σ ≫ galMap τ := by
  apply Over.OverMorphism.ext
  change specGal (σ * τ) = specGal σ ≫ specGal τ
  rw [← Spec.map_comp]
  rfl

/-- The defect of `U` acts trivially, even on nonsplit test schemes. -/
theorem twist_mul (H : R.InnerLaws D) (hU : R.IsInnerLift D U) (σ τ : Gal F) :
    twist P U (σ * τ) = twist P U σ ≫ twist P U τ := by
  apply space_ext P
  · rw [twist_cov, Category.assoc, twist_cov, shift_pull, ← Category.assoc (twist P U σ) (tor P),
      twist_tor, twist_cov, ← Category.assoc (twist P U σ) (coeff P), twist_coeff,
      Category.assoc (coeff P), shift_mul]
    symm
    apply shift_congr
    have hd := TorusResolution.isCentralPoint_defect H hU σ τ
    have h := (center R.CG).comp_mem (coeff P) hd
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv] at h
    exact h
  · rw [twist_tor, Category.assoc, twist_tor, twist_tor]
  · rw [twist_coeff, galMap_mul, Category.assoc, twist_coeff,
      ← Category.assoc (twist P U σ), twist_coeff, Category.assoc]

theorem twist_one (H : R.InnerLaws D) (hU : R.IsInnerLift D U) : twist P U 1 = 𝟙 _ := by
  have hd := TorusResolution.isCentralPoint_defect H hU 1 1
  simp only [one_smul, one_mul, mul_inv_cancel_right] at hd
  apply space_ext P
  · rw [Category.id_comp, twist_cov, shift, conj_central P _ ((center R.CG).comp_mem _ hd),
      mul_assoc, ← (commute_of_mem_center ((center R.CG).comp_mem _ hd) (cov P)).eq,
      inv_mul_cancel_left]
  · rw [Category.id_comp, twist_tor]
  · have h : galMap (1 : Gal F) = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    rw [twist_coeff, h, Category.comp_id, Category.id_comp]

def product : space P ⟶ P.H.X := (cov P ≫ (R.πG ≫ R.dG ≫ P.j).hom.hom) * (tor P ≫ P.t.hom.hom)

theorem product_eq : product P = pair P ≫ subgroupProductMap (R.πG ≫ R.dG ≫ P.j) P.t := by
  simp only [product, cov, tor, subgroupProductMap, MonObj.comp_mul, Category.assoc]

theorem product_unit : unit P ≫ product P = 1 := by
  rw [product, MonObj.comp_mul, ← Category.assoc, unit_cov, MonObj.one_comp,
    ← Category.assoc, unit_tor, MonObj.one_comp, one_mul]

theorem twist_product (hU : R.IsInnerLift D U) (σ : Gal F) :
    twist P U σ ≫ product P =
      (coeff P ≫ GaloisH1.onPoints P.j (D.u σ))⁻¹ * product P * (coeff P ≫ GaloisH1.onPoints P.j (D.u σ)) := by
  rw [product, MonObj.comp_mul, ← Category.assoc (twist P U σ) (cov P), twist_cov,
    ← Category.assoc (twist P U σ) (tor P), twist_tor]
  apply shift_proj
  have hz : GaloisH1.onPoints P.j (D.u σ) *
      (GaloisH1.onPoints (R.πG ≫ R.dG ≫ P.j) (U σ))⁻¹ ∈ (center P.H).carrier (closureSpec F) := by
    have hc := P.central_j_section (hU.2 σ)
    rw [MonObj.mul_comp, GrpObj.inv_comp] at hc
    simpa only [GaloisH1.onPoints, affinePointsTarget_apply, Grp.comp_hom_hom,
      Category.assoc] using hc
  have h := (center P.H).comp_mem (coeff P) hz
  rw [MonObj.comp_mul, GrpObj.comp_inv] at h
  rw [Category.assoc]
  exact h

variable (Y : P.Inner D)

local notation "baseMap" => toAlgebraicClosure F
local notation "ψ" => Y.e.hom.hom.hom.left
local notation "ρ" => Y.e.inv.hom.hom.left

/-- The cover times torus map, after base change. -/
def geometricProduct : (space P).left ⟶ (overClosure P.H).X.left :=
  pullback.lift (product P).left (coeff P).left
    ((Over.w (product P)).trans (Over.w (coeff P)).symm)

@[reassoc]
theorem geometricProduct_fst :
    geometricProduct P ≫ pullback.fst P.H.X.hom baseMap = (product P).left :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem geometricProduct_snd :
    geometricProduct P ≫ pullback.snd P.H.X.hom baseMap = (coeff P).left :=
  pullback.lift_snd _ _ _

/-- The map to the inner form of the enlargement over the algebraic closure. -/
def original : (space P).left ⟶ (overClosure Y.B).X.left := geometricProduct P ≫ ρ

@[reassoc]
theorem original_snd : original P Y ≫ pullback.snd Y.B.X.hom baseMap = (coeff P).left := by
  have h : ρ ≫ pullback.snd Y.B.X.hom baseMap = pullback.snd P.H.X.hom baseMap := Over.w _
  rw [original, Category.assoc, h, geometricProduct_snd]

@[reassoc]
theorem original_chart :
    original P Y ≫ ψ ≫ pullback.fst P.H.X.hom baseMap = (product P).left := by
  have hi : ρ ≫ ψ = 𝟙 _ := congrArg (fun f => f.hom.hom.left) Y.e.inv_hom_id
  rw [original, Category.assoc, ← Category.assoc ρ, hi, Category.id_comp, geometricProduct_fst]

def projection : space P ⟶ Y.B.X :=
  Over.homMk (original P Y ≫ pullback.fst Y.B.X.hom baseMap) (by
    rw [Category.assoc, pullback.condition, original_snd_assoc]
    exact Over.w (coeff P))

theorem projection_unit : unit P ≫ projection P Y = 1 := by
  let z : rationalPoints (overClosure Y.B) := Over.homMk ((unit P).left ≫ original P Y) (by
    change _ ≫ pullback.snd Y.B.X.hom baseMap = 𝟙 _
    rw [Category.assoc, original_snd]
    exact congrArg (fun f => f.left) (unit_coeff P))
  have h : geomIso Y.e (geomEquiv Y.B z) = 1 := by
    change geomEquiv P.H ((geomEquiv Y.B).symm (geomEquiv Y.B z) ≫ Y.e.hom.hom.hom) = 1
    rw [MulEquiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    rw [geomEquiv, GaloisPointComparison.baseChangeCoeffEquiv_left, Over.comp_left]
    change (((unit P).left ≫ original P Y) ≫ ψ) ≫ _ = _
    rw [Category.assoc, Category.assoc, original_chart]
    exact congrArg (fun f => f.left) (product_unit P)
  have hz := (map_eq_one_iff (geomIso Y.e) (geomIso Y.e).injective).mp h
  suffices unit P ≫ projection P Y = geomEquiv Y.B z by rw [this, hz]
  apply Over.OverMorphism.ext
  rw [geomEquiv, GaloisPointComparison.baseChangeCoeffEquiv_left]
  exact (Category.assoc _ _ _).symm

theorem galConj_e (σ : Gal F) :
    galConj σ Y.e.hom.hom.hom = Y.e.hom.hom.hom ≫
      ((overClosure P.H).innerIso ((geomEquiv P.H).symm
        (GaloisH1.onPoints P.j (D.u σ)))⁻¹).hom.hom.hom := by
  have : IsFinite ((𝟙 P.H : P.H ⟶ P.H).hom.hom.left) := inferInstanceAs (IsFinite (𝟙 P.H.X.left))
  apply HasseChart.galConj_eq Y.e Y.reductive P.reductive (𝟙 P.H)
  intro x
  simpa only [GaloisH1.onPoints, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
    using Y.descent σ x

/-- Evaluate the chart descent law at the original projection of the universal pair. -/
theorem chart_galois (σ : Gal F) :
    original P Y ≫ galPullback Y.B σ ≫ ψ ≫ pullback.fst P.H.X.hom baseMap =
      ((coeff P ≫ GaloisH1.onPoints P.j (D.u σ))⁻¹ *
        product P * (coeff P ≫ GaloisH1.onPoints P.j (D.u σ))).left := by
  let V := Over.mk (coeff P).left
  let j : space P ⟶ (Over.map baseMap).obj V := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]; exact Over.w (coeff P))
  let z : V ⟶ (overClosure Y.B).X := Over.homMk (original P Y) (original_snd P Y)
  let E := baseChangePointsEquiv baseMap P.H V
  have hz : j ≫ E (z ≫ Y.e.hom.hom.hom) = product P := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, show j.left = 𝟙 _ from rfl, Category.id_comp]
    unfold E
    rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc]
    exact original_chart P Y
  have hu (a : Geom P.H) : j ≫ E ((overClosure P.H).constantPoint
      ((geomEquiv P.H).symm a) V) = coeff P ≫ a := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, show j.left = 𝟙 _ from rfl, Category.id_comp]
    unfold E
    rw [baseChangePointsEquiv_left, GroupScheme.constantPoint, Over.comp_left, Category.assoc]
    have h : ((geomEquiv P.H).symm a).left ≫
        pullback.fst P.H.X.hom baseMap = a.left := by
      rw [← GaloisPointComparison.baseChangeCoeffEquiv_left]
      exact congrArg (fun e => e.left) ((geomEquiv P.H).apply_symm_apply a)
    rw [h]
    rfl
  have hu' : j ≫ E ((overClosure P.H).constantPoint
      ((geomEquiv P.H).symm (GaloisH1.onPoints P.j (D.u σ)))⁻¹ V) =
        (coeff P ≫ GaloisH1.onPoints P.j (D.u σ))⁻¹ := by
    rw [← map_inv (geomEquiv P.H).symm, hu, GrpObj.comp_inv]
  have he : j ≫ E (z ≫ galConj σ Y.e.hom.hom.hom) =
      (coeff P ≫ GaloisH1.onPoints P.j (D.u σ))⁻¹ *
        product P * (coeff P ≫ GaloisH1.onPoints P.j (D.u σ)) := by
    rw [galConj_e P Y, ← Category.assoc, comp_innerIso_hom,
      map_mul, map_mul, map_inv, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      hz, hu', inv_inv]
  rw [← he, Over.comp_left, show j.left = 𝟙 _ from rfl, Category.id_comp]
  unfold E
  rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc, galConj_fst]
  rfl

/-- The map to `Y.B` is invariant under the twisted descent action. -/
theorem twist_projection {U : Gal F → Geom R.CG}
    (hU : R.IsInnerLift D U) (σ : Gal F) : twist P U σ ≫ projection P Y = projection P Y := by
  have hs : ψ ≫ pullback.snd P.H.X.hom baseMap = pullback.snd Y.B.X.hom baseMap := Over.w _
  have he : (twist P U σ).left ≫ original P Y = original P Y ≫ galPullback Y.B σ := by
    have : IsIso ψ := (Over.forget _).map_isIso Y.e.hom.hom.hom
    apply (cancel_mono ψ).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, original_chart, chart_galois P Y]
      exact congrArg (fun e => e.left) (twist_product P hU σ)
    · simp only [Category.assoc, hs, original_snd, galPullback_snd, original_snd_assoc]
      exact congrArg (fun e => e.left) (twist_coeff P U σ)
  apply Over.OverMorphism.ext
  change (twist P U σ).left ≫ original P Y ≫ pullback.fst Y.B.X.hom baseMap =
    original P Y ≫ pullback.fst Y.B.X.hom baseMap
  rw [← Category.assoc, he, Category.assoc, galPullback_fst]

/-- The first projection is geometrically a smooth surjection with connected fibers. -/
theorem original_properties : Smooth (original P Y) ∧ Surjective (original P Y) ∧
    GeometricallyConnected (original P Y) := by
  let f := subgroupProductMap (R.πG ≫ R.dG ≫ P.j) P.t
  have hs : Smooth f.left := derivedCoverTorusProductSmooth F P.H R.DG R.CG P.T
    (R.dG ≫ P.j) R.πG P.t (coverH P) P.maxT
  have hu : Surjective f.left := surjective_subgroupProductMap_of_surjective_first R.πG (R.dG ≫ P.j) P.t
    (coverH P).isSimplyConnectedCover.isCentralIsogeny.surjective
    (derivedMaximalTorusProductSurjectivity F P.H R.DG P.T (R.dG ≫ P.j) P.t
      (coverH P).isConnectedReductive (coverH P).isDerivedSubgroup P.maxT)
  have hE := derivedCoverMaximalTorusPreimage F P.H R.DG R.CG P.T (R.dG ≫ P.j) R.πG P.t (coverH P) P.maxT
  have : IsAffineHom P.H.X.hom := (coverH P).isConnectedReductive.isAffineHom
  have : IsAffineHom P.T.toGrp.X.hom := P.maxT.2.1.isAffineHom
  have hc : GeometricallyConnected f.left := geometricallyConnected_subgroupProductMap
    (R.πG ≫ R.dG ≫ P.j) P.t P.maxT.2.1 hE.isRelativeTorus.geometricallyConnected hu
  have houter : IsPullback (geometricProduct P ≫ pullback.snd P.H.X.hom baseMap)
      (pair P).left baseMap (f.left ≫ P.H.X.hom) := by
    rw [geometricProduct_snd, Over.w f]
    exact (IsPullback.of_hasPullback (pairs P).hom baseMap).flip
  have h := houter.of_right ((geometricProduct_fst P).trans
    (congrArg (fun e => e.left) (product_eq P)))
    (IsPullback.of_hasPullback P.H.X.hom baseMap).flip
  have : IsIso ρ := (Over.forget _).map_isIso Y.e.inv.hom.hom
  exact ⟨(MorphismProperty.cancel_right_of_respectsIso @Smooth (geometricProduct P) ρ).mpr
      (MorphismProperty.of_isPullback (P := @Smooth) h.flip hs),
    (MorphismProperty.cancel_right_of_respectsIso @Surjective (geometricProduct P) ρ).mpr
      (MorphismProperty.of_isPullback (P := @Surjective) h.flip hu),
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected (geometricProduct P) ρ).mpr
      (MorphismProperty.of_isPullback (P := @GeometricallyConnected) h.flip hc)⟩

/-- The first projection in geometric adelic coordinates recovers the product. -/
theorem product_adelic (z : geomAdelicSpec F ⟶ space P) (hz : z ≫ coeff P = geometric F) :
    Y.wide (z ≫ projection P Y) = z ≫ product P := by
  let E := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) Y.B (GeomAdeles F)
  have he : (E.symm (z ≫ projection P Y)).left = z.left ≫ original P Y := by
    apply pullback.hom_ext
    · have h := Lie.affineBaseChangeEquiv_left F (AlgebraicClosure F) Y.B (GeomAdeles F)
        (E.symm (z ≫ projection P Y))
      change (E (E.symm (z ≫ projection P Y))).left = _ at h
      rw [MulEquiv.apply_symm_apply] at h
      rw [Category.assoc z.left]
      exact h.symm
    · rw [Category.assoc, original_snd]
      exact (Over.w (E.symm (z ≫ projection P Y))).trans (congrArg (fun v => v.left) hz).symm
  apply Over.OverMorphism.ext
  rw [wide_eq_wideTransport, wideTransport_apply, Lie.affineBaseChangeEquiv_left, Over.comp_left]
  change ((E.symm (z ≫ projection P Y)).left ≫ ψ) ≫ _ = _
  rw [he, Category.assoc, Category.assoc, original_chart]
  rfl


/-- In a neighbourhood of the identity one can factor the inner point with an
arbitrarily small adelic torus part. In the covering coordinate the defect is one. -/
theorem small (hG : IsConnectedReductive G) {U : Gal F → Geom R.CG}
    (hU : R.IsInnerLift D U) (W : Set (AdelicGroupPoints F P.T.toGrp)) (hW : W ∈ 𝓝 1) :
    ∀ᶠ g : AdelicGroupPoints F Y.B in 𝓝 1, ∃ s ∈ W, ∃ X : WidePoints R.CG,
      Y.wide (extend Y.B g) = wideMap P.ambientCover X * wideMap P.t (extend P.T.toGrp s) ∧
      ∀ σ : Gal F, ∃ y, P.EnlConj (wideMap P.t (extend P.T.toGrp s))
        (diagonal R.CG (U σ)) y ∧ X * y = diagonal R.CG (U σ) * action R.CG σ X := by
  have H := R.innerLaws hG D
  have hC := R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom Y.B.X.hom := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : Smooth Y.B.X.hom := Y.reductive.smooth
  have : IsAffineHom P.H.X.hom := P.reductive.isAffineHom
  have hT : IsAffineHom P.T.toGrp.X.hom := P.maxT.2.1.isAffineHom
  have : IsAffine P.T.toGrp.X.left := isAffine_of_isAffineHom P.T.toGrp.X.hom
  have : IsAffineHom (pairs P).hom :=
    prop_tensor_hom (@IsAffineHom) R.CG.X P.T.toGrp.X hC.isAffineHom hT
  have : IsAffine (pairs P).left := isAffine_of_isAffineHom (pairs P).hom
  obtain ⟨hs, hu, hc⟩ := original_properties P Y
  have hn := lift_near_one (G := Y.B) (T := P.T.toGrp) (coeff P) (pair P)
    (IsPullback.of_hasPullback (pairs P).hom baseMap).flip (twist P U)
    (twist_one P H hU) (twist_mul P H hU) (twist_coeff P U) (twist_lc P hU)
    (projection P Y) (tor P) (twist_projection P Y hU) (twist_tor P U)
    (unit P) (twist_unit P U) (projection_unit P Y) (unit_tor P)
    (original P Y) (original_snd P Y) rfl hs hu hc W hW
  filter_upwards [hn] with g hg
  obtain ⟨s, hs', z, hz, hg', ht, hσ⟩ := hg
  let X : WidePoints R.CG := z ≫ cov P
  refine ⟨s, hs', X, ?_, fun σ => ?_⟩
  · rw [← hg', product_adelic P Y z hz, product, MonObj.comp_mul, ← Category.assoc z (cov P),
      ← Category.assoc z (tor P), ht]
    rfl
  · let a := diagonal R.CG (U σ)
    let h := wideMap P.t (extend P.T.toGrp s)
    refine ⟨conj P h a, conj_wide P h a, ?_⟩
    have he : action R.CG σ X = shift P h X a := by
      change Adelic.sigmaSpec σ ≫ z ≫ cov P = _
      rw [← Category.assoc, hσ, Category.assoc, twist_cov, shift_pull,
        ← Category.assoc z (tor P), ht, ← Category.assoc z (coeff P), hz]
      rfl
    change X * conj P h a = a * action R.CG σ X
    rw [he, shift, ← mul_assoc a, mul_inv_cancel_left]

end Langlands.Stabilization.TwistedElliptic.Enlargement.OrbitLift
