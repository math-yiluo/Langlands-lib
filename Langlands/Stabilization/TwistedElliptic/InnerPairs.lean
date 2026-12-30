import Langlands.Stabilization.TwistedElliptic.InnerOpen
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof

/-! # The Galois action on pairs of a covering point and a torus point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing Topology

universe u

namespace Langlands.Stabilization.TwistedElliptic.InnerDescent

open GroupScheme Global Adelic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} (R : TorusResolution M.i)
  {D : TwistedInnerForm θ L}
  {A B : Over (Spec (CommRingCat.of F))}

private theorem descent_conj : LiftedConjugation.Descent (R.πG ≫ R.dG) (center L.group) := by
  refine ⟨R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple, ?_,
    fun hz _ => commute_of_mem_center hz _⟩
  intro V x hx
  apply R.coverG.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
  have : Mono R.dG.hom.hom := R.coverG.isDerivedSubgroup.1.mono_overHom
  rw [← cancel_mono R.dG.hom.hom, MonObj.one_comp, Category.assoc]
  exact hx

private theorem cover (h : A ⟶ L.group.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ A) (k : V ⟶ R.CG.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ h) * (k ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈ (center L.group).carrier V := by
  obtain ⟨V, p, hf, hs, hl, w, k, hw, he⟩ := LiftedConjugation.connectedLift R.coverG h
  refine ⟨V, p, k, hf, hs, hl, ?_⟩
  rw [he, Grp.comp_hom_hom, mul_inv_cancel_right]
  exact hw

private theorem pull_ratio (h : A ⟶ L.group.X) (k : A ⟶ R.CG.X)
    (hk : h * (k ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈ (center L.group).carrier A) (p : B ⟶ A) :
    (p ≫ h) * ((p ≫ k) ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈ (center L.group).carrier B := by
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using (center L.group).comp_mem p hk

/-- The conjugate on an arbitrary test scheme is determined by all local lifts. -/
private theorem exists_conjugate (h : A ⟶ L.group.X) (a : A ⟶ R.CG.X) :
    ∃ y : A ⟶ R.CG.X, ∀ {V : Over (Spec (CommRingCat.of F))} (p : V ⟶ A) (k : V ⟶ R.CG.X),
      (p ≫ h) * (k ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈ (center L.group).carrier V → p ≫ y = k * (p ≫ a) * k⁻¹ := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover R h
  obtain ⟨y, hy⟩ := CocycleTorsor.exists_desc p (k * (p ≫ a) * k⁻¹) (by
    intro W r s hrs
    have hr := pull_ratio R _ _ hk r
    rw [← Category.assoc r p, hrs, Category.assoc] at hr
    simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hrs]
    exact (descent_conj R).independent hr (pull_ratio R _ _ hk s) _)
  refine ⟨y, ?_⟩
  intro U r l hl'
  obtain ⟨W, j, i, hjf, hjs, hjl, he⟩ := LiftedConjugation.pullCover p r hf hs hl
  have : Epi j := Over.epi_of_epi_left _
  apply (cancel_epi j).mp
  have hi := pull_ratio R _ _ hk i
  rw [← Category.assoc i p, ← he, Category.assoc] at hi
  rw [← Category.assoc j r, he, Category.assoc, hy, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, ← Category.assoc i p, ← he, Category.assoc, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv]
  exact (descent_conj R).independent hi (pull_ratio R _ _ hl' j) _

/-- Conjugation through the derived cover, functorial in the test. -/
def conj (h : A ⟶ L.group.X) (a : A ⟶ R.CG.X) := (exists_conjugate R h a).choose

theorem conj_spec (h : A ⟶ L.group.X) (a : A ⟶ R.CG.X) (p : B ⟶ A) (k : B ⟶ R.CG.X)
    (hk : (p ≫ h) * (k ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈ (center L.group).carrier B) :
    p ≫ conj R h a = k * (p ≫ a) * k⁻¹ := (exists_conjugate R h a).choose_spec p k hk

theorem conj_pull (h : A ⟶ L.group.X) (a : A ⟶ R.CG.X) (p : B ⟶ A) :
    p ≫ conj R h a = conj R (p ≫ h) (p ≫ a) := by
  obtain ⟨V, s, k, hf, hs, hl, hk⟩ := cover R (p ≫ h)
  have : Epi s := Over.epi_of_epi_left _
  apply (cancel_epi s).mp
  rw [← Category.assoc, conj_spec R h a (s ≫ p) k (by rwa [Category.assoc]),
    conj_spec R _ _ s k hk, Category.assoc]

theorem conj_one (a : A ⟶ R.CG.X) : conj R 1 a = a := by
  have h := conj_spec R 1 a (𝟙 A) 1 (by
    rw [Category.id_comp, MonObj.one_comp, inv_one, one_mul]; exact one_mem _)
  simpa only [Category.id_comp, one_mul, inv_one, mul_one] using h

theorem conj_mul (h : A ⟶ L.group.X) (a b : A ⟶ R.CG.X) :
    conj R h (a * b) = conj R h a * conj R h b := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover R h
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  rw [MonObj.comp_mul, conj_spec R _ _ p k hk, conj_spec R _ _ p k hk,
    conj_spec R _ _ p k hk, MonObj.comp_mul]
  group

theorem conj_central (h : A ⟶ L.group.X) {a : A ⟶ R.CG.X} (ha : a ∈ (center R.CG).carrier A) :
    conj R h a = a := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover R h
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  rw [conj_spec R _ _ p k hk, ← (mem_center.mp ha V p k).eq, mul_inv_cancel_right]

theorem conj_proj (h : A ⟶ L.group.X) (a : A ⟶ R.CG.X) :
    conj R h a ≫ (R.πG ≫ R.dG).hom.hom = h * (a ≫ (R.πG ≫ R.dG).hom.hom) * h⁻¹ := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover R h
  have : Epi p := Over.epi_of_epi_left _
  apply (cancel_epi p).mp
  rw [← Category.assoc, conj_spec R _ _ p k hk, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, ← Category.assoc p a]
  let z := (p ≫ h) * (k ≫ (R.πG ≫ R.dG).hom.hom)⁻¹
  have hc : Commute z ((k * (p ≫ a) * k⁻¹) ≫ (R.πG ≫ R.dG).hom.hom) := commute_of_mem_center hk _
  calc
    _ = z * ((k * (p ≫ a) * k⁻¹) ≫ (R.πG ≫ R.dG).hom.hom) * z⁻¹ := by rw [hc.eq, mul_inv_cancel_right]
    _ = _ := by simp only [z, MonObj.mul_comp, GrpObj.inv_comp]; group

theorem conj_wide (h : WidePoints L.group) (a : WidePoints R.CG) :
    R.AmbientConj h a (conj R h a) := by
  obtain ⟨V, p, k, hf, hs, hl, hk⟩ := cover R h
  exact ⟨V, p, k, hf, hs, hl, hk, conj_spec R h a p k hk⟩

/-- The change of the covering coordinate at a fixed torus coordinate. -/
def shift (h : A ⟶ L.group.X) (X a : A ⟶ R.CG.X) := a⁻¹ * X * conj R h a

theorem shift_pull (h : A ⟶ L.group.X) (X a : A ⟶ R.CG.X) (p : B ⟶ A) :
    p ≫ shift R h X a = shift R (p ≫ h) (p ≫ X) (p ≫ a) := by
  rw [shift, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, conj_pull, shift]

theorem shift_mul (h : A ⟶ L.group.X) (X a b : A ⟶ R.CG.X) :
    shift R h (shift R h X a) b = shift R h X (a * b) := by
  simp only [shift, conj_mul, mul_inv_rev, mul_assoc]

theorem shift_congr (h : A ⟶ L.group.X) (X : A ⟶ R.CG.X) {a b : A ⟶ R.CG.X}
    (hab : a * b⁻¹ ∈ (center R.CG).carrier A) : shift R h X a = shift R h X b := by
  have he : shift R h X (a * b⁻¹) = X := by
    rw [shift, conj_central R h hab, mul_assoc, ← (commute_of_mem_center hab X).eq,
      inv_mul_cancel_left]
  have hu := shift_mul R h X (a * b⁻¹) b
  rw [he, inv_mul_cancel_right] at hu
  exact hu.symm

theorem shift_proj (h : A ⟶ L.group.X) (X a : A ⟶ R.CG.X) (u : A ⟶ L.group.X)
    (ha : u * (a ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈ (center L.group).carrier A) :
    (shift R h X a ≫ (R.πG ≫ R.dG).hom.hom) * h = u⁻¹ * ((X ≫ (R.πG ≫ R.dG).hom.hom) * h) * u := by
  rw [shift, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, conj_proj]
  have hc := (commute_of_mem_center ha ((X ≫ (R.πG ≫ R.dG).hom.hom) * h)).eq
  calc
    _ = u⁻¹ * ((u * (a ≫ (R.πG ≫ R.dG).hom.hom)⁻¹) * ((X ≫ (R.πG ≫ R.dG).hom.hom) * h)) * (a ≫ (R.πG ≫ R.dG).hom.hom) := by group
    _ = _ := by rw [hc]; group

abbrev pairs := R.CG.X ⊗ R.T.toGrp.X
abbrev space := pairs R ⊗ closureSpec F
abbrev pair : space R ⟶ pairs R := fst _ _
abbrev coeff : space R ⟶ closureSpec F := snd _ _
def cov : space R ⟶ R.CG.X := pair R ≫ fst _ _
def tor : space R ⟶ R.T.toGrp.X := pair R ≫ snd _ _

theorem space_ext {a b : A ⟶ space R} (h : a ≫ cov R = b ≫ cov R)
    (k : a ≫ tor R = b ≫ tor R) (l : a ≫ coeff R = b ≫ coeff R) : a = b := by
  refine CartesianMonoidalCategory.hom_ext a b ?_ l
  refine CartesianMonoidalCategory.hom_ext (a ≫ pair R) (b ≫ pair R) ?_ ?_
  · simpa only [cov, Category.assoc] using h
  · simpa only [tor, Category.assoc] using k

def unit : closureSpec F ⟶ space R := lift (lift 1 1) (𝟙 _)

theorem unit_cov : unit R ≫ cov R = 1 := by simp [unit, cov, pair]
theorem unit_tor : unit R ≫ tor R = 1 := by simp [unit, tor, pair]
theorem unit_coeff : unit R ≫ coeff R = 𝟙 _ := lift_snd _ _

variable (U : Gal F → Geom R.CG)

/-- Twist by a lift of the conjugating cochain on the cover, leaving the
torus coordinate unchanged. -/
def twist (σ : Gal F) : space R ⟶ space R :=
  lift (lift (shift R (tor R ≫ R.t.hom.hom) (cov R) (coeff R ≫ U σ)) (tor R))
    (coeff R ≫ galMap σ)

theorem twist_coeff (σ : Gal F) : twist R U σ ≫ coeff R = coeff R ≫ galMap σ := lift_snd _ _
theorem twist_cov (σ : Gal F) : twist R U σ ≫ cov R =
    shift R (tor R ≫ R.t.hom.hom) (cov R) (coeff R ≫ U σ) := by
  unfold twist cov pair
  rw [lift_fst_assoc, lift_fst]
theorem twist_tor (σ : Gal F) : twist R U σ ≫ tor R = tor R := by
  unfold twist tor pair
  rw [lift_fst_assoc, lift_snd]

theorem twist_unit (σ : Gal F) : unit R ≫ twist R U σ = galMap σ ≫ unit R := by
  apply space_ext R
  · rw [Category.assoc, twist_cov, shift_pull, ← Category.assoc (unit R) (tor R),
      unit_tor, MonObj.one_comp,
      unit_cov, Category.assoc, unit_cov, MonObj.comp_one, shift, conj_one, mul_one, inv_mul_cancel]
  · rw [Category.assoc, twist_tor, unit_tor, Category.assoc, unit_tor, MonObj.comp_one]
  · rw [Category.assoc, twist_coeff, ← Category.assoc, unit_coeff, Category.id_comp,
      Category.assoc, unit_coeff, Category.comp_id]

variable {U}

theorem twist_lc (hU : R.IsInnerLift D U) : IsLocallyConstant (fun σ => twist R U σ ≫ pair R) := by
  simp only [twist, pair, lift_fst]
  exact hU.1.comp (fun a => lift (shift R (tor R ≫ R.t.hom.hom) (cov R) (coeff R ≫ a)) (tor R))

omit [NumberField F] in
private theorem galMap_mul (σ τ : Gal F) : galMap (σ * τ) = galMap σ ≫ galMap τ := by
  apply Over.OverMorphism.ext
  change specGal (σ * τ) = specGal σ ≫ specGal τ
  rw [← Spec.map_comp]
  rfl

/-- The defect of `U` acts trivially, even on nonsplit test schemes. -/
theorem twist_mul (H : R.InnerLaws D) (hU : R.IsInnerLift D U) (σ τ : Gal F) :
    twist R U (σ * τ) = twist R U σ ≫ twist R U τ := by
  apply space_ext R
  · rw [twist_cov, Category.assoc, twist_cov, shift_pull, ← Category.assoc (twist R U σ) (tor R),
      twist_tor, twist_cov, ← Category.assoc (twist R U σ) (coeff R), twist_coeff,
      Category.assoc (coeff R), shift_mul]
    symm
    apply shift_congr
    have hd := TorusResolution.isCentralPoint_defect H hU σ τ
    have h := (center R.CG).comp_mem (coeff R) hd
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv] at h
    exact h
  · rw [twist_tor, Category.assoc, twist_tor, twist_tor]
  · rw [twist_coeff, galMap_mul, Category.assoc, twist_coeff,
      ← Category.assoc (twist R U σ), twist_coeff, Category.assoc]

theorem twist_one (H : R.InnerLaws D) (hU : R.IsInnerLift D U) : twist R U 1 = 𝟙 _ := by
  have hd := TorusResolution.isCentralPoint_defect H hU 1 1
  simp only [one_smul, one_mul, mul_inv_cancel_right] at hd
  apply space_ext R
  · rw [Category.id_comp, twist_cov, shift, conj_central R _ ((center R.CG).comp_mem _ hd),
      mul_assoc, ← (commute_of_mem_center ((center R.CG).comp_mem _ hd) (cov R)).eq,
      inv_mul_cancel_left]
  · rw [Category.id_comp, twist_tor]
  · have h : galMap (1 : Gal F) = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    rw [twist_coeff, h, Category.comp_id, Category.id_comp]

def product : space R ⟶ L.group.X := (cov R ≫ (R.πG ≫ R.dG).hom.hom) * (tor R ≫ R.t.hom.hom)

theorem product_eq : product R = pair R ≫ subgroupProductMap (R.πG ≫ R.dG) R.t := by
  simp only [product, cov, tor, subgroupProductMap, MonObj.comp_mul, Category.assoc]

theorem product_unit : unit R ≫ product R = 1 := by
  rw [product, MonObj.comp_mul, ← Category.assoc, unit_cov, MonObj.one_comp,
    ← Category.assoc, unit_tor, MonObj.one_comp, one_mul]

theorem twist_product (hU : R.IsInnerLift D U) (σ : Gal F) :
    twist R U σ ≫ product R = (coeff R ≫ D.u σ)⁻¹ * product R * (coeff R ≫ D.u σ) := by
  rw [product, MonObj.comp_mul, ← Category.assoc (twist R U σ) (cov R), twist_cov,
    ← Category.assoc (twist R U σ) (tor R), twist_tor]
  apply shift_proj
  have h := (center L.group).comp_mem (coeff R) (hU.2 σ)
  rw [MonObj.comp_mul, GrpObj.comp_inv] at h
  rw [Category.assoc]
  exact h

end Langlands.Stabilization.TwistedElliptic.InnerDescent
