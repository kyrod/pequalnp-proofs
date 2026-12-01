import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_598

theorem exists_vec {r : ℕ} (hr : 2 ≤ r) (u : Fin r → ZMod 2) :
    ∃ v : Fin r → ZMod 2, v ≠ 0 ∧ v + u ≠ 0 := by
  have h0 : (Pi.single (⟨0, by omega⟩ : Fin r) (1 : ZMod 2) : Fin r → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  have h1 : (Pi.single (⟨1, by omega⟩ : Fin r) (1 : ZMod 2) : Fin r → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ⟨1, by omega⟩
    simp at this
  by_cases hc : (Pi.single (⟨0, by omega⟩ : Fin r) (1 : ZMod 2) : Fin r → ZMod 2) + u = 0
  · refine ⟨_, h1, ?_⟩
    intro hc'
    have := add_right_cancel (hc.trans hc'.symm)
    have := congrFun this ⟨0, by omega⟩
    simp at this
  · exact ⟨_, h0, hc⟩

theorem core {r : ℕ} (hr : 2 ≤ r) {Y W : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (R : Set Y) (h : Y → ZMod 2) (S : Submodule (ZMod 2) W)
    (A1 : (Fin r → ZMod 2) →ₗ[ZMod 2] W) (C : Y →ₗ[ZMod 2] W)
    (hinj : ∀ v, v ≠ 0 → A1 v ∉ S)
    (H : ∀ v v', v ≠ 0 → v' ≠ 0 → ∀ y ∈ R, ∀ y' ∈ R,
      A1 v + C y - (A1 v' + C y') ∈ S → h y = h y') :
    ∃ S' : Submodule (ZMod 2) W,
      Module.finrank (ZMod 2) S + r ≤ Module.finrank (ZMod 2) S' ∧
      ∀ y ∈ R, ∀ y' ∈ R, C y - C y' ∈ S' → h y = h y' := by
  refine ⟨S ⊔ LinearMap.range A1, ?_, ?_⟩
  · have hinj' : Function.Injective A1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hne
      exact hinj v hne (by rw [LinearMap.mem_ker.1 hv]; exact S.zero_mem)
    have h1 : Module.finrank (ZMod 2) (LinearMap.range A1) = r := by
      rw [LinearMap.finrank_range_of_inj hinj']; simp
    have h2 : S ⊓ LinearMap.range A1 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hx, v, rfl⟩
      by_contra hne
      exact hinj v (by rintro rfl; simp at hne) hx
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.range A1)
    rw [h2, finrank_bot, h1] at h3
    omega
  · intro y hy y' hy' hmem
    obtain ⟨s, hs, _, ⟨u, rfl⟩, hsum⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨v, hv0, hvu⟩ := exists_vec hr u
    apply H v (v + u) hv0 hvu y hy y' hy'
    have : A1 v + C y - (A1 (v + u) + C y') = s := by
      rw [map_add]
      have : C y = s + A1 u + C y' := by rw [hsum]; abel
      rw [this]; abel
    rw [this]; exact hs

def vb {r : ℕ} (p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) : Prop :=
  (p.1 ≠ 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≠ 0)

noncomputable def lab {r : ℕ} (p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) : ZMod 2 :=
  @ite _ (p.1 = 0) (Classical.propDecidable _) (0 : ZMod 2) 1

theorem lab_left {r : ℕ} (v : Fin r → ZMod 2) (w) (hv : v ≠ 0) : lab (v, w) = 1 := by
  unfold lab; rw [if_neg hv]

theorem lab_right {r : ℕ} (w : Fin r → ZMod 2) : lab ((0 : Fin r → ZMod 2), w) = 0 := by
  unfold lab; rw [if_pos rfl]

theorem block {r : ℕ} (hr : 2 ≤ r) {Y W : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (R : Set Y) (h : Y → ZMod 2) (hne : R.Nonempty) (S : Submodule (ZMod 2) W)
    (D : (((Fin r → ZMod 2) × (Fin r → ZMod 2)) × Y) →ₗ[ZMod 2] W)
    (H : ∀ p p', vb p → vb p' → ∀ y ∈ R, ∀ y' ∈ R,
      D (p, y) - D (p', y') ∈ S → lab p + h y = lab p' + h y') :
    ∃ S' : Submodule (ZMod 2) W,
      Module.finrank (ZMod 2) S + r ≤ Module.finrank (ZMod 2) S' ∧
      ∀ y ∈ R, ∀ y' ∈ R, D (0, y) - D (0, y') ∈ S' → h y = h y' := by
  have split : ∀ p y, D (p, y) = D (p, 0) + D (0, y) := by
    intro p y; rw [← map_add]; simp
  by_cases hc : ∀ v : Fin r → ZMod 2, v ≠ 0 → D ((v, 0), 0) ∉ S
  · refine core hr R h S
      (D ∘ₗ LinearMap.inl _ _ _ ∘ₗ LinearMap.inl _ _ _) (D ∘ₗ LinearMap.inr _ _ _) hc ?_
    intro v v' hv hv' y hy y' hy' hmem
    have := H (v, 0) (v', 0) (Or.inl ⟨hv, rfl⟩) (Or.inl ⟨hv', rfl⟩) y hy y' hy'
      (by rw [split _ y, split _ y']; exact hmem)
    rw [lab_left _ _ hv, lab_left _ _ hv'] at this
    exact add_left_cancel this
  · push_neg at hc
    obtain ⟨v0, hv0, hv0S⟩ := hc
    obtain ⟨y0, hy0⟩ := hne
    refine core hr R h S
      (D ∘ₗ LinearMap.inl _ _ _ ∘ₗ LinearMap.inr _ _ _) (D ∘ₗ LinearMap.inr _ _ _) ?_ ?_
    · intro w hw hwS
      have := H (v0, 0) (0, w) (Or.inl ⟨hv0, rfl⟩) (Or.inr ⟨rfl, hw⟩) y0 hy0 y0 hy0
        (by
          rw [split _ y0, split (0, w) y0]
          have : D ((v0, 0), 0) + D (0, y0) - (D ((0, w), 0) + D (0, y0))
              = D ((v0, 0), 0) - D ((0, w), 0) := by abel
          rw [this]
          exact S.sub_mem hv0S hwS)
      rw [lab_left _ _ hv0, lab_right] at this
      simp at this
    · intro v v' hv hv' y hy y' hy' hmem
      have := H (0, v) (0, v') (Or.inr ⟨rfl, hv⟩) (Or.inr ⟨rfl, hv'⟩) y hy y' hy'
        (by rw [split _ y, split _ y']; exact hmem)
      rw [lab_right, lab_right] at this
      exact add_left_cancel this

def consMap (r t : ℕ) (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y] :
    ((Fin t → (Fin r → ZMod 2) × (Fin r → ZMod 2)) ×
      (((Fin r → ZMod 2) × (Fin r → ZMod 2)) × Y)) →ₗ[ZMod 2]
    ((Fin (t + 1) → (Fin r → ZMod 2) × (Fin r → ZMod 2)) × Y) where
  toFun q := ((Fin.cons q.2.1 q.1 : Fin (t + 1) → (Fin r → ZMod 2) × (Fin r → ZMod 2)), q.2.2)
  map_add' a c := by
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' a c := by
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem main {r : ℕ} (hr : 2 ≤ r) : ∀ (t : ℕ) (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y]
    (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (R : Set Y) (h : Y → ZMod 2), R.Nonempty →
    ∀ (A : ((Fin t → (Fin r → ZMod 2) × (Fin r → ZMod 2)) × Y) →ₗ[ZMod 2] W),
    (∀ x x', (∀ i, vb (x i)) → (∀ i, vb (x' i)) → ∀ y ∈ R, ∀ y' ∈ R,
      A (x, y) = A (x', y') → (∑ i, lab (x i)) + h y = (∑ i, lab (x' i)) + h y') →
    ∃ S : Submodule (ZMod 2) W, t * r ≤ Module.finrank (ZMod 2) S ∧
      ∀ y ∈ R, ∀ y' ∈ R, A (0, y) - A (0, y') ∈ S → h y = h y' := by
  intro t
  induction t with
  | zero =>
    intro Y _ _ W _ _ _ R h _ A H
    refine ⟨⊥, by simp, ?_⟩
    intro y hy y' hy' hmem
    have := H 0 0 (fun i => i.elim0) (fun i => i.elim0) y hy y' hy'
      (sub_eq_zero.1 ((Submodule.mem_bot _).1 hmem))
    exact add_left_cancel this
  | succ t ih =>
    intro Y _ _ W _ _ _ R h hne A H
    obtain ⟨y0, hy0⟩ := hne
    obtain ⟨S, hS, hsep⟩ := ih (((Fin r → ZMod 2) × (Fin r → ZMod 2)) × Y) W
      {q | vb q.1 ∧ q.2 ∈ R} (fun q => lab q.1 + h q.2)
      ⟨((Pi.single ⟨0, by omega⟩ 1, 0), y0), Or.inl ⟨by
        intro hh
        have := congrFun hh ⟨0, by omega⟩
        simp at this, rfl⟩, hy0⟩
      (A ∘ₗ consMap r t Y)
      (by
        intro x x' hx hx' q hq q' hq' heq
        have := H (Fin.cons q.1 x) (Fin.cons q'.1 x')
          (by intro i; refine Fin.cases ?_ ?_ i
              · exact hq.1
              · intro j; exact hx j)
          (by intro i; refine Fin.cases ?_ ?_ i
              · exact hq'.1
              · intro j; exact hx' j)
          q.2 hq.2 q'.2 hq'.2 heq
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at this
        simp only [Fin.cons_zero, Fin.cons_succ] at this
        linear_combination this)
    obtain ⟨S', hS', hsep'⟩ := block hr R h ⟨y0, hy0⟩ S
      ((A ∘ₗ consMap r t Y) ∘ₗ LinearMap.inr _ _ _)
      (by
        intro p p' hp hp' y hy y' hy' hmem
        exact hsep (p, y) ⟨hp, hy⟩ (p', y') ⟨hp', hy'⟩ hmem)
    refine ⟨S', by rw [Nat.succ_mul]; omega, ?_⟩
    intro y hy y' hy' hmem
    refine hsep' y hy y' hy' ?_
    have e : ∀ z : Y, ((A ∘ₗ consMap r t Y) ∘ₗ LinearMap.inr _ _ _) (0, z) = A (0, z) := by
      intro z
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, consMap, LinearMap.coe_mk,
        AddHom.coe_mk]
      congr 1
      refine Prod.ext ?_ rfl
      funext i
      refine Fin.cases ?_ ?_ i <;> simp
    rw [e, e]; exact hmem

theorem back (r t d b k : ℕ) (hk : t * r + k ≤ b)
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (f : (Fin k → ZMod 2) → ZMod 2) :
    ∃ (A : ((Fin t → (Fin r → ZMod 2) × (Fin r → ZMod 2)) × (Fin d → ZMod 2)) →ₗ[ZMod 2]
        (Fin b → ZMod 2)) (g : (Fin b → ZMod 2) → ZMod 2),
      ∀ x y, g (A (x, y)) = (∑ i, lab (x i)) + f (B y) := by
  let e : (((Fin t → (Fin r → ZMod 2)) × (Fin k → ZMod 2)) ×
      (Fin (b - (t * r + k)) → ZMod 2)) ≃ₗ[ZMod 2] (Fin b → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by
      have h1 : Module.finrank (ZMod 2) (Fin t → Fin r → ZMod 2) = t * r := by
        rw [Module.finrank_pi_fintype]; simp
      simp [h1]; omega)
  let P : ((Fin t → (Fin r → ZMod 2) × (Fin r → ZMod 2)) × (Fin d → ZMod 2)) →ₗ[ZMod 2]
      ((Fin t → (Fin r → ZMod 2)) × (Fin k → ZMod 2)) :=
    LinearMap.prod
      ((LinearMap.pi fun i => LinearMap.fst _ _ _ ∘ₗ LinearMap.proj i) ∘ₗ LinearMap.fst _ _ _)
      (B ∘ₗ LinearMap.snd _ _ _)
  refine ⟨e.toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ P,
    fun z => (∑ i, @ite _ ((e.symm z).1.1 i = 0) (Classical.propDecidable _) (0 : ZMod 2) 1)
      + f (e.symm z).1.2, ?_⟩
  intro x y
  simp [P, lab]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr

end PEqualNP.Outside.L_pcx_598

theorem PEqualNP.Outside.L_pcx_598 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r t d b : ℕ), 2 ≤ r →
  let F := ZMod 2
  let V := Fin r → F
  let X := Fin t → V × V
  let Y := Fin d → F
  let valid := fun (x : X) => ∀ i,
    ((x i).1 ≠ 0 ∧ (x i).2 = 0) ∨ ((x i).1 = 0 ∧ (x i).2 ≠ 0)
  let label := fun (x : X) => ∑ i, if (x i).1 = 0 then (0 : F) else 1
  ∀ (R : Set Y) (h : Y → F), R.Nonempty →
    ((∃ (A : (X × Y) →ₗ[F] (Fin b → F)) (g : (Fin b → F) → F),
      ∀ x y, valid x → y ∈ R → g (A (x,y)) = label x + h y) ↔
     ∃ k : ℕ, t*r+k ≤ b ∧
       ∃ (B : Y →ₗ[F] (Fin k → F)) (f : (Fin k → F) → F), ∀ y ∈ R, f (B y) = h y)) := by
  intro r t d b hr F V X Y valid label R h hne
  constructor
  · rintro ⟨A, g, hg⟩
    obtain ⟨S, hS, hsep⟩ := PEqualNP.Outside.L_pcx_598.main hr t (Fin d → ZMod 2)
      (Fin b → ZMod 2) R h hne A
      (by
        intro x x' hx hx' y hy y' hy' heq
        have h1 := hg x y hx hy
        have h2 := hg x' y' hx' hy'
        rw [heq] at h1
        exact h1.symm.trans h2)
    have hq := Submodule.finrank_quotient_add_finrank S
    rw [Module.finrank_fin_fun] at hq
    let e : ((Fin b → ZMod 2) ⧸ S) ≃ₗ[ZMod 2]
        (Fin (Module.finrank (ZMod 2) ((Fin b → ZMod 2) ⧸ S)) → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by simp)
    refine ⟨Module.finrank (ZMod 2) ((Fin b → ZMod 2) ⧸ S), by omega,
      e.toLinearMap ∘ₗ S.mkQ ∘ₗ A ∘ₗ LinearMap.inr _ _ _,
      fun z => @dite _ (∃ y, y ∈ R ∧ e (S.mkQ (A (0, y))) = z) (Classical.propDecidable _)
        (fun hz => h (Classical.choose hz)) (fun _ => 0), ?_⟩
    intro y hy
    have hz : ∃ y', y' ∈ R ∧ e (S.mkQ (A (0, y'))) = e (S.mkQ (A (0, y))) := ⟨y, hy, rfl⟩
    show @dite _ (∃ y', y' ∈ R ∧ e (S.mkQ (A (0, y'))) = e (S.mkQ (A (0, y))))
      (Classical.propDecidable _) (fun hz => h (Classical.choose hz)) (fun _ => 0) = h y
    rw [dif_pos hz]
    obtain ⟨hR, hE⟩ := Classical.choose_spec hz
    refine hsep _ hR y hy ?_
    have := e.injective hE
    exact (Submodule.Quotient.eq S).1 this
  · rintro ⟨k, hk, B, f, hf⟩
    obtain ⟨A, g, hg⟩ := PEqualNP.Outside.L_pcx_598.back r t d b k hk B f
    refine ⟨A, g, ?_⟩
    intro x y _ hy
    rw [hg x y, hf y hy]
    rfl
