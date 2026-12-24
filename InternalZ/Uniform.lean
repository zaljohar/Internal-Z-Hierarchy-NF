/-
First-order definability without stratification.  `Un E par Γ p` says that one formula
defines `p` in all structures `(U i, E i)` of a family.  If `par` holds, parameters are allowed.
The entries of the context `Γ` are irrelevant here.
-/
import InternalZ.Def
namespace IZ
universe u v
section
variable {I : Type v} {U : I → Type u} {E : ∀ i, U i → U i → Prop} {par : Prop}

def Un (E : ∀ i, U i → U i → Prop) (par : Prop) (Γ : List Nat)
    (p : ∀ i, Env (U i) Γ → Prop) : Prop :=
  ∃ (φ : Fm) (w0 : ∀ i, Nat → U i), ∀ w : ∀ i, Nat → U i, (par → w = w0) →
    ∀ i d e, φ.sat (E i) (val (ctx d Γ e) (w i)) ↔ p i e

/-- A variable or, if allowed, a parameter. -/
def UTm (par : Prop) (Γ : List Nat) (f : ∀ i, Env (U i) Γ → U i) : Prop :=
  (par ∧ ∃ c : ∀ i, U i, ∀ i e, f i e = c i) ∨ ∃ l, ∀ i d e, ctx d Γ e l = f i e

theorem UTm.v0 {Γ} : UTm (U := U) par (0 :: Γ) (fun _ e => e.1) :=
  .inr ⟨Γ.length, by intro i d e; simp [ctx]⟩
theorem UTm.vs {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UTm par Γ f) :
    UTm par (0 :: Γ) (fun i e => f i e.2) := by
  rcases h with ⟨hp, c, h⟩ | ⟨l, h2⟩
  · exact .inl ⟨hp, c, fun i e => h _ _⟩
  · by_cases hl : l = Γ.length
    · refine .inr ⟨l + 1, fun i d e => ?_⟩
      show ctx d (0 :: Γ) e (l+1) = f i e.2
      rw [← h2 i d e.2, ctx_ge _ _ _ _ (by simp [hl]), ctx_ge _ _ _ _ (by omega)]
    · exact .inr ⟨l, fun i d e => by simp [ctx, hl, h2]⟩

variable [ne : ∀ i, Nonempty (U i)]

theorem UTm.name {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UTm par Γ f) (m : Nat) :
    ∃ n, ∃ c : ∀ i, U i, ∀ w : ∀ i, Nat → U i, (par → ∀ i, w i m = c i) →
      ∀ i d e, val (ctx d Γ e) (w i) n = f i e := by
  rcases h with ⟨hp, c, h⟩ | ⟨l, h2⟩
  · refine ⟨2*m+1, c, fun w hw i d e => ?_⟩
    have e1 : (2*m+1) % 2 ≠ 0 := by omega
    have e2 : (2*m+1) / 2 = m := by omega
    simp only [val, e1, e2, ite_false]
    rw [hw hp, h]
  · refine ⟨2*l, fun i => Classical.choice (ne i), fun w _ i d e => ?_⟩
    have e1 : (2*l) % 2 = 0 := by omega
    have e2 : (2*l) / 2 = l := by omega
    simp only [val, e1, e2, ite_true]; exact h2 i d e

theorem Un.congr {Γ} {p q : ∀ i, Env (U i) Γ → Prop} (h : Un E par Γ p)
    (hpq : ∀ i e, p i e ↔ q i e) : Un E par Γ q := by
  have : p = q := funext fun i => funext fun e => propext (hpq i e)
  exact this ▸ h

theorem Un.mem {Γ} {f g : ∀ i, Env (U i) Γ → U i} (hf : UTm par Γ f) (hg : UTm par Γ g) :
    Un E par Γ (fun i e => E i (f i e) (g i e)) := by
  obtain ⟨n, c, hn⟩ := hf.name 0
  obtain ⟨m, c', hm⟩ := hg.name 1
  refine ⟨.mem n m, fun i k => if k = 0 then c i else c' i, fun w hw i d e => ?_⟩
  simp only [Fm.sat]
  rw [hn w (fun h i => by rw [hw h]; rfl), hm w (fun h i => by rw [hw h]; rfl)]
theorem Un.eq {Γ} {f g : ∀ i, Env (U i) Γ → U i} (hf : UTm par Γ f) (hg : UTm par Γ g) :
    Un E par Γ (fun i e => f i e = g i e) := by
  obtain ⟨n, c, hn⟩ := hf.name 0
  obtain ⟨m, c', hm⟩ := hg.name 1
  refine ⟨.eq n m, fun i k => if k = 0 then c i else c' i, fun w hw i d e => ?_⟩
  simp only [Fm.sat]
  rw [hn w (fun h i => by rw [hw h]; rfl), hm w (fun h i => by rw [hw h]; rfl)]
theorem Un.fls {Γ} : Un E par Γ (fun _ _ => False) :=
  ⟨.fls, fun i _ => Classical.choice (ne i), fun _ _ _ _ _ => Iff.rfl⟩

theorem Un.imp {Γ} {p q : ∀ i, Env (U i) Γ → Prop} (hp : Un E par Γ p) (hq : Un E par Γ q) :
    Un E par Γ (fun i e => p i e → q i e) := by
  obtain ⟨φ, w1, h1⟩ := hp
  obtain ⟨ψ, w2, h2⟩ := hq
  refine ⟨.imp (φ.ren (side 0)) (ψ.ren (side 1)),
    fun i k => if k % 2 = 0 then w1 i (k/2) else w2 i (k/2), fun w hw i d e => ?_⟩
  simp only [Fm.sat]
  rw [sat_ren side_inj, val_side _ _ (fun k => w i (2*k+0)) (by omega) (fun _ => rfl),
    sat_ren side_inj, val_side _ _ (fun k => w i (2*k+1)) (by omega) (fun _ => rfl)]
  rw [h1 (fun i k => w i (2*k+0)) (fun h => by
      funext i k; rw [hw h]
      have e1 : (2*k+0) % 2 = 0 := by omega
      have e2 : (2*k+0) / 2 = k := by omega
      simp only [e1, e2, ite_true]),
    h2 (fun i k => w i (2*k+1)) (fun h => by
      funext i k; rw [hw h]
      have e1 : (2*k+1) % 2 ≠ 0 := by omega
      have e2 : (2*k+1) / 2 = k := by omega
      simp only [e1, e2, ite_false])]

theorem Un.all {Γ} {q : ∀ i, U i → Env (U i) Γ → Prop}
    (h : Un E par (0 :: Γ) (fun i e => q i e.1 e.2)) : Un E par Γ (fun i e => ∀ x, q i x e) := by
  obtain ⟨φ, w0, h2⟩ := h
  refine ⟨.all (2 * Γ.length) φ, w0, fun w hw i d e => ?_⟩
  simp only [Fm.sat]
  refine forall_congr' fun x => ?_
  rw [val_upd, ← ctx_cons (i := 0)]; exact h2 w hw i d (x, e)

theorem Un.not {Γ} {p : ∀ i, Env (U i) Γ → Prop} (hp : Un E par Γ p) :
    Un E par Γ (fun i e => ¬ p i e) := hp.imp .fls
theorem Un.or {Γ} {p q : ∀ i, Env (U i) Γ → Prop} (hp : Un E par Γ p) (hq : Un E par Γ q) :
    Un E par Γ (fun i e => p i e ∨ q i e) :=
  (hp.not.imp hq).congr fun i e => by by_cases p i e <;> simp_all
theorem Un.and {Γ} {p q : ∀ i, Env (U i) Γ → Prop} (hp : Un E par Γ p) (hq : Un E par Γ q) :
    Un E par Γ (fun i e => p i e ∧ q i e) :=
  (hp.imp hq.not).not.congr fun i e => by by_cases p i e <;> simp_all
theorem Un.iff {Γ} {p q : ∀ i, Env (U i) Γ → Prop} (hp : Un E par Γ p) (hq : Un E par Γ q) :
    Un E par Γ (fun i e => p i e ↔ q i e) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem Un.ex {Γ} {q : ∀ i, U i → Env (U i) Γ → Prop}
    (h : Un E par (0 :: Γ) (fun i e => q i e.1 e.2)) : Un E par Γ (fun i e => ∃ x, q i x e) :=
  (Un.all (q := fun i x e => ¬ q i x e) h.not).not.congr fun i e => by simp
theorem Un.prop {Γ} (P : Prop) : Un (U := U) E par Γ (fun _ _ => P) := by
  by_cases h : P
  · exact (Un.fls.not).congr fun _ _ => by simp [h]
  · exact Un.fls.congr fun _ _ => by simp [h]

/-- Definable functions. -/
def UF (E : ∀ i, U i → U i → Prop) (par : Prop) (Γ : List Nat) (f : ∀ i, Env (U i) Γ → U i) : Prop :=
  Un E par (0 :: Γ) (fun i e => e.1 = f i e.2)

def ush (n k : Nat) : Nat := if k % 2 = 0 ∧ 2 * n ≤ k then k + 2 else k
theorem ush_inj {n} : ∀ x y, ush n x = ush n y → x = y := by
  intro x y h; simp only [ush] at h; split at h <;> split at h <;> omega
theorem val_ush {A : Type _} (c c' w : Nat → A) (n)
    (h1 : ∀ l, l < n → c' l = c l) (h2 : ∀ l, n ≤ l → c' (l+1) = c l) :
    (fun k => val c' w (ush n k)) = val c w := by
  funext k; simp only [val, ush]
  by_cases h : k % 2 = 0
  · by_cases h' : 2 * n ≤ k
    · have e1 : (k+2) % 2 = 0 := by omega
      have e2 : (k+2)/2 = k/2+1 := by omega
      simp only [h, h', and_self, ite_true, e1, e2]; exact h2 _ (by omega)
    · simp only [h, h', and_false, ite_false, ite_true]; exact h1 _ (by omega)
  · simp only [h, false_and, ite_false]

theorem Un.wk1 {Γ} {p : ∀ i, Env (U i) (0 :: Γ) → Prop} (h : Un E par (0 :: Γ) p) :
    Un E par (0 :: 0 :: Γ) (fun i e => p i (e.1, e.2.2)) := by
  obtain ⟨φ, w0, h2⟩ := h
  refine ⟨φ.ren (ush Γ.length), w0, fun w hw i d e => ?_⟩
  rw [sat_ren ush_inj, val_ush (ctx d (0 :: Γ) (e.1, e.2.2))]
  · exact h2 w hw i d _
  · intro l hl
    have a : l ≠ Γ.length := by omega
    have b : l ≠ Γ.length + 1 := by omega
    simp [ctx, a, b]
  · intro l hl
    have a : l + 1 ≠ Γ.length := by omega
    by_cases hh : l = Γ.length
    · simp [ctx, hh]
    · simp [ctx, hh, a, ctx_ge d Γ _ l hl, ctx_ge d Γ _ (l+1) (by omega)]

/-- A further unused variable under two variables. -/
theorem Un.wk2 {Γ} {p : ∀ i, Env (U i) (0 :: 0 :: Γ) → Prop} (h : Un E par (0 :: 0 :: Γ) p) :
    Un E par (0 :: 0 :: 0 :: Γ) (fun i e => p i (e.1, e.2.1, e.2.2.2)) := by
  obtain ⟨φ, w0, h2⟩ := h
  refine ⟨φ.ren (ush Γ.length), w0, fun w hw i d e => ?_⟩
  rw [sat_ren ush_inj, val_ush (ctx d (0 :: 0 :: Γ) (e.1, e.2.1, e.2.2.2))]
  · exact h2 w hw i d _
  · intro l hl
    have a : l ≠ Γ.length := by omega
    have b : l ≠ Γ.length + 1 := by omega
    have c : l ≠ Γ.length + 1 + 1 := by omega
    simp [ctx, a, b, c]
  · intro l hl
    have a : l + 1 ≠ Γ.length := by omega
    by_cases hh : l = Γ.length
    · simp [ctx, hh]
    · by_cases h3 : l = Γ.length + 1
      · simp [ctx, h3]
      · simp [ctx, hh, h3, a, ctx_ge d Γ _ l hl, ctx_ge d Γ _ (l+1) (by omega)]

theorem UTm.fn {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UTm par Γ f) : UF E par Γ f :=
  Un.eq UTm.v0 h.vs
theorem UF.vs {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UF E par Γ f) :
    UF E par (0 :: Γ) (fun i e => f i e.2) := Un.wk1 h
theorem UF.v0 {Γ} : UF (U := U) E par (0 :: Γ) (fun _ e => e.1) := UTm.v0.fn
theorem UF.v1 {Γ} : UF (U := U) E par (0 :: 0 :: Γ) (fun _ e => e.2.1) := UF.v0.vs
theorem UF.v2 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: Γ) (fun _ e => e.2.2.1) := UF.v1.vs
theorem UF.v3 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: Γ) (fun _ e => e.2.2.2.1) := UF.v2.vs
theorem UF.v4 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: 0 :: Γ) (fun _ e => e.2.2.2.2.1) :=
  UF.v3.vs
theorem UF.v5 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: Γ)
    (fun _ e => e.2.2.2.2.2.1) := UF.v4.vs
theorem UF.v6 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: Γ)
    (fun _ e => e.2.2.2.2.2.2.1) := UF.v5.vs
theorem UF.v7 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: Γ)
    (fun _ e => e.2.2.2.2.2.2.2.1) := UF.v6.vs
theorem UF.v8 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: Γ)
    (fun _ e => e.2.2.2.2.2.2.2.2.1) := UF.v7.vs
theorem UF.v9 {Γ} : UF (U := U) E par (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: Γ)
    (fun _ e => e.2.2.2.2.2.2.2.2.2.1) := UF.v8.vs
theorem UF.a2 {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UF E par Γ f) :
    UF E par (0 :: 0 :: Γ) (fun i e => f i e.2.2) := h.vs.vs
theorem UF.a3 {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UF E par Γ f) :
    UF E par (0 :: 0 :: 0 :: Γ) (fun i e => f i e.2.2.2) := h.vs.vs.vs
theorem UF.a4 {Γ} {f : ∀ i, Env (U i) Γ → U i} (h : UF E par Γ f) :
    UF E par (0 :: 0 :: 0 :: 0 :: Γ) (fun i e => f i e.2.2.2.2) := h.vs.vs.vs.vs

theorem Un.sub {Γ} {f : ∀ i, Env (U i) Γ → U i} {p : ∀ i, U i → Env (U i) Γ → Prop}
    (hf : UF E par Γ f) (hp : Un E par (0 :: Γ) (fun i e => p i e.1 e.2)) :
    Un E par Γ (fun i e => p i (f i e) e) :=
  (Un.ex (q := fun i x e => x = f i e ∧ p i x e) (Un.and hf hp)).congr fun i e => by simp
theorem Un.memF {Γ} {f g : ∀ i, Env (U i) Γ → U i} (hf : UF E par Γ f) (hg : UF E par Γ g) :
    Un E par Γ (fun i e => E i (f i e) (g i e)) :=
  Un.sub (p := fun i x e => E i x (g i e)) hf
    (Un.sub (p := fun i y (e : Env (U i) (0 :: Γ)) => E i e.1 y) hg.vs (Un.mem UTm.v0.vs UTm.v0))
theorem Un.eqF {Γ} {f g : ∀ i, Env (U i) Γ → U i} (hf : UF E par Γ f) (hg : UF E par Γ g) :
    Un E par Γ (fun i e => f i e = g i e) :=
  Un.sub (p := fun i x e => x = g i e) hf
    (Un.sub (p := fun i y (e : Env (U i) (0 :: Γ)) => e.1 = y) hg.vs (Un.eq UTm.v0.vs UTm.v0))
theorem Un.neF {Γ} {f g : ∀ i, Env (U i) Γ → U i} (hf : UF E par Γ f) (hg : UF E par Γ g) :
    Un E par Γ (fun i e => f i e ≠ g i e) := (Un.eqF hf hg).not
/-- Parameters, when allowed. -/
theorem UF.cst {Γ} (c : ∀ i, U i) : UF E True Γ (fun i _ => c i) :=
  UTm.fn (.inl ⟨trivial, c, fun _ _ => rfl⟩)
end

syntax (name := unStep) "un_step" : tactic
macro_rules | `(tactic| un_step) => `(tactic| with_reducible apply UF.cst)
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | (show UF _ _ _ _; assumption) | (apply UF.vs; assumption) | (apply UF.a2; assumption)
  | (apply UF.a3; assumption) | (apply UF.a4; assumption))
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply UF.v0 | apply UF.v1 | apply UF.v2 | apply UF.v3 | apply UF.v4 | apply UF.v5
  | apply UF.v6 | apply UF.v7 | apply UF.v8 | apply UF.v9)
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply Un.prop | apply Un.memF | apply Un.eqF | apply Un.neF | apply Un.not | apply Un.and
  | apply Un.or | apply Un.iff | apply Un.all | apply Un.ex | apply Un.imp)
/-- Finds a defining formula. -/
macro "undef" : tactic => `(tactic| (repeat' un_step))
end IZ
