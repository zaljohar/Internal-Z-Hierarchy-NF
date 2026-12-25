/-
Set theory with unrestricted Separation: first-order definability with parameters, without types.
The types in contexts and terms are not used here.
-/
import InternalZ.Direct.Shift
namespace IZ.Dir
universe u
variable {M : Type u} {E : M → M → Prop}

def FDef (E : M → M → Prop) (Γ : List Nat) (p : Env M Γ → Prop) : Prop :=
  ∃ (φ : Fm) (w : Nat → M), ∀ d e, φ.sat E (val (ctx d Γ e) w) ↔ p e
theorem _root_.IZ.Def.toF {Γ} {p : Env M Γ → Prop} (h : Def E Γ p) : FDef E Γ p :=
  let ⟨φ, w, _, _, h⟩ := h; ⟨φ, w, h⟩

section
variable [Nonempty M]
theorem FDef.congr {Γ} {p q : Env M Γ → Prop} (h : FDef E Γ p) (hpq : ∀ e, p e ↔ q e) : FDef E Γ q :=
  (funext fun e => propext (hpq e) : p = q) ▸ h
theorem FDef.mem {Γ i k} {f g : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g k) :
    FDef E Γ (fun e => E (f e) (g e)) := by
  obtain ⟨d0⟩ := ‹Nonempty M›
  obtain ⟨n, c, hn⟩ := hf.name d0 0
  obtain ⟨m, c', hm⟩ := hg.name d0 1
  let w : Nat → M := fun k => if k = 0 then c else c'
  refine ⟨.mem n m, w, fun d e => ?_⟩
  simp only [Fm.sat, (hn w (fun _ => i) rfl rfl).2, (hm w (fun _ => k) rfl rfl).2]
theorem FDef.eq {Γ i k} {f g : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g k) :
    FDef E Γ (fun e => f e = g e) := by
  obtain ⟨d0⟩ := ‹Nonempty M›
  obtain ⟨n, c, hn⟩ := hf.name d0 0
  obtain ⟨m, c', hm⟩ := hg.name d0 1
  let w : Nat → M := fun k => if k = 0 then c else c'
  refine ⟨.eq n m, w, fun d e => ?_⟩
  simp only [Fm.sat, (hn w (fun _ => i) rfl rfl).2, (hm w (fun _ => k) rfl rfl).2]
theorem FDef.imp {Γ} {p q : Env M Γ → Prop} (hp : FDef E Γ p) (hq : FDef E Γ q) :
    FDef E Γ (fun e => p e → q e) := by
  obtain ⟨φ, w, h2⟩ := hp
  obtain ⟨ψ, w', h2'⟩ := hq
  let W : Nat → M := fun k => if k % 2 = 0 then w (k/2) else w' (k/2)
  have a : ∀ k, W (2*k+0) = w k := fun k => by
    have e1 : (2*k+0) % 2 = 0 := by omega
    have e2 : (2*k+0) / 2 = k := by omega
    simp only [W, e1, e2, ite_true]
  have a' : ∀ k, W (2*k+1) = w' k := fun k => by
    have e1 : (2*k+1) % 2 ≠ 0 := by omega
    have e2 : (2*k+1) / 2 = k := by omega
    simp only [W, e1, e2, ite_false]
  refine ⟨.imp (φ.ren (side 0)) (ψ.ren (side 1)), W, fun d e => ?_⟩
  simp only [Fm.sat]
  rw [sat_ren side_inj, val_side _ _ _ (by omega) a, h2,
    sat_ren side_inj, val_side _ _ _ (by omega) a', h2']
theorem FDef.all {Γ} {q : M → Env M Γ → Prop} (h : FDef E (0 :: Γ) (fun e => q e.1 e.2)) :
    FDef E Γ (fun e => ∀ x, q x e) := by
  obtain ⟨φ, w, h2⟩ := h
  refine ⟨.all (2 * Γ.length) φ, w, fun d e => ?_⟩
  simp only [Fm.sat]
  refine forall_congr' fun x => ?_
  rw [val_upd, ← ctx_cons (i := 0)]; exact h2 d (x, e)
theorem FDef.prop {Γ} (P : Prop) : FDef E Γ (fun _ => P) := (Def.prop P).toF
theorem FDef.not {Γ} {p : Env M Γ → Prop} (hp : FDef E Γ p) : FDef E Γ (fun e => ¬ p e) :=
  hp.imp (.prop False)
theorem FDef.or {Γ} {p q : Env M Γ → Prop} (hp : FDef E Γ p) (hq : FDef E Γ q) :
    FDef E Γ (fun e => p e ∨ q e) := (hp.not.imp hq).congr fun e => by by_cases p e <;> simp_all
theorem FDef.and {Γ} {p q : Env M Γ → Prop} (hp : FDef E Γ p) (hq : FDef E Γ q) :
    FDef E Γ (fun e => p e ∧ q e) := (hp.imp hq.not).not.congr fun e => by by_cases p e <;> simp_all
theorem FDef.iff {Γ} {p q : Env M Γ → Prop} (hp : FDef E Γ p) (hq : FDef E Γ q) :
    FDef E Γ (fun e => p e ↔ q e) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem FDef.ex {Γ} {q : M → Env M Γ → Prop} (h : FDef E (0 :: Γ) (fun e => q e.1 e.2)) :
    FDef E Γ (fun e => ∃ x, q x e) :=
  (FDef.all (q := fun x e => ¬ q x e) h.not).not.congr fun e => by simp

/-- Substitution of terms in a definable relation. -/
theorem FDef.sub3 {R : M → M → M → Prop} (h : FDef E [0,0,0] (fun e => R e.1 e.2.1 e.2.2.1))
    {Γ i k l} {f g t : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g k) (ht : Tm Γ t l) :
    FDef E Γ (fun e => R (f e) (g e) (t e)) := by
  have h' : FDef E (0 :: 0 :: 0 :: Γ) (fun e => R e.1 e.2.1 e.2.2.1) := by
    obtain ⟨φ, w, h⟩ := h
    let r : Nat → Nat := fun n => if n % 2 = 0 then n + 2 * Γ.length else n
    have ri : ∀ a b, r a = r b → a = b := fun a b e => by
      simp only [r] at e; split at e <;> split at e <;> omega
    refine ⟨φ.ren r, w, fun d e => ?_⟩
    rw [sat_ren ri, ← h d (e.1, e.2.1, e.2.2.1, ⟨⟩)]
    have : (fun n => val (ctx d (0 :: 0 :: 0 :: Γ) e) w (r n)) = val (ctx d [0,0,0] (e.1, e.2.1, e.2.2.1, ⟨⟩)) w := by
      funext n; simp only [val, r]
      by_cases hn : n % 2 = 0
      · have a1 : (n + 2 * Γ.length) % 2 = 0 := by omega
        have a2 : (n + 2 * Γ.length) / 2 = n / 2 + Γ.length := by omega
        simp only [hn, ite_true, a1, a2]
        generalize n / 2 = l
        rcases l with _ | _ | _ | l
        all_goals try (simp only [ctx, List.length_cons, List.length_nil]; grind)
        rw [ctx_ge _ _ _ _ (by simp only [List.length_cons]; omega), ctx_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
      · simp only [hn, ite_false]
    rw [this]
  refine (FDef.ex (q := fun c e => ∃ b a, a = f e ∧ b = g e ∧ c = t e ∧ R a b c) (.ex
    (q := fun b (e : Env M (0 :: Γ)) => ∃ a, a = f e.2 ∧ b = g e.2 ∧ e.1 = t e.2 ∧ R a b e.1) (.ex
    (q := fun a (e : Env M (0 :: 0 :: Γ)) => a = f e.2.2 ∧ e.1 = g e.2.2 ∧ e.2.1 = t e.2.2 ∧ R a e.1 e.2.1)
    ((FDef.eq v0 hf.vs.vs.vs).and ((FDef.eq v1 hg.vs.vs.vs).and ((FDef.eq v2 ht.vs.vs.vs).and h')))))).congr fun e => ?_
  constructor
  · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩; exact h
  · exact fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩
theorem FDef.sub2 {R : M → M → Prop} (h : FDef E [0,0,0] (fun e => R e.1 e.2.1))
    {Γ i k} {f g : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g k) : FDef E Γ (fun e => R (f e) (g e)) :=
  FDef.sub3 (R := fun a b _ => R a b) h hf hg hg
end

syntax (name := foStep) "fo_step" : tactic
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible first
  | (show Tm _ _ _; assumption) | (show FDef _ _ _; assumption))
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply Tm.cst)
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible first
  | apply v0 | apply v1 | apply v2 | apply v3 | apply v4 | apply v5 | apply v6 | apply v7 | apply v8
  | apply v9 | apply v10 | apply v11)
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible first
  | apply FDef.prop | apply FDef.mem | apply FDef.eq | apply FDef.not | apply FDef.and | apply FDef.or
  | apply FDef.iff | apply FDef.all | apply FDef.ex | apply FDef.imp)
/-- Checks that a condition is first-order. -/
macro "fo" : tactic => `(tactic| ((repeat' fo_step) <;> exact 0))

section
variable [Nonempty M]
theorem FDef.srel {Γ i k l} {r a b : Env M Γ → M} (hr : Tm Γ r i) (ha : Tm Γ a k) (hb : Tm Γ b l) :
    FDef E Γ (fun e => SRel E (r e) (a e) (b e)) := .sub3 (R := SRel E) (by unfold SRel SPair; fo) hr ha hb
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply FDef.srel)
theorem FDef.sdesc {Γ i k} {a b : Env M Γ → M} (ha : Tm Γ a i) (hb : Tm Γ b k) :
    FDef E Γ (fun e => SDesc E (a e) (b e)) := .sub2 (R := SDesc E) (by unfold SDesc STrans; fo) ha hb
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply FDef.sdesc)
theorem FDef.emb {Γ i k l} {r a b : Env M Γ → M} (hr : Tm Γ r i) (ha : Tm Γ a k) (hb : Tm Γ b l) :
    FDef E Γ (fun e => Emb E (r e) (a e) (b e)) := by
  refine .sub3 (R := Emb E) (FDef.congr (p := fun (e : Env M [0,0,0]) => (∀ a b, SRel E e.1 a b → E a e.2.1 ∧ E b e.2.2.1) ∧
    (∀ a, E a e.2.1 → ∃ b, SRel E e.1 a b) ∧ ∀ a a' b b', SRel E e.1 a b → SRel E e.1 a' b' → (a = a' ↔ b = b'))
    (by fo) fun e => ?_) hr ha hb
  exact ⟨fun h => ⟨fun {_ _} => h.1 _ _, fun {_} => h.2.1 _, fun {_ _ _ _} => h.2.2 _ _ _ _⟩,
    fun h => ⟨fun _ _ => h.ty, fun _ => h.ex, fun _ _ _ _ => h.iff⟩⟩
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply FDef.emb)

theorem fsep (H : ∀ φ : Fm, ∀ (v : Nat → M) a, ∃ b, ∀ x, E x b ↔ E x a ∧ φ.sat E (upd v 0 x))
    {p : M → Prop} (h : FDef E [0] (fun e => p e.1)) (a : M) : ∃ b, ∀ x, E x b ↔ E x a ∧ p x := by
  obtain ⟨d⟩ := ‹Nonempty M›
  obtain ⟨φ, w, h2⟩ := h
  obtain ⟨b, h3⟩ := H φ (val (ctx d [] ⟨⟩) w) a
  refine ⟨b, fun x => (h3 x).trans (and_congr_right fun _ => ?_)⟩
  have e : upd (val (ctx d [] ⟨⟩) w) 0 x = val (ctx d [0] (x, ⟨⟩)) w :=
    (val_upd (ctx d [] ⟨⟩) w 0 x).trans (by rw [ctx_cons]; rfl)
  rw [e]; exact h2 d (x, ⟨⟩)
end
end IZ.Dir
