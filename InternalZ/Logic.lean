/-
First-order logic with a binary relation symbol `∈`, equality, constants and unary function
symbols: natural deduction, soundness, and Gödel's completeness theorem for countable
languages.  Variables are de Bruijn indices.
-/
import InternalZ.Syntax
namespace IZ.FOL
universe u

/-- A countable language: constants `C` and unary function symbols `G`. -/
structure Lang where
  C : Type
  G : Type
  eC : C → Nat
  eG : G → Nat
  eC_inj : ∀ a b, eC a = eC b → a = b
  eG_inj : ∀ a b, eG a = eG b → a = b

inductive Term (L : Lang) where
  | var (n : Nat)
  | con (c : L.C)
  | app (g : L.G) (t : Term L)
inductive Fml (L : Lang) where
  | mem (s t : Term L)
  | eq (s t : Term L)
  | fls
  | imp (p q : Fml L)
  | all (p : Fml L)

/-- `x, v 0, v 1, …` -/
def cons {A : Type u} (x : A) (v : Nat → A) : Nat → A
  | 0 => x
  | n+1 => v n
@[simp] theorem cons_zero {A : Type u} (x : A) (v) : cons x v 0 = x := rfl
@[simp] theorem cons_succ {A : Type u} (x : A) (v n) : cons x v (n+1) = v n := rfl

variable {L : Lang}
def Term.sub (σ : Nat → Term L) : Term L → Term L
  | .var n => σ n
  | .con c => .con c
  | .app g t => .app g (t.sub σ)
/-- The shift substitution. -/
def sh : Nat → Term L := fun n => .var (n+1)
def up (σ : Nat → Term L) : Nat → Term L := cons (.var 0) fun n => (σ n).sub sh
def Fml.sub : (Nat → Term L) → Fml L → Fml L
  | σ, .mem s t => .mem (s.sub σ) (t.sub σ)
  | σ, .eq s t => .eq (s.sub σ) (t.sub σ)
  | _, .fls => .fls
  | σ, .imp p q => .imp (p.sub σ) (q.sub σ)
  | σ, .all p => .all (p.sub (up σ))
/-- `p[t]`: replace variable `0` by `t`. -/
def Fml.inst (p : Fml L) (t : Term L) : Fml L := p.sub (cons t .var)
def Fml.neg (p : Fml L) : Fml L := .imp p .fls

theorem Term.sub_sub (σ τ : Nat → Term L) (t : Term L) :
    (t.sub σ).sub τ = t.sub fun n => (σ n).sub τ := by
  induction t with
  | var => rfl
  | con => rfl
  | app g t ih => simp only [Term.sub, ih]
theorem Term.sub_var (t : Term L) : t.sub .var = t := by
  induction t with
  | var => rfl
  | con => rfl
  | app g t ih => simp only [Term.sub, ih]
theorem up_comp (σ τ : Nat → Term L) :
    (fun n => (up σ n).sub (up τ)) = up fun n => (σ n).sub τ := by
  funext n; cases n with
  | zero => rfl
  | succ n => simp only [up, cons_succ, Term.sub_sub]; rfl
theorem up_var : up (.var : Nat → Term L) = .var := by
  funext n; cases n <;> rfl
theorem Fml.sub_sub (p : Fml L) : ∀ σ τ : Nat → Term L,
    (p.sub σ).sub τ = p.sub fun n => (σ n).sub τ := by
  induction p with
  | mem => intro σ τ; simp only [Fml.sub, Term.sub_sub]
  | eq => intro σ τ; simp only [Fml.sub, Term.sub_sub]
  | fls => intro σ τ; rfl
  | imp p q hp hq => intro σ τ; simp only [Fml.sub, hp, hq]
  | all p hp => intro σ τ; simp only [Fml.sub, hp, up_comp]
theorem Fml.sub_var (p : Fml L) : p.sub .var = p := by
  induction p with
  | mem => simp only [Fml.sub, Term.sub_var]
  | eq => simp only [Fml.sub, Term.sub_var]
  | fls => rfl
  | imp p q hp hq => simp only [Fml.sub, hp, hq]
  | all p hp => simp only [Fml.sub, up_var, hp]
theorem Fml.up_inst (p : Fml L) (σ : Nat → Term L) (t : Term L) :
    (p.sub (up σ)).inst t = p.sub (cons t σ) := by
  rw [Fml.inst, Fml.sub_sub]; congr; funext n
  cases n with
  | zero => rfl
  | succ n =>
    show ((σ n).sub sh).sub _ = σ n
    rw [Term.sub_sub]; exact Term.sub_var _

/-- Natural deduction from a theory `T`.  The axioms of `T` may have free variables, which
are read as universally quantified: every substitution instance may be used. -/
inductive Prf (T : Fml L → Prop) : List (Fml L) → Fml L → Prop where
  | thy {Γ p} (σ : Nat → Term L) : T p → Prf T Γ (p.sub σ)
  | hyp {Γ p} : p ∈ Γ → Prf T Γ p
  | impI {Γ p q} : Prf T (p :: Γ) q → Prf T Γ (.imp p q)
  | impE {Γ p q} : Prf T Γ (.imp p q) → Prf T Γ p → Prf T Γ q
  | raa {Γ p} : Prf T (p.neg :: Γ) .fls → Prf T Γ p
  | allI {Γ p} : Prf T (Γ.map (Fml.sub sh)) p → Prf T Γ (.all p)
  | allE {Γ p} (t : Term L) : Prf T Γ (.all p) → Prf T Γ (p.inst t)
  | refl {Γ} (t : Term L) : Prf T Γ (.eq t t)
  | eqE {Γ s t} (p : Fml L) : Prf T Γ (.eq s t) → Prf T Γ (p.inst s) → Prf T Γ (p.inst t)

/-- `T` proves `p`. -/
def Proves (T : Fml L → Prop) (p : Fml L) : Prop := Prf T [] p
/-- `T` is consistent. -/
def Con (T : Fml L → Prop) : Prop := ¬ Proves T .fls

section
variable {T : Fml L → Prop}
theorem Prf.weak {Γ p} (h : Prf T Γ p) : ∀ {Δ}, (∀ q, q ∈ Γ → q ∈ Δ) → Prf T Δ p := by
  induction h with
  | thy σ h => intro _ _; exact .thy σ h
  | hyp h => intro _ hs; exact .hyp (hs _ h)
  | impI _ ih => intro _ hs; exact .impI (ih fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .head _
      · exact .tail _ (hs q hq))
  | impE _ _ ih1 ih2 => intro _ hs; exact .impE (ih1 hs) (ih2 hs)
  | raa _ ih => intro _ hs; exact .raa (ih fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .head _
      · exact .tail _ (hs q hq))
  | allI _ ih => intro _ hs; exact .allI (ih fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact List.mem_map.2 ⟨r, hs r hr, rfl⟩)
  | allE t _ ih => intro _ hs; exact .allE t (ih hs)
  | refl t => intro _ _; exact .refl t
  | eqE p _ _ ih1 ih2 => intro _ hs; exact .eqE p (ih1 hs) (ih2 hs)

theorem inst_sub (p : Fml L) (t : Term L) (σ : Nat → Term L) :
    (p.inst t).sub σ = (p.sub (up σ)).inst (t.sub σ) := by
  rw [Fml.up_inst, Fml.inst, Fml.sub_sub]; congr; funext n; cases n <;> rfl

theorem Prf.sub {Γ p} (h : Prf T Γ p) : ∀ σ, Prf T (Γ.map (Fml.sub σ)) (p.sub σ) := by
  induction h with
  | thy τ h => intro σ; rw [Fml.sub_sub]; exact .thy _ h
  | hyp h => intro σ; exact .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
  | impI _ ih => intro σ; exact .impI (ih σ)
  | impE _ _ ih1 ih2 => intro σ; exact .impE (ih1 σ) (ih2 σ)
  | raa _ ih => intro σ; exact .raa (ih σ)
  | @allI Γ p _ ih =>
    intro σ
    refine .allI ?_
    have := ih (up σ)
    have e : (Γ.map (Fml.sub sh)).map (Fml.sub (up σ)) = (Γ.map (Fml.sub σ)).map (Fml.sub sh) := by
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro q _
      show (q.sub sh).sub (up σ) = (q.sub σ).sub sh
      rw [Fml.sub_sub, Fml.sub_sub]; rfl
    rw [e] at this; exact this
  | allE t _ ih => intro σ; rw [inst_sub]; exact .allE _ (ih σ)
  | refl t => intro σ; exact .refl _
  | eqE p _ _ ih1 ih2 =>
    intro σ; rw [inst_sub]
    exact .eqE _ (ih1 σ) (by rw [← inst_sub]; exact ih2 σ)
end

/-! ### Semantics and soundness -/
structure Strc (L : Lang) (U : Type u) where
  con : L.C → U
  app : L.G → U → U
  mem : U → U → Prop

section
variable {U : Type u} (M : Strc L U)
@[simp] def Term.val (v : Nat → U) : Term L → U
  | .var n => v n
  | .con c => M.con c
  | .app g t => M.app g (t.val v)
@[simp] def Fml.sat : (Nat → U) → Fml L → Prop
  | v, .mem s t => M.mem (s.val M v) (t.val M v)
  | v, .eq s t => s.val M v = t.val M v
  | _, .fls => False
  | v, .imp p q => p.sat v → q.sat v
  | v, .all p => ∀ x, p.sat (cons x v)

theorem Term.val_sub (σ : Nat → Term L) (v : Nat → U) (t : Term L) :
    (t.sub σ).val M v = t.val M fun n => (σ n).val M v := by
  induction t with
  | var => rfl
  | con => rfl
  | app g t ih => simp only [Term.sub, Term.val, ih]
theorem Fml.sat_sub (p : Fml L) : ∀ (σ : Nat → Term L) (v : Nat → U),
    (p.sub σ).sat M v ↔ p.sat M fun n => (σ n).val M v := by
  induction p with
  | mem => intro σ v; simp only [Fml.sub, Fml.sat, Term.val_sub]
  | eq => intro σ v; simp only [Fml.sub, Fml.sat, Term.val_sub]
  | fls => intro σ v; exact Iff.rfl
  | imp p q hp hq => intro σ v; simp only [Fml.sub, Fml.sat, hp, hq]
  | all p hp =>
    intro σ v; simp only [Fml.sub, Fml.sat, hp]
    refine forall_congr' fun x => ?_
    have : (fun n => (up σ n).val M (cons x v)) = cons x fun n => (σ n).val M v := by
      funext n; cases n with
      | zero => rfl
      | succ n => simp only [up, cons_succ, Term.val_sub]; rfl
    rw [this]
theorem Fml.sat_inst (p : Fml L) (t : Term L) (v : Nat → U) :
    (p.inst t).sat M v ↔ p.sat M (cons (t.val M v) v) := by
  rw [Fml.inst, Fml.sat_sub]
  have : (fun n => (cons t .var n : Term L).val M v) = cons (t.val M v) v := by
    funext n; cases n <;> rfl
  rw [this]

/-- `M` is a model of `T`. -/
def Models (T : Fml L → Prop) : Prop := ∀ p, T p → ∀ v, p.sat M v

theorem sound {T : Fml L → Prop} (hT : Models M T) {Γ p} (h : Prf T Γ p) :
    ∀ v : Nat → U, (∀ q, q ∈ Γ → q.sat M v) → p.sat M v := by
  induction h with
  | thy σ h => intro v _; rw [Fml.sat_sub]; exact hT _ h _
  | hyp h => intro v hv; exact hv _ h
  | impI _ ih => 
      intro v hv hp; refine ih v fun q hq => ?_
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact hv q hq
  | impE _ _ ih1 ih2 => intro v hv; exact ih1 v hv (ih2 v hv)
  | raa _ ih => 
      intro v hv; refine Classical.byContradiction fun hn => ih v fun q hq => ?_
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hn
      · exact hv q hq
  | allI _ ih => 
      intro v hv x; refine ih _ fun q hq => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      rw [Fml.sat_sub]; exact hv r hr
  | allE t _ ih => intro v hv; rw [Fml.sat_inst]; exact ih v hv _
  | refl t => intro v _; rfl
  | eqE p _ _ ih1 ih2 =>
    intro v hv
    have h1 := ih1 v hv; have h2 := ih2 v hv
    rw [Fml.sat_inst] at *; rw [← show _ = _ from h1]; exact h2
end

/-! ### Enumeration of the formulas -/
def pr (a b : Nat) : Nat := (a+b)*(a+b) + a
theorem pr_inj {a b c d : Nat} (h : pr a b = pr c d) : a = c ∧ b = d := by
  have key : ∀ {a b c d : Nat}, a+b < c+d → pr a b < pr c d := fun {a b c d} h => by
    have := Nat.mul_le_mul (show a+b+1 ≤ c+d from h) (show a+b+1 ≤ c+d from h)
    have e : (a+b+1)*(a+b+1) = (a+b)*(a+b) + 2*(a+b) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    unfold pr; omega
  rcases Nat.lt_trichotomy (a+b) (c+d) with h1 | h1 | h1
  · have := key h1; omega
  · unfold pr at h; rw [h1] at h; omega
  · have := key h1; omega
def Term.enc : Term L → Nat
  | .var n => pr 0 n
  | .con c => pr 1 (L.eC c)
  | .app g t => pr 2 (pr (L.eG g) t.enc)
theorem Term.enc_inj : ∀ s t : Term L, s.enc = t.enc → s = t := by
  intro s; induction s with
  | var n => intro t h; cases t <;> have h := pr_inj h <;> simp_all
  | con c =>
    intro t h; cases t <;> have h := pr_inj h
    · simp at h
    · rw [L.eC_inj _ _ h.2]
    · simp at h
  | app g s ih =>
    intro t h; cases t <;> have h := pr_inj h
    · simp at h
    · simp at h
    · have h2 := pr_inj h.2; rw [L.eG_inj _ _ h2.1, ih _ h2.2]
def Fml.enc : Fml L → Nat
  | .mem s t => pr 0 (pr s.enc t.enc)
  | .eq s t => pr 1 (pr s.enc t.enc)
  | .fls => pr 2 0
  | .imp p q => pr 3 (pr p.enc q.enc)
  | .all p => pr 4 p.enc
theorem Fml.enc_inj : ∀ p q : Fml L, p.enc = q.enc → p = q := by
  intro p; induction p with
  | mem s t =>
    intro q h; cases q <;> have h := pr_inj h <;> simp at h
    have h2 := pr_inj h; rw [Term.enc_inj _ _ h2.1, Term.enc_inj _ _ h2.2]
  | eq s t =>
    intro q h; cases q <;> have h := pr_inj h <;> simp at h
    have h2 := pr_inj h; rw [Term.enc_inj _ _ h2.1, Term.enc_inj _ _ h2.2]
  | fls => intro q h; cases q <;> have h := pr_inj h <;> simp at h; rfl
  | imp p q hp hq =>
    intro r h; cases r <;> have h := pr_inj h <;> simp at h
    have h2 := pr_inj h; rw [hp _ h2.1, hq _ h2.2]
  | all p hp =>
    intro r h; cases r <;> have h := pr_inj h <;> simp at h
    rw [hp _ h]
theorem enum_ex : ∃ f : Nat → Fml L, ∀ p, ∃ n, f n = p := by
  refine ⟨fun n => open Classical in if h : ∃ p : Fml L, p.enc = n then h.choose else .fls,
    fun p => ⟨p.enc, ?_⟩⟩
  have h : ∃ q : Fml L, q.enc = p.enc := ⟨p, rfl⟩
  simp only [h, dite_true]; exact Fml.enc_inj _ _ h.choose_spec

/-! ### Free variables -/
/-- All variables of the term are `< n`. -/
def Term.bd : Term L → Nat
  | .var n => n+1
  | .con _ => 0
  | .app _ t => t.bd
/-- All free variables of the formula are `< n`. -/
def Fml.bd : Fml L → Nat
  | .mem s t => max s.bd t.bd
  | .eq s t => max s.bd t.bd
  | .fls => 0
  | .imp p q => max p.bd q.bd
  | .all p => p.bd - 1
theorem Term.sub_congr {σ τ : Nat → Term L} (t : Term L) (h : ∀ n, n < t.bd → σ n = τ n) :
    t.sub σ = t.sub τ := by
  induction t with
  | var n => exact h n (Nat.lt_succ_self n)
  | con => rfl
  | app g t ih => simp only [Term.sub]; rw [ih h]
theorem Fml.sub_congr (p : Fml L) : ∀ {σ τ : Nat → Term L}, (∀ n, n < p.bd → σ n = τ n) →
    p.sub σ = p.sub τ := by
  induction p with
  | mem s t | eq s t =>
    intro σ τ h; simp only [Fml.bd] at h
    simp only [Fml.sub]
    rw [s.sub_congr fun n hn => h n (by omega), t.sub_congr fun n hn => h n (by omega)]
  | fls => intro _ _ _; rfl
  | imp p q hp hq =>
    intro σ τ h; simp only [Fml.bd] at h
    simp only [Fml.sub]
    rw [hp fun n hn => h n (by omega), hq fun n hn => h n (by omega)]
  | all p hp =>
    intro σ τ h; simp only [Fml.bd] at h
    simp only [Fml.sub]
    rw [hp fun n hn => ?_]
    cases n with
    | zero => rfl
    | succ n => simp only [up, cons_succ]; rw [h n (by omega)]
def bdl (Γ : List (Fml L)) : Nat := Γ.foldr (fun p n => max p.bd n) 0
theorem le_bdl {Γ : List (Fml L)} {p} (h : p ∈ Γ) : p.bd ≤ bdl Γ := by
  induction Γ with
  | nil => cases h
  | cons q Γ ih =>
    simp only [bdl, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

section
variable {T : Fml L → Prop}
/-- Generalization on a fresh variable. -/
theorem Prf.gen {Γ : List (Fml L)} {p : Fml L} {m : Nat} (hm : ∀ q, q ∈ Γ → q.bd ≤ m)
    (hp : p.all.bd ≤ m) (h : Prf T Γ (p.inst (.var m))) : Prf T Γ p.all := by
  let σ : Nat → Term L := fun n => if n = m then .var 0 else .var (n+1)
  have h1 := h.sub σ
  have e1 : Γ.map (Fml.sub σ) = Γ.map (Fml.sub sh) := List.map_congr_left fun q hq =>
    q.sub_congr fun n hn => by
      have := hm q hq
      have : n ≠ m := by omega
      simp only [σ, this, ite_false, sh]
  have e2 : (p.inst (.var m)).sub σ = p := by
    rw [Fml.inst, Fml.sub_sub]
    refine Eq.trans (p.sub_congr fun n hn => ?_) p.sub_var
    cases n with
    | zero => show σ m = _; simp only [σ, ite_true]
    | succ n =>
      simp only [Fml.bd] at hp
      have : n ≠ m := by omega
      show σ n = _; simp only [σ, this, ite_false]
  rw [e1, e2] at h1
  exact .allI h1

/-! ### The Henkin construction -/
/-- If `p` is `¬ ∀ q`, a witness `¬ q[m]`. -/
def wit (m : Nat) : Fml L → List (Fml L)
  | .imp (.all q) .fls => [(q.inst (.var m)).neg]
  | _ => []
open Classical in
noncomputable def stage (T : Fml L → Prop) (f : Nat → Fml L) : Nat → List (Fml L)
  | 0 => []
  | n+1 =>
    if Prf T (f n :: stage T f n) .fls then stage T f n
    else wit (bdl (f n :: stage T f n)) (f n) ++ f n :: stage T f n

theorem wit_con {m : Nat} {p : Fml L} {Γ : List (Fml L)} (hm : ∀ q, q ∈ Γ → q.bd ≤ m)
    (hp : p ∈ Γ) (h : ¬ Prf T Γ .fls) : ¬ Prf T (wit m p ++ Γ) .fls := by
  unfold wit; split
  · rename_i q
    intro h1
    have hb : q.all.bd ≤ m := by
      have := hm _ hp; simp only [Fml.bd] at this ⊢; omega
    exact h (.impE (.hyp hp) (.gen hm hb (.raa h1)))
  · exact h
theorem stage_con (h : Con T) (f : Nat → Fml L) : ∀ n, ¬ Prf T (stage T f n) .fls
  | 0 => h
  | n+1 => by
    unfold stage; split
    · exact stage_con h f n
    · rename_i h1; exact wit_con (fun q hq => le_bdl hq) (.head _) h1
theorem stage_succ (f : Nat → Fml L) (n) : ∀ q, q ∈ stage T f n → q ∈ stage T f (n+1) := by
  intro q hq; simp only [stage]; split
  · exact hq
  · exact List.mem_append_right _ (.tail _ hq)
theorem stage_mono (f : Nat → Fml L) {n m} (h : n ≤ m) : ∀ q, q ∈ stage T f n → q ∈ stage T f m := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun q hq => stage_succ f _ q (ih q hq)

/-- Provability from the completed theory. -/
def Om (T : Fml L → Prop) (f : Nat → Fml L) (p : Fml L) : Prop := ∃ n, Prf T (stage T f n) p
variable {f : Nat → Fml L}
theorem Om.map {p q : Fml L} (h : Om T f p) (k : ∀ Γ, Prf T Γ p → Prf T Γ q) : Om T f q := by
  obtain ⟨n, h⟩ := h; exact ⟨n, k _ h⟩
theorem Om.map2 {p q r : Fml L} (h : Om T f p) (h' : Om T f q)
    (k : ∀ Γ, Prf T Γ p → Prf T Γ q → Prf T Γ r) : Om T f r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨max n m, k _ (h.weak (stage_mono f (Nat.le_max_left _ _)))
    (h'.weak (stage_mono f (Nat.le_max_right _ _)))⟩
theorem Om.con (h : Con T) : ¬ Om T f .fls := fun ⟨n, h'⟩ => stage_con h f n h'

variable (hf : ∀ p, ∃ n, f n = p) (hT : Con T)
include hf hT
theorem Om.em (p : Fml L) : (∃ n, p ∈ stage T f n) ∨ Om T f p.neg := by
  obtain ⟨n, rfl⟩ := hf p
  by_cases h : Prf T (f n :: stage T f n) .fls
  · exact .inr ⟨n, .impI h⟩
  · refine .inl ⟨n+1, ?_⟩
    simp only [stage, h, ite_false]; exact List.mem_append_right _ (.head _)
theorem Om.imp (p q : Fml L) : Om T f (.imp p q) ↔ (Om T f p → Om T f q) := by
  constructor
  · exact fun h h' => h.map2 h' fun _ a b => .impE a b
  · intro h
    rcases Om.em hf hT p with ⟨n, h1⟩ | h1
    · exact (h ⟨n, .hyp h1⟩).map fun _ a => .impI (a.weak fun _ h => .tail _ h)
    · exact h1.map fun _ a => .impI (.raa (.impE (a.weak fun _ h => .tail _ (.tail _ h))
        (.hyp (.tail _ (.head _)))))
theorem Om.all (p : Fml L) : Om T f p.all ↔ ∀ t, Om T f (p.inst t) := by
  constructor
  · exact fun h t => h.map fun _ a => .allE t a
  · intro h
    rcases Om.em hf hT p.all.neg with ⟨k, h1⟩ | h1
    · obtain ⟨n, hn⟩ := hf p.all.neg
      exfalso
      have hc : ¬ Prf T (f n :: stage T f n) .fls := fun hh => by
        rw [hn] at hh
        exact Om.con (f := f) hT (Om.map2 ⟨n, .impI hh⟩ ⟨k, .hyp h1⟩ fun _ a b => .impE a b)
      have : (p.inst (.var (bdl (f n :: stage T f n)))).neg ∈ stage T f (n+1) := by
        simp only [stage, hc, ite_false]; apply List.mem_append_left
        generalize bdl _ = m
        rw [hn]; exact .head _
      exact Om.con (f := f) hT ((h _).map2 ⟨n+1, .hyp this⟩ fun _ a b => .impE b a)
    · exact h1.map fun _ a => .raa (.impE (a.weak fun _ h => .tail _ h) (.hyp (.head _)))

omit hf hT
theorem Om.symm {s t : Term L} (h : Om T f (.eq s t)) : Om T f (.eq t s) := h.map fun Γ a => by
  have := Prf.eqE (.eq (.var 0) (s.sub sh)) a (by
    have : (Fml.eq (.var 0) (s.sub sh)).inst s = .eq s s := by
      simp only [Fml.inst, Fml.sub, Term.sub_sub]; exact congrArg _ s.sub_var
    rw [this]; exact .refl s)
  have e : (Fml.eq (.var 0) (s.sub sh)).inst t = .eq t s := by
    simp only [Fml.inst, Fml.sub, Term.sub_sub]; exact congrArg _ s.sub_var
  rw [e] at this; exact this
/-- Replacement of equals in a formula with one marked variable. -/
theorem Om.rw' {s t : Term L} (p : Fml L) (h : Om T f (.eq s t)) (h' : Om T f (p.inst s)) :
    Om T f (p.inst t) := h.map2 h' fun _ a b => .eqE p a b
theorem sh_inst (r t : Term L) : (r.sub sh).sub (cons t .var) = r := by
  rw [Term.sub_sub]; exact r.sub_var
theorem Om.trans {r s t : Term L} (h : Om T f (.eq r s)) (h' : Om T f (.eq s t)) :
    Om T f (.eq r t) := by
  have := h'.rw' (.eq (r.sub sh) (.var 0)) (by
    simp only [Fml.inst, Fml.sub, sh_inst]; exact h)
  simp only [Fml.inst, Fml.sub, sh_inst] at this; exact this
theorem Om.mem {s s' t t' : Term L} (h : Om T f (.eq s s')) (h' : Om T f (.eq t t'))
    (hh : Om T f (.mem s t)) : Om T f (.mem s' t') := by
  have h1 := h.rw' (.mem (.var 0) (t.sub sh)) (by
    simp only [Fml.inst, Fml.sub, sh_inst]; exact hh)
  have h2 := h'.rw' (.mem (s'.sub sh) (.var 0)) (by
    simp only [Fml.inst, Fml.sub, sh_inst] at *; exact h1)
  simp only [Fml.inst, Fml.sub, sh_inst] at h2; exact h2
theorem Om.app (g : L.G) {s t : Term L} (h : Om T f (.eq s t)) :
    Om T f (.eq (.app g s) (.app g t)) := by
  have := h.rw' (.eq (.app g (s.sub sh)) (.app g (.var 0))) (by
    simp only [Fml.inst, Fml.sub, Term.sub, sh_inst]; exact ⟨0, .refl _⟩)
  simp only [Fml.inst, Fml.sub, Term.sub, sh_inst] at this; exact this

variable (T f) in
def tset : Setoid (Term L) where
  r s t := Om T f (.eq s t)
  iseqv := ⟨fun t => ⟨0, .refl t⟩, Om.symm, Om.trans⟩
variable (T f) in
/-- The term model. -/
def tmod : Strc L (Quotient (tset T f)) where
  con c := Quotient.mk _ (.con c)
  app g := Quotient.lift (fun t => Quotient.mk _ (.app g t)) fun _ _ h => Quotient.sound (Om.app g h)
  mem := Quotient.lift₂ (fun s t => Om T f (.mem s t)) fun _ _ _ _ h h' =>
    propext ⟨Om.mem h h', Om.mem (Om.symm h) (Om.symm h')⟩
theorem tmod_val (σ : Nat → Term L) (t : Term L) :
    t.val (tmod T f) (fun n => Quotient.mk _ (σ n)) = Quotient.mk _ (t.sub σ) := by
  induction t with
  | var => rfl
  | con => rfl
  | app g t ih => simp only [Term.val, ih]; rfl
include hf hT in
theorem truth (p : Fml L) : ∀ σ : Nat → Term L,
    p.sat (tmod T f) (fun n => Quotient.mk _ (σ n)) ↔ Om T f (p.sub σ) := by
  induction p with
  | mem s t => intro σ; simp only [Fml.sat, tmod_val]; exact Iff.rfl
  | eq s t =>
    intro σ; simp only [Fml.sat, tmod_val]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  | fls => intro σ; exact ⟨False.elim, Om.con hT⟩
  | imp p q hp hq => intro σ; simp only [Fml.sat, Fml.sub, hp, hq, Om.imp hf hT]
  | all p hp =>
    intro σ
    simp only [Fml.sat, Fml.sub]; rw [Om.all hf hT]
    have key : ∀ t, p.sat (tmod T f) (cons (Quotient.mk _ t) fun n => Quotient.mk _ (σ n)) ↔
        Om T f ((p.sub (up σ)).inst t) := fun t => by
      rw [Fml.up_inst, ← hp]
      have : (cons (Quotient.mk (tset T f) t) fun n => Quotient.mk _ (σ n)) =
          fun n => Quotient.mk (tset T f) (cons t σ n) := by funext n; cases n <;> rfl
      rw [this]
    exact ⟨fun h t => (key t).1 (h _), fun h x => by
      obtain ⟨t, rfl⟩ := Quotient.exists_rep x; exact (key t).2 (h t)⟩
end

/-- **Model existence**: a consistent theory has a model. -/
theorem model_ex {T : Fml L → Prop} (h : Con T) : ∃ (U : Type) (M : Strc L U), Nonempty U ∧ Models M T := by
  obtain ⟨f, hf⟩ := enum_ex (L := L)
  refine ⟨_, tmod T f, ⟨Quotient.mk _ (.var 0)⟩, fun p hp v => ?_⟩
  have : ∃ σ : Nat → Term L, v = fun n => Quotient.mk _ (σ n) :=
    ⟨fun n => (Quotient.exists_rep (v n)).choose,
      funext fun n => (Quotient.exists_rep (v n)).choose_spec.symm⟩
  obtain ⟨σ, rfl⟩ := this
  exact (truth hf h p σ).2 ⟨0, .thy σ hp⟩

/-- A theory is consistent if and only if it has a model. -/
theorem con_iff {T : Fml L → Prop} :
    Con T ↔ ∃ (U : Type) (M : Strc L U), Nonempty U ∧ Models M T :=
  ⟨model_ex, fun ⟨_, M, ⟨x⟩, hM⟩ h => sound M hM h (fun _ => x) (by simp)⟩

/-- **Completeness**: what holds in all models under all assignments is provable. -/
theorem complete {T : Fml L → Prop} {p : Fml L}
    (h : ∀ (U : Type) (M : Strc L U), Models M T → ∀ v, p.sat M v) : Proves T p := by
  apply Classical.byContradiction; intro hn
  -- Close `p` by adding the negation of its universal closure to the theory.
  let cl : Nat → Fml L → Fml L := fun n p => Nat.rec p (fun _ q => .all q) n
  have hcl : ∀ (U : Type) (M : Strc L U) n (v : Nat → U), (cl n p).sat M v →
      ∀ w : Nat → U, (∀ k, w (k+n) = v k) → p.sat M w := fun U M n => by
    induction n with
    | zero => intro v h w hw; have : w = v := funext hw; rw [this]; exact h
    | succ n ih =>
      intro v h w hw
      refine ih (cons (w n) v) (h (w n)) w fun k => ?_
      cases k with
      | zero => simp
      | succ k => rw [show k+1+n = k+(n+1) by omega]; exact hw k
  have hbd : ∀ n, (cl n p).bd = p.bd - n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show (cl n p).bd - 1 = _; rw [ih]; omega
  have back : ∀ n, Proves T (cl n p) → ∀ k, k ≤ n → Proves T (cl (n-k) p) := fun n h k => by
    induction k with
    | zero => exact fun _ => h
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [show n - k = (n-(k+1)) + 1 by omega] at h1
      have h1 : Proves T (.all (cl (n-(k+1)) p)) := h1
      have h2 := Prf.allE (.var 0) (h1.sub sh)
      rw [Fml.up_inst] at h2
      have : cons (.var 0) sh = (.var : Nat → Term L) := by funext n; cases n <;> rfl
      rw [this, Fml.sub_var] at h2; exact h2
  let c := cl p.bd p
  have hc : ∀ σ, c.sub σ = c := fun σ => by
    refine Eq.trans (Fml.sub_congr _ fun n hn => ?_) (Fml.sub_var _)
    rw [hbd] at hn; omega
  have hn' : ¬ Proves T c := fun hh => by
    have := back _ hh p.bd (Nat.le_refl _)
    rw [Nat.sub_self] at this; exact hn this
  have hcon : Con fun q => T q ∨ q = c.neg := by
    intro hh
    have key : ∀ {Γ q}, Prf (fun q => T q ∨ q = c.neg) Γ q → Prf T (Γ ++ [c.neg]) q := by
      intro Γ q h
      induction h with
      | thy σ h =>
        rcases h with h | rfl
        · exact .thy σ h
        · have : c.neg.sub σ = c.neg := by simp only [Fml.neg, Fml.sub, hc]
          rw [this]; exact .hyp (by simp)
      | hyp h => exact .hyp (List.mem_append_left _ h)
      | impI _ ih => exact .impI ih
      | impE _ _ ih1 ih2 => exact .impE ih1 ih2
      | raa _ ih => exact .raa ih
      | allI _ ih =>
        refine .allI ?_
        have : c.neg.sub sh = c.neg := by simp only [Fml.neg, Fml.sub, hc]
        rw [List.map_append, List.map_cons, List.map_nil, this]; exact ih
      | allE t _ ih => exact .allE t ih
      | refl t => exact .refl t
      | eqE p _ _ ih1 ih2 => exact .eqE p ih1 ih2
    exact hn' (.raa (key hh))
  obtain ⟨U, M, ⟨x⟩, hM⟩ := model_ex hcon
  refine hM _ (.inr rfl) (fun _ => x) ?_
  have hall : ∀ n v, (cl n p).sat M v := fun n => by
    induction n with
    | zero => exact h U M fun q hq => hM q (.inl hq)
    | succ n ih => exact fun v x => ih _
  exact hall _ _
end IZ.FOL
