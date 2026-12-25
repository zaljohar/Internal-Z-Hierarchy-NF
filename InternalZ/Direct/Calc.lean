/-
Stratified definability over an arbitrary membership relation, and bounded comprehension in the
starting theory.
-/
import InternalZ.Def
import InternalZ.Direct.Theory
namespace IZ.Dir
open IZ
universe u
variable {M : Type u} {E : M → M → Prop}

theorem v0 {Γ : List Nat} {i0 : Nat} : Tm (K := M) (i0 :: Γ) (fun e => e.1) i0 := Tm.v0
theorem v1 {Γ : List Nat} {i0 i1 : Nat} : Tm (K := M) (i1 :: i0 :: Γ) (fun e => e.2.1) i0 := v0.vs
theorem v2 {Γ : List Nat} {i0 i1 i2 : Nat} : Tm (K := M) (i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.1) i0 := v1.vs
theorem v3 {Γ : List Nat} {i0 i1 i2 i3 : Nat} : Tm (K := M) (i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.1) i0 := v2.vs
theorem v4 {Γ : List Nat} {i0 i1 i2 i3 i4 : Nat} : Tm (K := M) (i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.1) i0 := v3.vs
theorem v5 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 : Nat} : Tm (K := M) (i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.1) i0 := v4.vs
theorem v6 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 i6 : Nat} : Tm (K := M) (i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.2.1) i0 := v5.vs
theorem v7 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 i6 i7 : Nat} : Tm (K := M) (i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.2.2.1) i0 := v6.vs
theorem v8 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 i6 i7 i8 : Nat} : Tm (K := M) (i8 :: i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.2.2.2.1) i0 := v7.vs
theorem v9 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 : Nat} : Tm (K := M) (i9 :: i8 :: i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.2.2.2.2.1) i0 := v8.vs
theorem v10 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 : Nat} : Tm (K := M) (i10 :: i9 :: i8 :: i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.2.2.2.2.2.1) i0 := v9.vs
theorem v11 {Γ : List Nat} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 : Nat} : Tm (K := M) (i11 :: i10 :: i9 :: i8 :: i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: Γ) (fun e => e.2.2.2.2.2.2.2.2.2.2.2.1) i0 := v10.vs

syntax (name := stStep) "st_step" : tactic
macro_rules | `(tactic| st_step) => `(tactic| with_reducible first
  | (show Tm _ _ _; assumption) | (show Def _ _ _; assumption))
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Tm.cst)
macro_rules | `(tactic| st_step) => `(tactic| with_reducible first
  | apply v0 | apply v1 | apply v2 | apply v3 | apply v4 | apply v5 | apply v6 | apply v7 | apply v8
  | apply v9 | apply v10 | apply v11)
macro_rules | `(tactic| st_step) => `(tactic| with_reducible first
  | apply Def.prop | apply Def.mem | apply Def.eq | apply Def.not | apply Def.and | apply Def.or
  | apply Def.iff | apply Def.all | apply Def.ex | apply Def.imp)
/-- Checks that a formula is stratified. -/
macro "st" : tactic => `(tactic| ((repeat' st_step) <;> exact 0))

section
variable [Nonempty M]
theorem Def.ne {Γ i} {f g : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g i) :
    Def E Γ (fun e => f e ≠ g e) := (Def.eq i hf hg).not
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.ne)
theorem Def.sub {Γ i} {f g : Env M Γ → M} (hf : Tm Γ f (i+1)) (hg : Tm Γ g (i+1)) :
    Def E Γ (fun e => ∀ z, E z (f e) → E z (g e)) :=
  Def.all i (q := fun z e => E z (f e) → E z (g e)) ((Def.mem v0 hf.vs).imp (Def.mem v0 hg.vs))
theorem Def.srel {Γ i} {r a b : Env M Γ → M} (hr : Tm Γ r (i+3)) (ha : Tm Γ a i) (hb : Tm Γ b i) :
    Def E Γ (fun e => SRel E (r e) (a e) (b e)) := by
  unfold SRel SPair
  have r1 := hr.vs (i := i+2)
  have a3 := ((ha.vs (i := i+2)).vs (i := i+1)).vs (i := i)
  have b3 := ((hb.vs (i := i+2)).vs (i := i+1)).vs (i := i)
  refine Def.ex (i+2) (q := fun p e => E p (r e) ∧ ∀ z, E z p ↔ (∀ w, E w z ↔ w = a e) ∨
    ∀ w, E w z ↔ w = a e ∨ w = b e) (Def.and (Def.mem v0 r1) ?_)
  refine Def.all (i+1) (q := fun z (e : Env M ((i+2) :: Γ)) => E z e.1 ↔ (∀ w, E w z ↔ w = a e.2) ∨
    ∀ w, E w z ↔ w = a e.2 ∨ w = b e.2) (Def.iff (Def.mem v0 v1) (Def.or ?_ ?_))
  · exact Def.all i (q := fun w (e : Env M ((i+1) :: (i+2) :: Γ)) => E w e.1 ↔ w = a e.2.2)
      (Def.iff (Def.mem v0 v1) (Def.eq i v0 a3))
  · exact Def.all i (q := fun w (e : Env M ((i+1) :: (i+2) :: Γ)) => E w e.1 ↔ w = a e.2.2 ∨ w = b e.2.2)
      (Def.iff (Def.mem v0 v1) (Def.or (Def.eq i v0 a3) (Def.eq i v0 b3)))
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.srel)

def rr (n : Nat) : Nat := if n % 2 = 0 then n + 2 else n
theorem rr_inj : ∀ x y, rr x = rr y → x = y := fun x y e => by
  simp only [rr] at e; split at e <;> split at e <;> omega
theorem rr_val {A : Type _} (c c' w : Nat → A) (hc : ∀ l, c' (l+1) = c l) :
    (fun n => val c' w (rr n)) = val c w := by
  funext n; simp only [val, rr]
  by_cases hn : n % 2 = 0
  · have a1 : (n+2) % 2 = 0 := by omega
    have a2 : (n+2)/2 = n/2+1 := by omega
    simp only [hn, ite_true, a1, a2, hc]
  · simp only [hn, ite_false]
theorem rr_if {α : Type _} (x y t d : α) (l : Nat) :
    (if l+1 = 2 then x else if l+1 = 1 then y else if l+1 = 0 then t else d) =
      if l = 1 then x else if l = 0 then y else d := by
  by_cases a : l = 1
  · simp [a]
  · by_cases b : l = 0
    · simp [b]
    · simp [a, b]

/-- Bounded comprehension for the shallow calculus, in any structure with stratified Separation. -/
theorem sep_def {T : M → Prop}
    (H : ∀ φ : Fm, φ.Stratified → ∀ (v : Nat → M) a, ∃ b, T b ∧ ∀ x, E x b ↔ E x a ∧ φ.sat E (upd v 0 x))
    (i : Nat) {p : M → Prop} (h : Def E [i] (fun e => p e.1)) (a : M) :
    ∃ b, T b ∧ ∀ x, E x b ↔ E x a ∧ p x := by
  obtain ⟨d⟩ := ‹Nonempty M›
  obtain ⟨φ, w, τ, h1, h2⟩ := h
  have hs : φ.Stratified := ⟨_, h1.toInt⟩
  obtain ⟨b, hb, h3⟩ := H φ hs (val (ctx d [] ⟨⟩) w) a
  refine ⟨b, hb, fun x => (h3 x).trans (and_congr_right fun _ => ?_)⟩
  have e : upd (val (ctx d [] ⟨⟩) w) 0 x = val (ctx d [i] (x, ⟨⟩)) w :=
    (val_upd (ctx d [] ⟨⟩) w 0 x).trans (by rw [ctx_cons]; rfl)
  rw [e]; exact h2 d (x, ⟨⟩)
end

section
variable {S : M → Prop} {j : M → M} (h : IsBoffa0 E S j)
include h
theorem _root_.IZ.IsBoffa0.ne : Nonempty M := let ⟨x, _⟩ := h.empty; ⟨x⟩
theorem cmp (i : Nat) {p : M → Prop} (hp : Def E [i] (fun e => p e.1)) (a : M) :
    ∃ b, S b ∧ ∀ x, E x b ↔ E x a ∧ p x :=
  haveI := h.ne; sep_def h.sep i hp a

theorem ep_str : ∃ e, (⟨E, e, e, e, e, id⟩ : Str M).EP := by
  obtain ⟨e, he, h0⟩ := h.empty
  have key : ∀ x, (⟨E, e, e, e, e, id⟩ : Str M).IsSet x → S x := by
    rintro x (rfl | ⟨y, hy⟩)
    · exact he
    · exact h.nonempty_set _ _ hy
  refine ⟨e, fun x y hx hy => h.ext x y (key x hx) (key y hy), fun x y => ?_⟩
  obtain ⟨s, _, hs⟩ := h.pairing x y
  exact ⟨s, .inr ⟨x, (hs x).2 (.inl rfl)⟩, hs⟩
theorem spair_inj {p a b c d : M} (h1 : SPair E p a b) (h2 : SPair E p c d) : a = c ∧ b = d := by
  obtain ⟨e, he⟩ := ep_str h
  exact opair_inj he h1 h2
theorem spair_ex (a b : M) : ∃ p, SPair E p a b := by
  obtain ⟨e, he⟩ := ep_str h
  obtain ⟨p, _, hp⟩ := opair_ex he a b
  exact ⟨p, hp⟩
/-- `c = {a}`. -/
abbrev Sg (E : M → M → Prop) (c a : M) : Prop := ∀ w, E w c ↔ w = a
theorem sg_ex (a : M) : ∃ c, Sg E c a :=
  let ⟨s, _, hs⟩ := h.pairing a a; ⟨s, fun z => (hs z).trans or_self_iff⟩
theorem sg_set {c a : M} (hc : Sg E c a) : S c := h.nonempty_set _ _ ((hc a).2 rfl)
theorem sg_uniq {c d a : M} (hc : Sg E c a) (hd : Sg E d a) : c = d :=
  h.ext _ _ (sg_set h hc) (sg_set h hd) fun z => (hc z).trans (hd z).symm
omit h in
theorem sg_inj {c a b : M} (hc : Sg E c a) (hd : Sg E c b) : a = b := (hd a).1 ((hc a).2 rfl)
/-- Definable relations between sets are sets of ordered pairs. -/
theorem rel_ex (i : Nat) {R : M → M → Prop} (hR : Def E [i, i] (fun e => R e.2.1 e.1)) (A B : M) :
    ∃ r, ∀ a b, SRel E r a b ↔ E a A ∧ E b B ∧ R a b := by
  haveI := h.ne
  obtain ⟨u, _, hu⟩ := h.pairing A B
  obtain ⟨u, _, hu'⟩ := h.union u
  obtain ⟨w, _, hw⟩ := h.power u
  obtain ⟨w, _, hw'⟩ := h.power w
  have hd : Def E [i+2] (fun e => ∃ a b, (E a A ∧ E b B ∧ R a b) ∧ SPair E e.1 a b) := by
    refine Def.ex i (q := fun a (e : Env M [i+2]) => ∃ b, (E a A ∧ E b B ∧ R a b) ∧ SPair E e.1 a b) ?_
    refine Def.ex i (q := fun b (e : Env M [i, i+2]) => (E e.1 A ∧ E b B ∧ R e.1 b) ∧ SPair E e.2.1 e.1 b) ?_
    refine Def.and (Def.and (by st) (Def.and (by st) ?_)) (by unfold SPair; st)
    obtain ⟨φ, w, τ, h1, h2⟩ := hR
    -- weakening by an unused variable
    refine ⟨φ.ren rr, w, τ, ?_, fun d e => ?_⟩
    · rw [strat_ren rr_inj, rr_val (ctxT [i, i]) _ τ fun l => ?_]
      · exact h1
      · exact rr_if i i (i+2) 0 l
    · rw [sat_ren rr_inj, rr_val (ctx d [i, i] (e.1, e.2.1, ⟨⟩)) _ w fun l => ?_]
      · exact h2 d _
      · exact rr_if e.1 e.2.1 e.2.2.1 d l
  obtain ⟨r, _, hr⟩ := cmp h (i+2) (p := fun p => ∃ a b, (E a A ∧ E b B ∧ R a b) ∧ SPair E p a b) hd w
  refine ⟨r, fun a b => ⟨?_, fun hab => ?_⟩⟩
  · rintro ⟨p, hp, h1⟩
    obtain ⟨_, a', b', h2, h3⟩ := (hr p).1 hp
    obtain ⟨rfl, rfl⟩ := spair_inj h h1 h3
    exact h2
  · obtain ⟨p, hp⟩ := spair_ex h a b
    refine ⟨p, (hr p).2 ⟨(hw' p).2 fun z hz => (hw z).2 fun t ht => ?_, a, b, hab, hp⟩, hp⟩
    have ha : E a u := (hu' a).2 ⟨A, hab.1, (hu A).2 (.inl rfl)⟩
    have hb : E b u := (hu' b).2 ⟨B, hab.2.1, (hu B).2 (.inr rfl)⟩
    rcases (hp z).1 hz with h1 | h1
    · exact (h1 t).1 ht ▸ ha
    · rcases (h1 t).1 ht with rfl | rfl <;> assumption
end
end IZ.Dir
