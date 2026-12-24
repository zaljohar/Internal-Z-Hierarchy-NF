/-
Elementary sets in a model of `NF`: Boolean operations, singleton images, power sets,
Kuratowski pairs, Frege's natural numbers and their basic arithmetic.  Infinity is not used.
-/
import InternalZ.Terms
namespace IZ
universe u
variable {K : Type u} [M : NFM K]
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.sing)

/-- `b` is a subset of `a`. -/
def Sub (b a : K) : Prop := ∀ x, x ε b → x ε a
theorem Def.subF {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+1)) (h' : Fn Γ g (i+1)) :
    D Γ (fun e => Sub (f e) (g e)) := by unfold Sub; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.subF)

noncomputable def emp : K := mk fun _ => False
@[simp, grind .] theorem not_mem_emp {x : K} : ¬ x ε emp := by
  have := mem_mk (K := K) (p := fun _ => False) 0 (by strat) x
  exact fun h => this.1 h
noncomputable def univ : K := mk fun _ => True
@[simp, grind .] theorem mem_univ (x : K) : x ε univ := (mem_mk (p := fun _ => True) 0 (by strat) x).2 trivial

noncomputable def ins (a x : K) : K := mk fun y => y ε a ∨ y = x
@[simp, grind =] theorem mem_ins {a x y : K} : y ε ins a x ↔ y ε a ∨ y = x := mem_mk 0 (by strat) y
theorem Fn.ins {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+1)) (h' : Fn Γ g i) :
    Fn Γ (fun e => ins (f e) (g e)) (i+1) := by unfold IZ.ins; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.ins)

noncomputable def del (a x : K) : K := mk fun y => y ε a ∧ y ≠ x
@[simp, grind =] theorem mem_del {a x y : K} : y ε del a x ↔ y ε a ∧ y ≠ x := mem_mk 0 (by strat) y
theorem Fn.del {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+1)) (h' : Fn Γ g i) :
    Fn Γ (fun e => del (f e) (g e)) (i+1) := by unfold IZ.del; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.del)

noncomputable def uni (a b : K) : K := mk fun x => x ε a ∨ x ε b
@[simp, grind =] theorem mem_uni {a b x : K} : x ε uni a b ↔ x ε a ∨ x ε b := mem_mk 0 (by strat) x
theorem Fn.uni {Γ i} {f g : Env K Γ → K} (h : Fn Γ f (i+1)) (h' : Fn Γ g (i+1)) :
    Fn Γ (fun e => uni (f e) (g e)) (i+1) := by unfold IZ.uni; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.uni)

/-- The set of singletons of elements. -/
noncomputable def usc (a : K) : K := mk fun x => ∃ y, y ε a ∧ x = sing y
@[simp, grind =] theorem mem_usc {a x : K} : x ε usc a ↔ ∃ y, y ε a ∧ x = sing y := mem_mk 1 (by strat) x
theorem Fn.usc {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+1)) : Fn Γ (fun e => usc (f e)) (i+2) := by
  unfold IZ.usc; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.usc)

noncomputable def pow (a : K) : K := mk fun x => Sub x a
@[simp, grind =] theorem mem_pow {a x : K} : x ε pow a ↔ Sub x a := mem_mk 1 (by strat) x
theorem Fn.pow {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+1)) : Fn Γ (fun e => pow (f e)) (i+2) := by
  unfold IZ.pow; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.pow)

/-- Kuratowski pair. -/
noncomputable def kp (a b : K) : K := ins (sing (sing a)) (ins (sing a) b)
theorem Fn.kp {Γ i} {f g : Env K Γ → K} (h : Fn Γ f i) (h' : Fn Γ g i) :
    Fn Γ (fun e => kp (f e) (g e)) (i+2) := by unfold IZ.kp; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.kp)

theorem sing_inj {a b : K} (h : sing a = sing b) : a = b := by
  have : a ε sing b := h ▸ mem_sing.2 rfl
  exact mem_sing.1 this
theorem mem_kp {a b x : K} : x ε kp a b ↔ x = sing a ∨ x = ins (sing a) b := by
  simp [kp]
theorem kp_inj {a b c d : K} (h : kp a b = kp c d) : a = c ∧ b = d := by
  have h' : ∀ x, x ε kp a b ↔ x ε kp c d := fun x => by rw [h]
  simp only [mem_kp] at h'
  have h1 := (h' (sing a)).1 (.inl rfl)
  have h2 := (h' (ins (sing a) b)).1 (.inr rfl)
  have h3 := (h' (ins (sing c) d)).2 (.inr rfl)
  have ac : a = c := by
    rcases h1 with h1 | h1
    · exact sing_inj h1
    · have : c ε sing a := by rw [h1]; simp
      exact (mem_sing.1 this).symm
  subst ac
  refine ⟨rfl, ?_⟩
  have m1 : b ε ins (sing a) b := by simp
  have m2 : d ε ins (sing a) d := by simp
  rcases h2 with h2 | h2
  · rw [h2] at m1
    rcases h3 with h3 | h3
    · rw [h3] at m2; simp at m1 m2; rw [m1, m2]
    · rw [h3, h2] at m2; simp at m1 m2; rw [m1, m2]
  · rw [h2] at m1
    rw [← h2] at m2
    simp at m1 m2
    rcases m1 with m1 | m1
    · rcases m2 with m2 | m2
      · rw [m1, m2]
      · exact m2.symm
    · exact m1

/-! ### Frege natural numbers -/

noncomputable def zero : K := sing emp
noncomputable def suc (n : K) : K := mk fun y => ∃ a x, a ε n ∧ ¬ x ε a ∧ y = ins a x
theorem mem_suc {n y : K} : y ε suc n ↔ ∃ a x, a ε n ∧ ¬ x ε a ∧ y = ins a x := mem_mk 1 (by strat) y
theorem Fn.suc {Γ i} {f : Env K Γ → K} (h : Fn Γ f (i+2)) : Fn Γ (fun e => suc (f e)) (i+2) := by
  unfold IZ.suc; refine Fn.mk ?_; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.suc)

noncomputable def NN : K := mk fun n => ∀ A, zero ε A → (∀ m, m ε A → suc m ε A) → n ε A
theorem mem_NN {n : K} : n ε NN ↔ ∀ A, zero ε A → (∀ m, m ε A → suc m ε A) → n ε A :=
  mem_mk 2 (by strat) n
@[simp, grind .] theorem nn_zero : (zero : K) ε NN := mem_NN.2 fun _ h _ => h
@[grind .] theorem nn_suc {n : K} (h : n ε NN) : suc n ε NN :=
  mem_NN.2 fun A h0 hs => hs _ (mem_NN.1 h A h0 hs)

/-- Induction for definable predicates. -/
theorem ind (i : Nat) {p : K → Prop} (hp : D [i] (fun e => p e.1)) (h0 : p zero)
    (hs : ∀ n, n ε NN → p n → p (suc n)) {n : K} (h : n ε NN) : p n := by
  have hA : ∀ x, x ε mk (fun x => x ε NN ∧ p x) ↔ x ε NN ∧ p x := mem_mk i (by strat)
  exact ((hA n).1 (mem_NN.1 h _ ((hA _).2 ⟨nn_zero, h0⟩)
    fun m hm => (hA _).2 ⟨nn_suc ((hA _).1 hm).1, hs _ ((hA _).1 hm).1 ((hA _).1 hm).2⟩)).2

theorem nn_cases {n : K} (h : n ε NN) : n = zero ∨ ∃ m, m ε NN ∧ n = suc m :=
  ind 2 (p := fun n => n = zero ∨ ∃ m, m ε NN ∧ n = suc m) (by strat) (.inl rfl)
    (fun n hn _ => .inr ⟨n, hn, rfl⟩) h

theorem mem_zero {a : K} : a ε zero ↔ a = emp := mem_sing

theorem ins_ne_emp {a x : K} : ins a x ≠ emp := fun h => by
  have : x ε ins a x := by simp
  rw [h] at this; exact not_mem_emp this

theorem swap {n : K} (h : n ε NN) : ∀ d x y, ¬ x ε d → ¬ y ε d → ins d y ε n → ins d x ε n := by
  refine ind 2 (p := fun n => ∀ d x y, ¬ x ε d → ¬ y ε d → ins d y ε n → ins d x ε n) (by strat) ?_ ?_ h
  · intro d x y _ _ h; exact absurd (mem_zero.1 h) ins_ne_emp
  · intro n _ ih d x y hx hy h
    obtain ⟨e, z, he, hz, heq⟩ := mem_suc.1 h
    have hq : ∀ t, (t ε d ∨ t = y) ↔ (t ε e ∨ t = z) := fun t => by
      rw [← mem_ins, ← mem_ins, heq]
    by_cases hzy : z = y
    · subst hzy
      have : e = d := ext' fun t => by have := hq t; grind
      exact mem_suc.2 ⟨d, x, this ▸ he, hx, rfl⟩
    · have hzd : z ε d := by have := hq z; grind
      have e1 : ins (del d z) y = e := ext' fun t => by have := hq t; grind
      have h2 := ih (del d z) x y (by grind) (by grind) (by rw [e1]; exact he)
      exact mem_suc.2 ⟨_, z, h2, by grind, ext' fun t => by grind⟩

/-- Removing an element of a member of `suc n` gives a member of `n`. -/
theorem of_ins {n a x : K} (h : n ε NN) (hx : ¬ x ε a) (hs : ins a x ε suc n) : a ε n := by
  obtain ⟨c, y, hc, hy, heq⟩ := mem_suc.1 hs
  have hq : ∀ t, (t ε a ∨ t = x) ↔ (t ε c ∨ t = y) := fun t => by
    rw [← mem_ins, ← mem_ins, heq]
  by_cases hxy : x = y
  · subst hxy
    have : c = a := ext' fun t => by have := hq t; grind
    exact this ▸ hc
  · have e1 : ins (del c x) x = c := ext' fun t => by have := hq t; have := hq x; grind
    have e2 : ins (del c x) y = a := ext' fun t => by have := hq t; have := hq x; grind
    have := swap h (del c x) y x (by grind) (by grind) (by rw [e1]; exact hc)
    exact e2 ▸ this

theorem ins_mem_suc {n a x : K} (h : a ε n) (hx : ¬ x ε a) : ins a x ε suc n :=
  mem_suc.2 ⟨a, x, h, hx, rfl⟩

theorem uniq {n : K} (h : n ε NN) : ∀ m a, m ε NN → a ε n → a ε m → n = m := by
  refine ind 2 (p := fun n => ∀ m a, m ε NN → a ε n → a ε m → n = m) (by strat) ?_ ?_ h
  · intro m a hm h1 h2
    rcases nn_cases hm with rfl | ⟨k, _, rfl⟩
    · rfl
    · obtain ⟨_, _, _, _, h⟩ := mem_suc.1 h2
      exact absurd (h.symm.trans (mem_zero.1 h1)) ins_ne_emp
  · intro n hn ih m a hm h1 h2
    obtain ⟨b, x, hb, hx, rfl⟩ := mem_suc.1 h1
    rcases nn_cases hm with rfl | ⟨k, hk, rfl⟩
    · exact absurd (mem_zero.1 h2) ins_ne_emp
    · rw [ih k b hk hb (of_ins hk hx h2)]

theorem suc_inj {n m a : K} (hn : n ε NN) (hm : m ε NN) (h : a ε suc n) (e : suc n = suc m) :
    n = m := by
  obtain ⟨b, x, hb, hx, rfl⟩ := mem_suc.1 h
  exact uniq hn m b hm hb (of_ins hm hx (e ▸ h))

theorem suc_ne_zero {n : K} : suc n ≠ zero := fun h => by
  have : (emp : K) ε suc n := h ▸ mem_zero.2 rfl
  obtain ⟨_, _, _, _, h⟩ := mem_suc.1 this
  exact ins_ne_emp h.symm

theorem del_mem {n a x : K} (h : n ε NN) (ha : a ε n) (hx : x ε a) :
    ∃ m, m ε NN ∧ n = suc m ∧ del a x ε m := by
  rcases nn_cases h with rfl | ⟨m, hm, rfl⟩
  · rw [mem_zero.1 ha] at hx; exact absurd hx not_mem_emp
  · have : ins (del a x) x = a := ext' fun t => by grind
    exact ⟨m, hm, rfl, of_ins hm (by grind) (this ▸ ha)⟩

/-- Finite sets. -/
def Fin (a : K) : Prop := ∃ n, n ε NN ∧ a ε n
theorem Def.finF {Γ i} {f : Env K Γ → K} (h : Fn Γ f i) : D Γ (fun e => Fin (f e)) := by
  unfold Fin; strat
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Def.finF)

theorem fin_ind (i : Nat) {p : K → Prop} (hp : D [i+1] (fun e => p e.1)) (h0 : p emp)
    (hs : ∀ a x, Fin a → p a → ¬ x ε a → p (ins a x)) {a : K} (h : Fin a) : p a := by
  obtain ⟨n, hn, ha⟩ := h
  refine ind (i+2) (p := fun n => ∀ a, a ε n → p a) ?_ ?_ ?_ hn a ha
  · refine Def.all (i+1) (Def.imp (by strat) ?_)
    exact Def.wk1 _ hp
  · intro a ha; rw [mem_zero.1 ha]; exact h0
  · intro n hn ih a ha
    obtain ⟨b, x, hb, hx, rfl⟩ := mem_suc.1 ha
    exact hs b x ⟨n, hn, hb⟩ (ih b hb) hx

theorem fin_emp : Fin (emp : K) := ⟨zero, nn_zero, mem_zero.2 rfl⟩
theorem fin_ins {a : K} (x : K) (h : Fin a) : Fin (ins a x) := by
  by_cases hx : x ε a
  · have : ins a x = a := ext' fun t => by grind
    rwa [this]
  · obtain ⟨n, hn, ha⟩ := h; exact ⟨suc n, nn_suc hn, ins_mem_suc ha hx⟩

theorem fin_sub {a : K} (h : Fin a) : ∀ b, Sub b a → Fin b := by
  refine fin_ind 0 (p := fun a => ∀ b, Sub b a → Fin b) (by strat) ?_ ?_ h
  · intro b hb
    have : b = emp := ext' fun t => ⟨fun h => hb t h, fun h => absurd h not_mem_emp⟩
    exact this ▸ fin_emp
  · intro a x _ ih _ b hb
    have h1 := ih (del b x) (fun t ht => by have := hb t; grind)
    by_cases hx : x ε b
    · have : ins (del b x) x = b := ext' fun t => by grind
      exact this ▸ fin_ins x h1
    · have : del b x = b := ext' fun t => by grind
      exact this ▸ h1
end IZ
