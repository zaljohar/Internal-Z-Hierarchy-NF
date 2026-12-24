/-
Definable functions, set abstraction, and the tactic `strat` that checks stratification.
-/
import InternalZ.Def
namespace IZ
universe u

/-- A model of `NF`, as a class, for use in internal arguments. -/
class NFM (K : Type u) where
  E : K → K → Prop
  isNF : IsNF K E

infix:50 " ε " => NFM.E

section
variable {K : Type u} [M : NFM K]
instance : Nonempty K := M.isNF.nonempty

abbrev D (Γ : List Nat) (p : Env K Γ → Prop) : Prop := Def M.E Γ p

/-- `f` is a definable function of the context, with values at type `i`. -/
def Fn (Γ : List Nat) (f : Env K Γ → K) (i : Nat) : Prop :=
  D (i :: Γ) (fun e => e.1 = f e.2)

def shf (n k : Nat) : Nat := if k % 2 = 0 ∧ 2 * n ≤ k then k + 2 else k
theorem shf_inj {n} : ∀ x y, shf n x = shf n y → x = y := by
  intro x y h; simp only [shf] at h; split at h <;> split at h <;> omega

theorem val_shf {A : Type _} (c c' w : Nat → A) (n)
    (h1 : ∀ l, l < n → c' l = c l) (h2 : ∀ l, n ≤ l → c' (l+1) = c l) :
    (fun k => val c' w (shf n k)) = val c w := by
  funext k; simp only [val, shf]
  by_cases h : k % 2 = 0
  · by_cases h' : 2 * n ≤ k
    · have e1 : (k+2) % 2 = 0 := by omega
      have e2 : (k+2)/2 = k/2+1 := by omega
      simp only [h, h', and_self, ite_true, e1, e2]; exact h2 _ (by omega)
    · simp only [h, h', and_false, ite_false, ite_true]; exact h1 _ (by omega)
  · simp only [h, false_and, ite_false]

/-- Weakening below the first variable. -/
theorem Def.wk1 {Γ i} (j) {p : Env K (i :: Γ) → Prop} (h : D (i :: Γ) p) :
    D (i :: j :: Γ) (fun e => p (e.1, e.2.2)) := by
  obtain ⟨φ, w, τ, h1, h2⟩ := h
  refine ⟨φ.ren (shf Γ.length), w, τ, ?_, fun d e => ?_⟩
  · rw [strat_ren shf_inj, val_shf (ctxT (i :: Γ))]
    · exact h1
    · intro l hl
      have a : l ≠ Γ.length := by omega
      have b : l ≠ Γ.length + 1 := by omega
      simp [ctxT, a, b]
    · intro l hl
      have a : l + 1 ≠ Γ.length := by omega
      by_cases hh : l = Γ.length
      · simp [ctxT, hh]
      · simp [ctxT, hh, a, ctxT_ge Γ l hl, ctxT_ge Γ (l+1) (by omega)]
  · rw [sat_ren shf_inj, val_shf (ctx d (i :: Γ) (e.1, e.2.2))]
    · exact h2 d _
    · intro l hl
      have a : l ≠ Γ.length := by omega
      have b : l ≠ Γ.length + 1 := by omega
      simp [ctx, a, b]
    · intro l hl
      have a : l + 1 ≠ Γ.length := by omega
      by_cases hh : l = Γ.length
      · simp [ctx, hh]
      · simp [ctx, hh, a, ctx_ge d Γ _ l hl, ctx_ge d Γ _ (l+1) (by omega)]

/-- Weakening below the first two variables. -/
theorem Def.wk2 {Γ i i'} (j) {p : Env K (i' :: i :: Γ) → Prop} (h : D (i' :: i :: Γ) p) :
    D (i' :: i :: j :: Γ) (fun e => p (e.1, e.2.1, e.2.2.2)) := by
  obtain ⟨φ, w, τ, h1, h2⟩ := h
  refine ⟨φ.ren (shf Γ.length), w, τ, ?_, fun d e => ?_⟩
  · rw [strat_ren shf_inj, val_shf (ctxT (i' :: i :: Γ))]
    · exact h1
    · intro l hl
      have a : l ≠ Γ.length := by omega
      have b : l ≠ Γ.length + 1 := by omega
      have c : l ≠ Γ.length + 1 + 1 := by omega
      simp [ctxT, a, b, c]
    · intro l hl
      have a : l + 1 ≠ Γ.length := by omega
      by_cases hh : l = Γ.length
      · simp [ctxT, hh]
      · simp [ctxT, hh, a, ctxT_ge Γ l hl, ctxT_ge Γ (l+1) (by omega)]
  · rw [sat_ren shf_inj, val_shf (ctx d (i' :: i :: Γ) (e.1, e.2.1, e.2.2.2))]
    · exact h2 d _
    · intro l hl
      have a : l ≠ Γ.length := by omega
      have b : l ≠ Γ.length + 1 := by omega
      have c : l ≠ Γ.length + 1 + 1 := by omega
      simp [ctx, a, b, c]
    · intro l hl
      have a : l + 1 ≠ Γ.length := by omega
      by_cases hh : l = Γ.length
      · simp [ctx, hh]
      · simp [ctx, hh, a, ctx_ge d Γ _ l hl, ctx_ge d Γ _ (l+1) (by omega)]

theorem Tm.fn {Γ i} {f : Env K Γ → K} (h : Tm Γ f i) : Fn Γ f i :=
  Def.eq i Tm.v0 h.vs
theorem Fn.vs {Γ i j} {f : Env K Γ → K} (h : Fn Γ f i) : Fn (j :: Γ) (fun e => f e.2) i :=
  Def.wk1 j h
theorem Fn.v0 {Γ i} : Fn (K := K) (i :: Γ) (fun e => e.1) i := Tm.v0.fn
theorem Fn.v1 {Γ i j} : Fn (K := K) (j :: i :: Γ) (fun e => e.2.1) i := Fn.v0.vs
theorem Fn.v2 {Γ i j k} : Fn (K := K) (k :: j :: i :: Γ) (fun e => e.2.2.1) i := Fn.v1.vs
theorem Fn.v3 {Γ i j k l} : Fn (K := K) (l :: k :: j :: i :: Γ) (fun e => e.2.2.2.1) i := Fn.v2.vs
theorem Fn.v4 {Γ i j k l m} : Fn (K := K) (m :: l :: k :: j :: i :: Γ) (fun e => e.2.2.2.2.1) i :=
  Fn.v3.vs
theorem Fn.v5 {Γ i j k l m n} :
    Fn (K := K) (n :: m :: l :: k :: j :: i :: Γ) (fun e => e.2.2.2.2.2.1) i := Fn.v4.vs
theorem Fn.v6 {Γ i j k l m n o} :
    Fn (K := K) (o :: n :: m :: l :: k :: j :: i :: Γ) (fun e => e.2.2.2.2.2.2.1) i := Fn.v5.vs
theorem Fn.a2 {Γ i j k} {f : Env K Γ → K} (h : Fn Γ f i) :
    Fn (k :: j :: Γ) (fun e => f e.2.2) i := h.vs.vs
theorem Fn.a3 {Γ i j k l} {f : Env K Γ → K} (h : Fn Γ f i) :
    Fn (l :: k :: j :: Γ) (fun e => f e.2.2.2) i := h.vs.vs.vs
theorem Fn.a4 {Γ i j k l m} {f : Env K Γ → K} (h : Fn Γ f i) :
    Fn (m :: l :: k :: j :: Γ) (fun e => f e.2.2.2.2) i := h.vs.vs.vs.vs
theorem Fn.a5 {Γ i j k l m n} {f : Env K Γ → K} (h : Fn Γ f i) :
    Fn (n :: m :: l :: k :: j :: Γ) (fun e => f e.2.2.2.2.2) i := h.vs.vs.vs.vs.vs
theorem Fn.cst {Γ} (c : K) (i) : Fn Γ (fun _ => c) i := (Tm.cst c i).fn

theorem Def.sub {Γ i} {f : Env K Γ → K} {p : K → Env K Γ → Prop} (hf : Fn Γ f i)
    (hp : D (i :: Γ) (fun e => p e.1 e.2)) : D Γ (fun e => p (f e) e) :=
  (Def.ex i (q := fun x e => x = f e ∧ p x e) (Def.and hf hp)).congr fun e => by simp

theorem Def.memF {Γ i} {f g : Env K Γ → K} (hf : Fn Γ f i) (hg : Fn Γ g (i+1)) :
    D Γ (fun e => f e ε g e) :=
  Def.sub (p := fun x e => x ε g e) hf
    (Def.sub (p := fun y (e : Env K (i :: Γ)) => e.1 ε y) hg.vs (Def.mem Tm.v0.vs Tm.v0))
theorem Def.eqF {Γ i} {f g : Env K Γ → K} (hf : Fn Γ f i) (hg : Fn Γ g i) :
    D Γ (fun e => f e = g e) :=
  Def.sub (p := fun x e => x = g e) hf
    (Def.sub (p := fun y (e : Env K (i :: Γ)) => e.1 = y) hg.vs (Def.eq i Tm.v0.vs Tm.v0))
theorem Def.neF {Γ i} {f g : Env K Γ → K} (hf : Fn Γ f i) (hg : Fn Γ g i) :
    D Γ (fun e => f e ≠ g e) := (Def.eqF hf hg).not

theorem ext' {x y : K} (h : ∀ z, z ε x ↔ z ε y) : x = y := M.isNF.ext x y h

/-- Set abstraction (junk if the set does not exist). -/
noncomputable def mk (p : K → Prop) : K := Classical.epsilon fun y => ∀ x, x ε y ↔ p x

theorem mem_mk' {p : K → Prop} (h : ∃ y : K, ∀ x, x ε y ↔ p x) (x : K) : x ε mk p ↔ p x :=
  Classical.epsilon_spec h x

theorem Def.set {Γ i} {p : K → Env K Γ → Prop} (h : D (i :: Γ) (fun e => p e.1 e.2)) (e : Env K Γ) :
    ∃ y : K, ∀ x, x ε y ↔ p x e := Def.compr M.isNF h e

theorem mem_mk (i : Nat) {p : K → Prop} (h : D [i] (fun e => p e.1)) (x : K) : x ε mk p ↔ p x :=
  mem_mk' (Def.set (p := fun x _ => p x) h ⟨⟩) x

theorem Fn.mk {Γ i} {p : K → Env K Γ → Prop} (h : D (i :: Γ) (fun e => p e.1 e.2)) :
    Fn Γ (fun e => IZ.mk (fun x => p x e)) (i+1) := by
  have : D ((i+1) :: Γ) (fun e => ∀ x, x ε e.1 ↔ p x e.2) :=
    Def.all i (q := fun x (e : Env K ((i+1) :: Γ)) => x ε e.1 ↔ p x e.2)
      (Def.iff (Def.memF Fn.v0 Fn.v1) (Def.wk1 _ h))
  refine this.congr fun e => ?_
  have hs := mem_mk' (Def.set h e.2)
  constructor
  · intro h; exact ext' fun z => (h z).trans (hs z).symm
  · intro h; rw [h]; exact hs
end

/-- Extensible step of the stratification checker. -/
syntax (name := stratStep) "strat_step" : tactic
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible first
  | (show Fn _ _ _; assumption) | (show Def _ _ _; assumption) | (apply Fn.vs; assumption) | (apply Fn.a2; assumption) | (apply Fn.a3; assumption)
  | (apply Fn.a4; assumption) | (apply Fn.a5; assumption))
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible apply Fn.cst)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible first
  | apply Fn.v0 | apply Fn.v1 | apply Fn.v2 | apply Fn.v3 | apply Fn.v4 | apply Fn.v5 | apply Fn.v6)
macro_rules | `(tactic| strat_step) => `(tactic| with_reducible first
  | apply Def.prop | apply Def.memF | apply Def.eqF | apply Def.neF | apply Def.not | apply Def.and | apply Def.or
  | apply Def.iff | apply Def.all | apply Def.ex | apply Def.imp)
/-- Checks that a formula is stratified, finding the types by unification. -/
macro "strat" : tactic => `(tactic| ((repeat' strat_step) <;> exact 0))

section
variable {K : Type u} [M : NFM K]
noncomputable def sing (a : K) : K := mk fun x => x = a
@[simp, grind =] theorem mem_sing {a x : K} : x ε sing a ↔ x = a := mem_mk 0 (by strat) x
theorem Fn.sing {Γ i} {f : Env K Γ → K} (h : Fn Γ f i) : Fn Γ (fun e => sing (f e)) (i+1) := by
  unfold IZ.sing; refine Fn.mk ?_; strat
end
end IZ
