/-
A shallow calculus of stratified definability.  `Def E Γ p` says that the predicate `p`
on environments of types `Γ` is given by a stratified formula with parameters.
Parameters may be used at any type.
-/
import InternalZ.Syntax
namespace IZ
universe u
variable {K : Type u} {E : K → K → Prop}

@[reducible] def Env (K : Type u) : List Nat → Type u
  | [] => PUnit
  | _ :: Γ => K × Env K Γ

def ctx (d : K) : (Γ : List Nat) → Env K Γ → Nat → K
  | [], _, _ => d
  | _ :: Γ, e, l => if l = Γ.length then e.1 else ctx d Γ e.2 l

def ctxT : List Nat → Nat → Nat
  | [], _ => 0
  | i :: Γ, l => if l = Γ.length then i else ctxT Γ l

/-- Even names are context variables, odd names are parameters. -/
def val {A : Type _} (c : Nat → A) (w : Nat → A) (n : Nat) : A :=
  if n % 2 = 0 then c (n / 2) else w (n / 2)

def Def (E : K → K → Prop) (Γ : List Nat) (p : Env K Γ → Prop) : Prop :=
  ∃ (φ : Fm) (w : Nat → K) (τ : Nat → Nat), φ.StratN (val (ctxT Γ) τ) ∧
    ∀ d e, φ.sat E (val (ctx d Γ e) w) ↔ p e

/-- A term: a context variable or a parameter, used at type `i`. -/
def Tm (Γ : List Nat) (f : Env K Γ → K) (i : Nat) : Prop :=
  (∃ c, ∀ e, f e = c) ∨ ∃ l, ctxT Γ l = i ∧ ∀ d e, ctx d Γ e l = f e

theorem Tm.cst {Γ} (c : K) (i : Nat) : Tm Γ (fun _ => c) i := .inl ⟨c, fun _ => rfl⟩

theorem Tm.v0 {Γ i} : Tm (K := K) (i :: Γ) (fun e => e.1) i :=
  .inr ⟨Γ.length, by simp [ctxT], by simp [ctx]⟩

theorem ctxT_ge : ∀ (Γ : List Nat) l, Γ.length ≤ l → ctxT Γ l = 0
  | [], _, _ => rfl
  | _ :: Γ, l, h => by
    simp only [List.length_cons] at h
    simp only [ctxT]; rw [ite_eq_right (by omega)]; exact ctxT_ge Γ l (by omega)

theorem ctx_ge (d : K) : ∀ (Γ : List Nat) e l, Γ.length ≤ l → ctx d Γ e l = d
  | [], _, _, _ => rfl
  | _ :: Γ, e, l, h => by
    simp only [List.length_cons] at h
    simp only [ctx]; rw [ite_eq_right (by omega)]; exact ctx_ge d Γ e.2 l (by omega)

theorem Tm.vs {Γ i j} {f : Env K Γ → K} (h : Tm Γ f j) :
    Tm (i :: Γ) (fun e => f e.2) j := by
  rcases h with ⟨c, h⟩ | ⟨l, h1, h2⟩
  · exact .inl ⟨c, fun e => h _⟩
  · by_cases hl : l = Γ.length
    · refine .inr ⟨l + 1, ?_, ?_⟩
      · rw [← h1, ctxT_ge _ _ (by simp [hl]), ctxT_ge _ _ (by omega)]
      · intro d e
        show ctx d (i :: Γ) e (l+1) = f e.2
        rw [← h2 d e.2, ctx_ge _ _ _ _ (by simp [hl]), ctx_ge _ _ _ _ (by omega)]
    · refine .inr ⟨l, by simp [ctxT, hl, h1], fun d e => by simp [ctx, hl, h2]⟩

theorem val_ext {A : Type _} {c c' w w' : Nat → A} (h : ∀ n, c n = c' n) (h' : ∀ n, w n = w' n) :
    val c w = val c' w' := by funext n; simp only [val, h, h']


/-- Every term has a name; `m` is the parameter name reserved for it. -/
theorem Tm.name {Γ i} {f : Env K Γ → K} (h : Tm Γ f i) (d0 : K) (m : Nat) :
    ∃ n c, ∀ (w : Nat → K) (τ : Nat → Nat), w m = c → τ m = i →
      val (ctxT Γ) τ n = i ∧ ∀ d e, val (ctx d Γ e) w n = f e := by
  rcases h with ⟨c, h⟩ | ⟨l, h1, h2⟩
  · refine ⟨2*m+1, c, fun w τ hw ht => ?_⟩
    have e1 : (2*m+1) % 2 ≠ 0 := by omega
    have e2 : (2*m+1) / 2 = m := by omega
    simp only [val, e1, e2, ite_false]
    exact ⟨ht, fun _ e => by rw [hw, h]⟩
  · refine ⟨2*l, d0, fun w τ _ _ => ?_⟩
    have e1 : (2*l) % 2 = 0 := by omega
    have e2 : (2*l) / 2 = l := by omega
    simp only [val, e1, e2, ite_true]
    exact ⟨h1, h2⟩

section
variable [Nonempty K]

theorem Def.congr {Γ} {p q : Env K Γ → Prop} (h : Def E Γ p) (hpq : ∀ e, p e ↔ q e) :
    Def E Γ q := by
  have : p = q := funext fun e => propext (hpq e)
  exact this ▸ h

theorem Def.mem {Γ i} {f g : Env K Γ → K} (hf : Tm Γ f i) (hg : Tm Γ g (i+1)) :
    Def E Γ (fun e => E (f e) (g e)) := by
  obtain ⟨d0⟩ := ‹Nonempty K›
  obtain ⟨n, c, hn⟩ := hf.name d0 0
  obtain ⟨m, c', hm⟩ := hg.name d0 1
  let w : Nat → K := fun k => if k = 0 then c else c'
  let τ : Nat → Nat := fun k => if k = 0 then i else i+1
  obtain ⟨a1, a2⟩ := hn w τ rfl rfl
  obtain ⟨b1, b2⟩ := hm w τ rfl rfl
  refine ⟨.mem n m, w, τ, ?_, fun d e => ?_⟩
  · simp only [Fm.StratN, a1, b1]
  · simp only [Fm.sat, a2, b2]

theorem Def.eq {Γ} (i) {f g : Env K Γ → K} (hf : Tm Γ f i) (hg : Tm Γ g i) :
    Def E Γ (fun e => f e = g e) := by
  obtain ⟨d0⟩ := ‹Nonempty K›
  obtain ⟨n, c, hn⟩ := hf.name d0 0
  obtain ⟨m, c', hm⟩ := hg.name d0 1
  let w : Nat → K := fun k => if k = 0 then c else c'
  let τ : Nat → Nat := fun _ => i
  obtain ⟨a1, a2⟩ := hn w τ rfl rfl
  obtain ⟨b1, b2⟩ := hm w τ rfl rfl
  refine ⟨.eq n m, w, τ, ?_, fun d e => ?_⟩
  · simp only [Fm.StratN, a1, b1]
  · simp only [Fm.sat, a2, b2]

theorem Def.fls {Γ} : Def E Γ (fun _ => False) := by
  obtain ⟨d0⟩ := ‹Nonempty K›
  exact ⟨.fls, fun _ => d0, fun _ => 0, trivial, fun _ _ => Iff.rfl⟩

/-- Renamings that keep context variables and separate parameters. -/
def side (b n : Nat) : Nat := if n % 2 = 0 then n else 4 * (n / 2) + 2 * b + 1

theorem side_inj {b} : ∀ x y, side b x = side b y → x = y := by
  intro x y h; simp only [side] at h; split at h <;> split at h <;> omega

theorem val_side {A : Type _} (c w w' : Nat → A) {b : Nat} (hb : b < 2)
    (h : ∀ k, w (2 * k + b) = w' k) :
    (fun n => val c w (side b n)) = val c w' := by
  funext n; simp only [val, side]
  by_cases hn : n % 2 = 0
  · simp [hn]
  · have e1 : (4 * (n / 2) + 2 * b + 1) % 2 ≠ 0 := by omega
    have e2 : (4 * (n / 2) + 2 * b + 1) / 2 = 2 * (n/2) + b := by omega
    simp only [hn, ite_false, e1, e2, h]

theorem Def.imp {Γ} {p q : Env K Γ → Prop} (hp : Def E Γ p) (hq : Def E Γ q) :
    Def E Γ (fun e => p e → q e) := by
  obtain ⟨φ, w, τ, h1, h2⟩ := hp
  obtain ⟨ψ, w', τ', h1', h2'⟩ := hq
  let W : Nat → K := fun k => if k % 2 = 0 then w (k/2) else w' (k/2)
  let T : Nat → Nat := fun k => if k % 2 = 0 then τ (k/2) else τ' (k/2)
  have a : ∀ k, W (2*k+0) = w k := fun k => by
    have e1 : (2*k+0) % 2 = 0 := by omega
    have e2 : (2*k+0) / 2 = k := by omega
    simp only [W, e1, e2, ite_true]
  have a' : ∀ k, W (2*k+1) = w' k := fun k => by
    have e1 : (2*k+1) % 2 ≠ 0 := by omega
    have e2 : (2*k+1) / 2 = k := by omega
    simp only [W, e1, e2, ite_false]
  have b : ∀ k, T (2*k+0) = τ k := fun k => by
    have e1 : (2*k+0) % 2 = 0 := by omega
    have e2 : (2*k+0) / 2 = k := by omega
    simp only [T, e1, e2, ite_true]
  have b' : ∀ k, T (2*k+1) = τ' k := fun k => by
    have e1 : (2*k+1) % 2 ≠ 0 := by omega
    have e2 : (2*k+1) / 2 = k := by omega
    simp only [T, e1, e2, ite_false]
  refine ⟨.imp (φ.ren (side 0)) (ψ.ren (side 1)), W, T, ⟨?_, ?_⟩, fun d e => ?_⟩
  · rw [strat_ren side_inj, val_side _ _ _ (by omega) b]; exact h1
  · rw [strat_ren side_inj, val_side _ _ _ (by omega) b']; exact h1'
  · simp only [Fm.sat]
    rw [sat_ren side_inj, val_side _ _ _ (by omega) a, h2,
      sat_ren side_inj, val_side _ _ _ (by omega) a', h2']

theorem val_upd {A : Type _} (c w : Nat → A) (l : Nat) (x : A) :
    upd (val c w) (2*l) x = val (upd c l x) w := by
  funext n; simp only [val, upd]
  by_cases hn : n % 2 = 0
  · have : (n = 2*l) ↔ (n/2 = l) := by omega
    simp [hn, this]
  · have : n ≠ 2*l := by omega
    simp [hn, this]

theorem ctx_cons (d : K) (Γ i x e) :
    ctx d (i :: Γ) (x, e) = upd (ctx d Γ e) Γ.length x := by
  funext l; simp only [ctx, upd]

theorem ctxT_cons (Γ i) : ctxT (i :: Γ) = upd (ctxT Γ) Γ.length i := by
  funext l; simp only [ctxT, upd]

theorem Def.all {Γ} (i) {q : K → Env K Γ → Prop} (h : Def E (i :: Γ) (fun e => q e.1 e.2)) :
    Def E Γ (fun e => ∀ x, q x e) := by
  obtain ⟨φ, w, τ, h1, h2⟩ := h
  refine ⟨.all (2 * Γ.length) φ, w, τ, ⟨i, ?_⟩, fun d e => ?_⟩
  · rw [val_upd, ← ctxT_cons]; exact h1
  · simp only [Fm.sat]
    refine forall_congr' fun x => ?_
    rw [val_upd, ← ctx_cons (i := i)]; exact h2 d (x, e)

theorem Def.not {Γ} {p : Env K Γ → Prop} (hp : Def E Γ p) : Def E Γ (fun e => ¬ p e) :=
  hp.imp .fls
theorem Def.or {Γ} {p q : Env K Γ → Prop} (hp : Def E Γ p) (hq : Def E Γ q) :
    Def E Γ (fun e => p e ∨ q e) :=
  (hp.not.imp hq).congr fun e => by by_cases p e <;> simp_all
theorem Def.and {Γ} {p q : Env K Γ → Prop} (hp : Def E Γ p) (hq : Def E Γ q) :
    Def E Γ (fun e => p e ∧ q e) :=
  (hp.imp hq.not).not.congr fun e => by by_cases p e <;> simp_all
theorem Def.iff {Γ} {p q : Env K Γ → Prop} (hp : Def E Γ p) (hq : Def E Γ q) :
    Def E Γ (fun e => p e ↔ q e) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem Def.ex {Γ} (i) {q : K → Env K Γ → Prop} (h : Def E (i :: Γ) (fun e => q e.1 e.2)) :
    Def E Γ (fun e => ∃ x, q x e) :=
  (Def.all i (q := fun x e => ¬ q x e) h.not).not.congr fun e => by simp
theorem Def.prop {Γ} (P : Prop) : Def E Γ (fun _ => P) := by
  by_cases h : P
  · exact (Def.fls.not).congr fun _ => by simp [h]
  · exact Def.fls.congr fun _ => by simp [h]

def swp (a n : Nat) : Nat := if n = a then 0 else if n = 0 then a else n
theorem swp_swp (a n) : swp a (swp a n) = n := by simp only [swp]; grind
theorem swp_inj {a} : ∀ x y, swp a x = swp a y → x = y := fun x y h => by
  rw [← swp_swp a x, h, swp_swp]

/-- Comprehension for the shallow calculus. -/
theorem Def.compr (H : IsNF K E) {Γ i} {p : Env K (i :: Γ) → Prop} (h : Def E (i :: Γ) p)
    (e : Env K Γ) : ∃ y, ∀ x, E x y ↔ p (x, e) := by
  obtain ⟨d⟩ := ‹Nonempty K›
  obtain ⟨φ, w, τ, h1, h2⟩ := h
  let r := swp (2 * Γ.length)
  have hs : (φ.ren r).Stratified := by
    refine ⟨_, Fm.StratN.toInt (σ := fun n => val (ctxT (i :: Γ)) τ (r n)) ?_⟩
    rw [strat_ren swp_inj]; simp only [r, swp_swp]; exact h1
  obtain ⟨y, hy⟩ := H.comp _ hs (fun n => val (ctx d Γ e) w (r n))
  refine ⟨y, fun x => ?_⟩
  rw [hy, sat_ren swp_inj, ← h2 d]
  have : (fun n => upd (fun n => val (ctx d Γ e) w (r n)) 0 x (swp (2 * Γ.length) n))
      = val (ctx d (i :: Γ) (x, e)) w := by
    rw [ctx_cons, ← val_upd]
    funext n; simp only [upd, r, swp_swp]
    have : swp (2 * Γ.length) n = 0 ↔ n = 2 * Γ.length := by simp only [swp]; grind
    simp [this]
  rw [this]
end
end IZ
