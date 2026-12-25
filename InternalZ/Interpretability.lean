/-
Mutual interpretability of `NF` with `H_Z` and `H_Z^-`, as statements about provability.
-/
import InternalZ.Theories
import InternalZ.Uniform
import InternalZ.Pairs
namespace IZ
open FOL Sx

/-! ### Uniform definability of the model -/
/-- All models of `NF` on types of the lowest universe. -/
structure NFI where
  K : Type
  inst : NFM K
instance (i : NFI) : NFM i.K := i.inst
instance (i : NFI) : Nonempty i.K := i.inst.isNF.nonempty

/-- Definability in all models of `NF` at once, without parameters. -/
abbrev DU (Γ : List Nat) (p : ∀ i : NFI, Env i.K Γ → Prop) : Prop :=
  Un (U := NFI.K) (fun i => NFM.E (K := i.K)) False Γ p
abbrev FU (Γ : List Nat) (f : ∀ i : NFI, Env i.K Γ → i.K) : Prop :=
  UF (U := NFI.K) (fun i => NFM.E (K := i.K)) False Γ f

theorem FU.mk {Γ} {p : ∀ i : NFI, i.K → Env i.K Γ → Prop}
    (h : DU (0 :: Γ) (fun i e => p i e.1 e.2))
    (hx : ∀ i e x, x ε IZ.mk (fun x => p i x e) ↔ p i x e) :
    FU Γ (fun i e => IZ.mk fun x => p i x e) := by
  have : DU (0 :: Γ) (fun i e => ∀ x, x ε e.1 ↔ p i x e.2) :=
    Un.all (q := fun i x (e : Env i.K (0 :: Γ)) => x ε e.1 ↔ p i x e.2)
      (Un.iff (Un.memF UF.v0 UF.v1) (Un.wk1 h))
  refine this.congr fun i e => ⟨fun h => ext' fun z => (h z).trans (hx i e.2 z).symm, ?_⟩
  intro h; rw [h]; exact hx i e.2

section
variable {Γ : List Nat} {f h k : ∀ i : NFI, Env i.K Γ → i.K}
theorem FU.emp : FU Γ (fun i _ => (emp : i.K)) := by
  unfold IZ.emp
  exact FU.mk (p := fun _ _ _ => False) (by undef) fun _ _ x => mem_mk (p := fun _ => False) 0 (by strat) x
theorem FU.univ : FU Γ (fun i _ => (univ : i.K)) := by
  unfold IZ.univ
  exact FU.mk (p := fun _ _ _ => True) (by undef) fun _ _ x => mem_mk (p := fun _ => True) 0 (by strat) x
theorem FU.sing (h1 : FU Γ f) : FU Γ (fun i e => sing (f i e)) := by
  unfold IZ.sing; exact FU.mk (p := fun i x e => x = f i e) (by undef) fun _ _ x => mem_mk 0 (by strat) x
theorem FU.ins (h1 : FU Γ f) (h2 : FU Γ h) : FU Γ (fun i e => ins (f i e) (h i e)) := by
  unfold IZ.ins
  exact FU.mk (p := fun i y e => y ε f i e ∨ y = h i e) (by undef) fun _ _ x => mem_mk 0 (by strat) x
theorem FU.del (h1 : FU Γ f) (h2 : FU Γ h) : FU Γ (fun i e => del (f i e) (h i e)) := by
  unfold IZ.del
  exact FU.mk (p := fun i y e => y ε f i e ∧ y ≠ h i e) (by undef) fun _ _ x => mem_mk 0 (by strat) x
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply FU.emp | apply FU.univ | apply FU.sing | apply FU.ins | apply FU.del)
theorem FU.usc (h1 : FU Γ f) : FU Γ (fun i e => usc (f i e)) := by
  unfold IZ.usc
  exact FU.mk (p := fun i x e => ∃ y, y ε f i e ∧ x = IZ.sing y) (by undef)
    fun _ _ x => mem_mk 1 (by strat) x
theorem FU.kp (h1 : FU Γ f) (h2 : FU Γ h) : FU Γ (fun i e => kp (f i e) (h i e)) := by
  unfold IZ.kp; undef
theorem FU.zero : FU Γ (fun i _ => (zero : i.K)) := by unfold IZ.zero; undef
theorem FU.suc (h1 : FU Γ f) : FU Γ (fun i e => suc (f i e)) := by
  unfold IZ.suc
  exact FU.mk (p := fun i y e => ∃ a x, a ε f i e ∧ ¬ x ε a ∧ y = IZ.ins a x) (by undef)
    fun _ _ x => mem_mk 1 (by strat) x
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply FU.usc | apply FU.kp | apply FU.zero | apply FU.suc)
theorem FU.NN : FU Γ (fun i _ => (NN : i.K)) := by
  unfold IZ.NN
  exact FU.mk (p := fun i n _ => ∀ A : i.K, IZ.zero ε A → (∀ m, m ε A → IZ.suc m ε A) → n ε A)
    (by undef) fun _ _ x => mem_mk 2 (by strat) x
macro_rules | `(tactic| un_step) => `(tactic| with_reducible apply FU.NN)
theorem FU.T (h1 : FU Γ f) : FU Γ (fun i e => T (f i e)) := by
  unfold IZ.T
  exact FU.mk (p := fun i b e => ∃ m a, m ε IZ.NN ∧ a ε f i e ∧ IZ.usc a ε m ∧ b ε m) (by undef)
    fun _ _ x => mem_mk 2 (by strat) x
theorem FU.pos (h1 : FU Γ f) : FU Γ (fun i e => pos (f i e)) := by unfold IZ.pos; undef
theorem FU.neg (h1 : FU Γ f) : FU Γ (fun i e => neg (f i e)) := by unfold IZ.neg; undef
theorem FU.cE : FU Γ (fun i _ => (cE : i.K)) := by unfold IZ.cE; undef
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply FU.T | apply FU.pos | apply FU.neg | apply FU.cE)
theorem FU.tt (h1 : FU Γ f) (h2 : FU Γ h) : FU Γ (fun i e => tt (f i e) (h i e)) := by
  unfold IZ.tt; undef
theorem FU.bb (h1 : FU Γ f) : FU Γ (fun i e => bb (f i e)) := by unfold IZ.bb; undef
theorem FU.rr (h1 : FU Γ f) (h2 : FU Γ h) : FU Γ (fun i e => rr (f i e) (h i e)) := by
  unfold IZ.rr; undef
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply FU.tt | apply FU.bb | apply FU.rr)
theorem FU.im (h1 : FU Γ f) (h2 : FU Γ h) : FU Γ (fun i e => im (f i e) (h i e)) := by
  unfold IZ.im
  exact FU.mk (p := fun i y e => ∃ u, u ε f i e ∧ y = IZ.tt u (h i e)) (by undef)
    fun _ _ x => mem_mk 4 (by strat) x
theorem DU.zz (h1 : FU Γ f) : DU Γ (fun i e => ZZ (f i e)) := by unfold ZZ; undef
theorem DU.sr (h1 : FU Γ f) (h2 : FU Γ h) : DU Γ (fun i e => Sr (f i e) (h i e)) := by
  unfold Sr; undef
theorem DU.nem (h1 : FU Γ f) : DU Γ (fun i e => NEm (f i e)) := by unfold NEm; undef
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first
  | apply FU.im | apply DU.zz | apply DU.sr | apply DU.nem)
theorem DU.cl (h1 : FU Γ f) (h2 : FU Γ h) : DU Γ (fun i e => Cl (f i e) (h i e)) := by
  unfold Cl; undef
macro_rules | `(tactic| un_step) => `(tactic| with_reducible apply DU.cl)
theorem FU.g (h1 : FU Γ f) : FU Γ (fun i e => g (f i e)) := by
  have : DU (0 :: Γ) (fun i e => Gr (f i e.2) e.1) := by unfold Gr; undef
  exact this.congr fun i e => ⟨fun h => (g_eq h).symm, fun h => h ▸ gr_g _⟩
macro_rules | `(tactic| un_step) => `(tactic| with_reducible apply FU.g)
theorem DU.memS (h1 : FU Γ f) (h2 : FU Γ h) : DU Γ (fun i e => memS (f i e) (h i e)) := by
  unfold IZ.memS; undef
macro_rules | `(tactic| un_step) => `(tactic| with_reducible apply DU.memS)

theorem gi_iff {K : Type _} [NFM K] {x Y : K} : g x = Y ∧ (Y = IZ.emp → x = IZ.emp) ↔ x = gi Y := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases he : Y = IZ.emp
    · rw [h2 he, he]; simp [gi]
    · refine g_inj ?_ (h1.trans (g_gi _).symm)
      rw [h1]; exact Classical.byContradiction fun hh => he (not_nem hh)
  · rintro rfl; exact ⟨g_gi _, fun he => by simp [gi, he]⟩
theorem FU.gi (h1 : FU Γ f) : FU Γ (fun i e => gi (f i e)) := by
  have : DU (0 :: Γ) (fun i e => IZ.g e.1 = f i e.2 ∧ (f i e.2 = IZ.emp → e.1 = IZ.emp)) := by undef
  exact this.congr fun i e => gi_iff
macro_rules | `(tactic| un_step) => `(tactic| with_reducible apply FU.gi)
theorem FU.tau (h1 : FU Γ f) : FU Γ (fun i e => tau (f i e)) := by
  unfold IZ.tau
  exact FU.gi (FU.mk (p := fun i y e => ∃ x, y = IZ.tt x (f i e)) (by undef)
    fun _ _ x => mem_mk 4 (by strat) x)
theorem DU.op (h1 : FU Γ f) (h2 : FU Γ h) (h3 : FU Γ k) :
    DU Γ (fun i e => OP (f i e) (h i e) (k i e)) := by unfold OP; undef
macro_rules | `(tactic| un_step) => `(tactic| with_reducible first | apply FU.tau | apply DU.op)
theorem FU.JJ : FU Γ (fun i _ => (JJ : i.K)) := by
  unfold IZ.JJ
  exact FU.gi (FU.mk (p := fun i b _ => ∃ z : i.K, ZZ z ∧ b = IZ.bb z) (by undef)
    fun _ _ x => mem_mk 8 (by strat) x)
theorem FU.PP : FU Γ (fun i _ => (PP : i.K)) := by
  unfold IZ.PP
  exact FU.gi (FU.mk (p := fun i p _ => ∃ z z' : i.K, Sr z z' ∧ OP p (IZ.bb z') (IZ.tau z)) (by undef)
    fun _ _ x => mem_mk 11 (by strat) x)
theorem FU.ee : FU Γ (fun i _ => (ee : i.K)) := by
  unfold IZ.ee
  exact FU.gi (FU.mk (p := fun i p _ => ∃ z : i.K, ZZ z ∧ OP p (IZ.bb z) (IZ.tt IZ.emp z)) (by undef)
    fun _ _ x => mem_mk 11 (by strat) x)

theorem FF_iff {K : Type _} [NFM K] {x y : K} : (∃ t z z', Sr z z' ∧ x = tt t z ∧ y = tt t z') ∨
    (¬ (∃ t z z', Sr z z' ∧ x = tt t z) ∧ y = x) ↔ y = FF x := by
  by_cases h : ∃ t z z', Sr z z' ∧ x = tt t z
  · obtain ⟨t, z, z', hz, rfl⟩ := h
    rw [FF_tt hz]; constructor
    · rintro (⟨t', w, w', h1, e, rfl⟩ | ⟨h, _⟩)
      · obtain ⟨rfl, rfl⟩ := tt_inj e; rw [sr_fun h1 hz]
      · exact absurd ⟨t, z, z', hz, rfl⟩ h
    · rintro rfl; exact .inl ⟨t, z, z', hz, rfl, rfl⟩
  · have : FF x = x := by unfold FF; rw [dite_eq_right h]
    rw [this]; constructor
    · rintro (⟨t, z, z', h1, h2, _⟩ | ⟨_, h⟩)
      · exact absurd ⟨t, z, z', h1, h2⟩ h
      · exact h
    · exact fun e => .inr ⟨h, e⟩
theorem DU.ff : DU [0, 0] (fun i e => e.2.1 = FF e.1) := by
  have : DU [0, 0] (fun i e => (∃ t z z', Sr z z' ∧ e.1 = IZ.tt t z ∧ e.2.1 = IZ.tt t z') ∨
    (¬ (∃ t z z', Sr z z' ∧ e.1 = IZ.tt t z) ∧ e.2.1 = e.1)) := by undef
  exact this.congr fun i e => FF_iff
end

/-- The formula behind a uniform definition. -/
theorem DU.fml1 {p : ∀ i : NFI, i.K → Prop} (h : DU [0] (fun i e => p i e.1)) :
    ∃ φ : Fml L0, ∀ (i : NFI) (M : Strc L0 i.K), M.mem = NFM.E → ∀ v, φ.sat M v ↔ p i (v 0) := by
  obtain ⟨φ, _, h⟩ := h
  refine ⟨φ.db L0 fun _ => 0, fun i M hM v => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ∀ i : NFI, Nat → i.K, w i = fun _ => v 0 :=
    ⟨fun j => open Classical in if h : i = j then h ▸ fun _ => v 0 else fun _ => Classical.choice inferInstance,
      by simp⟩
  have := h w False.elim i (v 0) (v 0, ⟨⟩)
  rw [sat_db, hM]; refine Iff.trans ?_ this; rw [hw]
  have e : val (ctx (v 0) [0] (v 0, ⟨⟩)) (fun _ => v 0) = fun _ => v 0 := by
    funext n; simp [val, ctx]
  rw [e]
theorem DU.fml2 {p : ∀ i : NFI, i.K → i.K → Prop} (h : DU [0, 0] (fun i e => p i e.1 e.2.1)) :
    ∃ φ : Fml L0, ∀ (i : NFI) (M : Strc L0 i.K), M.mem = NFM.E → ∀ v,
      φ.sat M v ↔ p i (v 0) (v 1) := by
  obtain ⟨φ, _, h⟩ := h
  refine ⟨φ.db L0 fun n => if n = 2 then 0 else 1, fun i M hM v => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ∀ i : NFI, Nat → i.K, w i = fun _ => v 1 :=
    ⟨fun j => open Classical in if h : i = j then h ▸ fun _ => v 1 else fun _ => Classical.choice inferInstance,
      by simp⟩
  have := h w False.elim i (v 1) (v 0, v 1, ⟨⟩)
  rw [sat_db, hM]; refine Iff.trans ?_ this; rw [hw]
  have e : val (ctx (v 1) [0, 0] (v 0, v 1, ⟨⟩)) (fun _ => v 1) =
      fun n => v (if n = 2 then 0 else 1) := by
    funext n; simp only [val, ctx, List.length_cons, List.length_nil]
    by_cases h2 : n = 2
    · subst h2; simp
    · have : ¬ (n % 2 = 0 ∧ n / 2 = 1) := by omega
      by_cases h3 : n % 2 = 0
      · have : n / 2 ≠ 1 := fun h => this ⟨h3, h⟩
        simp [h2, h3, this]
      · simp [h2, h3]
  rw [e]

/-! ### Translations -/
/-- An interpretation of the language of `H_Z` in the language of `NF`, on the whole universe.
In `con c` the value is variable `0`; in `app` the argument is variable `0` and the value is
variable `1`. -/
structure Trans where
  con : Cst → Fml L0
  app : Fml L0
  mem : Fml L0

def rn (r : Nat → Nat) (p : Fml L0) : Fml L0 := p.sub fun n => #(r n)
/-- `value (variable 0) = t`; the variable `n` of `t` becomes `n + 1`. -/
def _root_.IZ.FOL.Term.tr (I : Trans) : Term LH → Fml L0
  | .var n => #0 ≐ #(n+1)
  | .con c => I.con c
  | .app _ t => ex (rn (fun n => if n = 0 then 0 else n + 1) (t.tr I) ⋏ I.app)
/-- The translated formula. -/
def _root_.IZ.FOL.Fml.tr (I : Trans) : Fml LH → Fml L0
  | .mem s t => ex (ex (rn (fun n => if n = 0 then 0 else n + 1) (s.tr I) ⋏
      rn (fun n => n + 1) (t.tr I) ⋏ I.mem))
  | .eq s t => ex (ex (rn (fun n => if n = 0 then 0 else n + 1) (s.tr I) ⋏
      rn (fun n => n + 1) (t.tr I) ⋏ #0 ≐ #1))
  | .fls => .fls
  | .imp p q => p.tr I ⟹ q.tr I
  | .all p => .all (p.tr I)

section
variable {U : Type} {M : Strc L0 U} {N : Strc LH U} {I : Trans}
/-- `I` defines the structure `N` in `M`. -/
structure Realizes (I : Trans) (M : Strc L0 U) (N : Strc LH U) : Prop where
  con : ∀ c v, (I.con c).sat M v ↔ v 0 = N.con c
  app : ∀ v, I.app.sat M v ↔ v 1 = N.app () (v 0)
  mem : ∀ v, I.mem.sat M v ↔ N.mem (v 0) (v 1)

theorem sat_rn (r p) (v : Nat → U) : (rn r p).sat M v ↔ p.sat M fun n => v (r n) := by
  rw [rn, Fml.sat_sub]; exact Iff.rfl
theorem tr_term (h : Realizes I M N) (t : Term LH) : ∀ x (v : Nat → U),
    (t.tr I).sat M (cons x v) ↔ x = t.val N v := by
  induction t with
  | var n => intro x v; exact Iff.rfl
  | con c => intro x v; exact h.con c _
  | app g t ih =>
    intro x v
    simp only [Term.tr, sat_ex, sat_and, sat_rn, h.app]
    have e : ∀ y, (fun n => cons y (cons x v) (if n = 0 then 0 else n + 1)) = cons y v := fun y => by
      funext n; cases n <;> rfl
    simp only [e, ih]
    show (∃ y, y = t.val N v ∧ x = N.app () y) ↔ x = N.app () (t.val N v)
    simp
theorem tr_sat (h : Realizes I M N) (p : Fml LH) : ∀ v : Nat → U,
    (p.tr I).sat M v ↔ p.sat N v := by
  have e : ∀ (x y : U) v, (fun n => cons x (cons y v) (if n = 0 then 0 else n + 1)) = cons x v :=
    fun x y v => by funext n; cases n <;> rfl
  have e' : ∀ (x y : U) v, (fun n => cons x (cons y v) (n + 1)) = cons y v :=
    fun x y v => by funext n; rfl
  induction p with
  | mem s t =>
    intro v; simp only [Fml.tr, sat_ex, sat_and, sat_rn, h.mem, e, e', tr_term h, Fml.sat]
    show (∃ y x, x = s.val N v ∧ y = t.val N v ∧ N.mem x y) ↔ _
    simp
  | eq s t =>
    intro v; simp only [Fml.tr, sat_ex, sat_and, sat_rn, e, e', tr_term h, Fml.sat]
    show (∃ y x, x = s.val N v ∧ y = t.val N v ∧ x = y) ↔ _
    simp
  | fls => intro v; exact Iff.rfl
  | imp p q hp hq => intro v; simp only [Fml.tr, Fml.sat, hp, hq]
  | all p hp => intro v; simp only [Fml.tr, Fml.sat, hp]
end

/-- One set of formulas defines a model of `H_Z` in every model of `NF`. -/
theorem uniform_model : ∃ I : Trans, ∀ (i : NFI) (M : Strc L0 i.K), M.mem = NFM.E →
    Realizes I M (ofStr (str i.K)) := by
  obtain ⟨c1, h1⟩ := DU.fml1 (p := fun i x => x = (emp : i.K)) (by undef)
  obtain ⟨c2, h2⟩ := DU.fml1 (p := fun i x => x = (JJ : i.K)) (Un.eqF UF.v0 FU.JJ)
  obtain ⟨c3, h3⟩ := DU.fml1 (p := fun i x => x = (PP : i.K)) (Un.eqF UF.v0 FU.PP)
  obtain ⟨c4, h4⟩ := DU.fml1 (p := fun i x => x = (ee : i.K)) (Un.eqF UF.v0 FU.ee)
  obtain ⟨a, h5⟩ := DU.fml2 (p := fun i x y => y = FF x) DU.ff
  obtain ⟨m, h6⟩ := DU.fml2 (p := fun i x y => memS x y) (by undef)
  refine ⟨⟨fun | .emp => c1 | .J => c2 | .P => c3 | .e => c4, a, m⟩, fun i M hM =>
    ⟨fun c v => ?_, h5 i M hM, h6 i M hM⟩⟩
  cases c
  · exact h1 i M hM v
  · exact h2 i M hM v
  · exact h3 i M hM v
  · exact h4 i M hM v

theorem models_str (i : NFI) : Models (ofStr (str i.K)) HZ :=
  (hz_models (ofStr (str i.K))).2 (isHZ_str (K := i.K))

/-- **`NF` interprets `H_Z`**: there is a translation under which every theorem of `H_Z`
becomes a theorem of `NF`. -/
theorem nf_interprets_hz : ∃ I : Trans, ∀ p, Proves HZ p → Proves NF (p.tr I) := by
  obtain ⟨I, hI⟩ := uniform_model
  refine ⟨I, fun p hp => complete fun U M hM v => ?_⟩
  haveI : Nonempty U := ⟨v 0⟩
  have h := (nf_models M).1 hM
  let i : NFI := ⟨U, ⟨M.mem, h⟩⟩
  refine (tr_sat (hI i M rfl) p v).2 (sound _ ?_ hp v (by simp))
  exact models_str i

/-! ### `NF` in `H_Z^-` -/
/-- `x ∈ P(a)` -/
def dom (x a : Term LH) : Fml LH := ex (HAx.App HAx.P a.s #0 ⋏ x.s ∊ #0)
def _root_.IZ.FOL.Term.up0 : Term L0 → Term LH
  | .var n => .var n
  | .con c => c.elim
  | .app c _ => c.elim
/-- `x E y` is `x ∈ F(y)`, and quantifiers range over `P(a)`. -/
def _root_.IZ.FOL.Fml.col : Term LH → Fml L0 → Fml LH
  | _, .mem s t => s.up0 ∊ HAx.F t.up0
  | _, .eq s t => s.up0 ≐ t.up0
  | _, .fls => .fls
  | a, .imp p q => p.col a ⟹ q.col a
  | a, .all p => .all (dom #0 a.s ⟹ p.col a.s)
/-- `a ∈ J → (the free variables of p are in P(a)) → pᵃ`; `a` is a variable not free in `p`. -/
def _root_.IZ.FOL.Fml.rel (p : Fml L0) : Fml LH :=
  #p.bd ∊ HAx.J ⟹ conj (fun n => dom #n #p.bd) p.bd ⟹ p.col #p.bd

section
variable {U : Type} {M : Strc LH U}
def colS (A : Str U) (q : U) : Strc L0 (Dom A q) := ⟨fun c => c.elim, fun c => c.elim, Col A q⟩
theorem s_dom (hP : (toStr M).FunJ (toStr M).P) (E : (toStr M).EP) {q α : U}
    (hq : (toStr M).App (toStr M).P α q) (x a : Term LH) (v : Nat → U) (ha : a.val M v = α) :
    (dom x a).sat M v ↔ (toStr M).mem (x.val M v) q := by
  simp only [dom, sat_ex, sat_and, HAx.s_App, val_s, Fml.sat, HAx.v_P, ha]
  constructor
  · rintro ⟨r, hr, h⟩; rw [app_uniq hP E hq hr]; exact h
  · exact fun h => ⟨q, hq, h⟩
theorem up0_val (t : Term L0) (q : U) {v : Nat → U} {v' : Nat → Dom (toStr M) q}
    (h : ∀ n, n < t.bd → v n = (v' n).1) :
    t.up0.val M v = (t.val (colS (toStr M) q) v').1 := by
  cases t with
  | var n => exact h n (Nat.lt_succ_self n)
  | con c => exact c.elim
  | app c _ => exact c.elim
theorem col_sat (hP : (toStr M).FunJ (toStr M).P) (E : (toStr M).EP) {q α : U}
    (hq : (toStr M).App (toStr M).P α q) (p : Fml L0) : ∀ (a : Term LH) (v : Nat → U)
    (v' : Nat → Dom (toStr M) q), a.val M v = α → (∀ n, n < p.bd → v n = (v' n).1) →
    ((p.col a).sat M v ↔ p.sat (colS (toStr M) q) v') := by
  induction p with
  | mem s t =>
    intro a v v' _ h; simp only [Fml.bd] at h
    simp only [Fml.col, Fml.sat, HAx.v_F]
    rw [up0_val s q (v' := v') fun n hn => h n (by omega), up0_val t q (v' := v') fun n hn => h n (by omega)]
    exact Iff.rfl
  | eq s t =>
    intro a v v' _ h; simp only [Fml.bd] at h
    simp only [Fml.col, Fml.sat]
    rw [up0_val s q (v' := v') fun n hn => h n (by omega), up0_val t q (v' := v') fun n hn => h n (by omega)]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg _ h⟩
  | fls => intro _ _ _ _ _; exact Iff.rfl
  | imp r s hr hs =>
    intro a v v' ha h; simp only [Fml.bd] at h
    simp only [Fml.col, Fml.sat]
    rw [hr a v v' ha fun n hn => h n (by omega), hs a v v' ha fun n hn => h n (by omega)]
  | all r hr =>
    intro a v v' ha h; simp only [Fml.bd] at h
    simp only [Fml.col, Fml.sat]
    have ha' : ∀ x, a.s.val M (cons x v) = α := fun x => by rw [val_s, ha]
    have key : ∀ x : Dom (toStr M) q, (r.col a.s).sat M (cons x.1 v) ↔
        r.sat (colS (toStr M) q) (cons x v') := fun x =>
      hr a.s _ _ (ha' _) fun n hn => by
        cases n with
        | zero => rfl
        | succ n => exact h n (by omega)
    constructor
    · intro h x; exact (key x).1 (h x.1 ((s_dom hP E hq _ _ _ (ha' _)).2 x.2))
    · intro h x hx; exact (key ⟨x, (s_dom hP E hq _ _ _ (ha' _)).1 hx⟩).2 (h _)
end

/-- **`H_Z^-` interprets `NF`** on every tier: every theorem of `NF`, relativized to `P(a)`
with `x ∈ F(y)` in place of `x ∈ y`, is a theorem of `H_Z^-` for all `a ∈ J`. -/
theorem hzb_interprets_nf {p : Fml L0} (hp : Proves NF p) : Proves HZb p.rel := by
  refine complete fun U M hM v ha hd => ?_
  have H := (hzb_models M).1 hM
  have B := H.toBase
  have ha : (toStr M).mem (v p.bd) (toStr M).J := ha
  obtain ⟨q, hq, _⟩ := B.P_fun.2.2 _ ha
  have hd := (sat_conj M v _ _).1 hd
  have hnf := isNF_tier H.toC ⟨_, ha, hq⟩
  haveI := hnf.nonempty
  obtain ⟨x0⟩ := hnf.nonempty
  have hd' : ∀ n, n < p.bd → (toStr M).mem (v n) q := fun n hn =>
    (s_dom B.P_fun B.ep hq #n #p.bd v rfl).1 (hd n hn)
  refine (col_sat B.P_fun B.ep hq p #p.bd v
    (fun n => if h : n < p.bd then ⟨v n, hd' n h⟩ else x0) rfl fun n hn => by simp [hn]).2 ?_
  exact sound (colS (toStr M) q) ((nf_models _).2 hnf) hp _ (by simp)
/-- The parameter `a` exists. -/
theorem hzb_index : Proves HZb (ex (#0 ∊ HAx.J)) :=
  complete fun _ M hM v => (sat_ex M v _).2 ((hzb_models M).1 hM).J_ne
/-- `H_Z^-` is a subtheory of `H_Z`. -/
theorem hzb_sub {p : Fml LH} (h : Proves HZb p) : Proves HZ p :=
  complete fun _ M hM v => sound M ((hzb_models M).2 ((hz_models M).1 hM).toHZb) h v (by simp)
/-- `H_Z` interprets `NF` in the same way. -/
theorem hz_interprets_nf {p : Fml L0} (hp : Proves NF p) : Proves HZ p.rel :=
  hzb_sub (hzb_interprets_nf hp)
end IZ
