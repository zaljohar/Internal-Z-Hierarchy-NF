/-
General facts about models of the hierarchy axioms: the chain has no cycles, `F` is a
permutation of the universe, the union and the intersection of the tiers, and
automatic stratification of tier-bounded conditions on a tier.
-/
import InternalZ.Interpretation
import InternalZ.Def
import InternalZ.Pairs
namespace IZ
universe u
variable {U : Type u} {A : Str U}

/-! ### No cycles -/
/-- The number of `i < n` with `p i`. -/
noncomputable def cnt (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => cnt p n + (open Classical in if p n then 1 else 0)
theorem cnt_mono {p q : Nat → Prop} (h : ∀ i, p i → q i) : ∀ n, cnt p n ≤ cnt q n
  | 0 => Nat.le_refl _
  | n+1 => by
    have := cnt_mono h n; have := h n
    simp only [cnt]; split <;> split <;> grind
theorem cnt_lt {p q : Nat → Prop} (h : ∀ i, p i → q i) {k : Nat} (h1 : q k) (h2 : ¬ p k) :
    ∀ n, k < n → cnt p n < cnt q n
  | 0, hk => absurd hk (by omega)
  | n+1, hk => by
    have h3 := cnt_mono h n; have h4 := h n
    simp only [cnt]
    by_cases e : k = n
    · subst e; simp only [h1, h2, ite_true, ite_false]; omega
    · have := cnt_lt h h1 h2 n (by omega)
      split <;> split <;> grind

theorem list_set (H : A.Base) (a : Nat → U) : ∀ n, ∃ C, ∀ x, A.mem x C ↔ ∃ i, i < n ∧ x = a i
  | 0 => ⟨A.emp, fun x => ⟨fun h => absurd h (H.empty x), fun ⟨i, h, _⟩ => absurd h (by omega)⟩⟩
  | n+1 => by
    obtain ⟨C, hC⟩ := list_set H a n
    obtain ⟨s, hs⟩ := sing_ex' H.ep (a n)
    obtain ⟨q, _, hq⟩ := H.pairing C s
    obtain ⟨D, _, hD⟩ := H.union q
    refine ⟨D, fun x => (hD x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hx, hy⟩
      rcases (hq y).1 hy with rfl | rfl
      · obtain ⟨i, hi, e⟩ := (hC x).1 hx; exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, (hs x).1 hx⟩
    · rintro ⟨i, hi, e⟩
      by_cases h : i = n
      · subst h; exact ⟨s, (hs x).2 e, (hq s).2 (.inr rfl)⟩
      · exact ⟨C, (hC x).2 ⟨i, by omega, e⟩, (hq C).2 (.inl rfl)⟩

theorem list_finite {x : U} {a : Nat → U} {n : Nat} (h : ∀ y, A.mem y x → ∃ i, i < n ∧ y = a i) :
    A.Finite x := by
  intro Y ⟨y, hy⟩ hY
  have key : ∀ m y, A.mem y Y → cnt (fun i => A.mem (a i) y) n ≤ m →
      ∃ y, A.mem y Y ∧ ∀ z, A.mem z Y → A.Sub z y → A.Sub y z := by
    intro m
    induction m with
    | zero =>
      intro y hy hm
      refine ⟨y, hy, fun z _ _ w hw => Classical.byContradiction fun hn => ?_⟩
      obtain ⟨i, hi, rfl⟩ := h w ((hY y hy).2 w hw)
      have := cnt_lt (p := fun _ => False) (q := fun i => A.mem (a i) y) (fun _ h => h.elim) hw id n hi
      omega
    | succ m ih =>
      intro y hy hm
      by_cases hh : ∀ z, A.mem z Y → A.Sub z y → A.Sub y z
      · exact ⟨y, hy, hh⟩
      · have : ∃ z, A.mem z Y ∧ A.Sub z y ∧ ¬ A.Sub y z := by
          apply Classical.byContradiction; intro hc
          exact hh fun z h1 h2 => Classical.byContradiction fun h3 => hc ⟨z, h1, h2, h3⟩
        obtain ⟨z, h1, h2, h3⟩ := this
        have : ∃ w, A.mem w y ∧ ¬ A.mem w z := by
          apply Classical.byContradiction; intro hc
          exact h3 fun w hw => Classical.byContradiction fun h4 => hc ⟨w, hw, h4⟩
        obtain ⟨w, hw, hn⟩ := this
        obtain ⟨i, hi, rfl⟩ := h w ((hY y hy).2 w hw)
        have := cnt_lt (p := fun i => A.mem (a i) z) (q := fun i => A.mem (a i) y)
          (fun j hj => h2 _ hj) hw hn n hi
        exact ih z h1 (by omega)
  exact key _ y hy (Nat.le_refl _)

/-- The chain of indices has no cycle. -/
theorem no_cycle (H : A.Base) {a : Nat → U} (h0 : A.mem (a 0) A.J)
    (hs : ∀ i, A.Sing (a (i+1)) (a i)) (n : Nat) : a (n+1) ≠ a 0 := by
  intro e
  have hJ : ∀ i, A.mem (a i) A.J := fun i => by
    induction i with
    | zero => exact h0
    | succ i ih => exact H.J_succ _ _ ih (hs i)
  obtain ⟨C, hC⟩ := list_set H a (n+1)
  have hcl := H.J_chain C (fun x hx => by obtain ⟨i, _, rfl⟩ := (hC x).1 hx; exact hJ i)
    (fun b s _ hb => by
      rw [hC, hC]; constructor
      · rintro ⟨i, hi, rfl⟩
        have := sing_uniq H.ep hb (hs i); subst this
        by_cases h : i = n
        · subst h; exact ⟨0, by omega, e⟩
        · exact ⟨i+1, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => rw [← e] at hb; exact ⟨n, by omega, sing_inj' hb (hs n)⟩
        | succ i => exact ⟨i, by omega, sing_inj' hb (hs i)⟩)
  rcases hcl with h | h
  · exact h _ ((hC _).2 ⟨0, by omega, rfl⟩)
  · exact H.J_inf (list_finite fun y hy => (hC y).1 (h y hy))

theorem not_self_sing (H : A.Base) {a : U} (ha : A.mem a A.J) : ¬ A.Sing a a := fun h =>
  no_cycle H (a := fun _ => a) ha (fun _ => h) 0 rfl

/-! ### `F` is a permutation -/
theorem F_perm (H : A.Base) :
    (∀ x y, A.F x = A.F y → x = y) ∧ ∀ y, ∃ x, A.F x = y := by
  have step : ∀ x, A.Hier x → ∃ a s p p', A.mem a A.J ∧ A.Sing s a ∧ A.App A.P a p ∧
      A.App A.P s p' ∧ A.mem x p ∧ A.mem (A.F x) p' := by
    rintro x ⟨p, ⟨a, ha, hp⟩, hx⟩
    obtain ⟨s, hs⟩ := sing_ex' H.ep a
    obtain ⟨p', hp', _⟩ := H.P_fun.2.2 s (H.J_succ a s ha hs)
    exact ⟨a, s, p, p', ha, hs, hp, hp', hx, (H.F_bij a s p p' ha hs hp hp').1 x hx⟩
  have hF : ∀ x, A.Hier x → A.Hier (A.F x) := fun x hx => by
    obtain ⟨a, s, p, p', ha, hs, _, hp', _, h⟩ := step x hx
    exact ⟨p', ⟨s, H.J_succ a s ha hs, hp'⟩, h⟩
  constructor
  · intro x y e
    by_cases hx : A.Hier x
    · by_cases hy : A.Hier y
      · obtain ⟨a, s, p, p', ha, hs, h1, h2, h3, h4⟩ := step x hx
        obtain ⟨b, t, q, q', hb, ht, k1, k2, k3, k4⟩ := step y hy
        have := H.P_disj s t p' q' _ h2 k2 h4 (e ▸ k4); subst this
        have := sing_inj' hs ht; subst this
        have := app_uniq H.P_fun H.ep h1 k1; subst this
        exact (H.F_bij a s p p' ha hs h1 h2).2.1 x y h3 k3 e
      · rw [H.F_out y hy] at e; exact absurd (e ▸ hF x hx) hy
    · by_cases hy : A.Hier y
      · rw [H.F_out x hx] at e; exact absurd (e ▸ hF y hy) hx
      · rwa [H.F_out x hx, H.F_out y hy] at e
  · intro y
    by_cases hy : A.Hier y
    · obtain ⟨p, ⟨a, ha, hp⟩, hy⟩ := hy
      obtain ⟨b, hb, hs⟩ := H.J_pred a ha
      obtain ⟨q, hq, _⟩ := H.P_fun.2.2 b hb
      obtain ⟨x, _, h⟩ := (H.F_bij b a q p hb hs hq hp).2.2 y hy
      exact ⟨x, h⟩
    · exact ⟨y, H.F_out y hy⟩

/-! ### The union and the intersection of the tiers -/
theorem IsHZ.sep' (H : IsHZ A) (i : Nat) {p : U → Prop} (h : Def A.mem [i] (fun e => p e.1))
    (a : U) : ∃ b, A.IsSet b ∧ ∀ x, A.mem x b ↔ A.mem x a ∧ p x := by
  haveI : Nonempty U := ⟨a⟩
  obtain ⟨φ, w, τ, h1, h⟩ := h
  obtain ⟨b, h2, h3⟩ := H.sep φ ⟨_, h1.toInt⟩ (val (ctx a [] ⟨⟩) w) a
  refine ⟨b, h2, fun x => (h3 x).trans (and_congr_right fun _ => ?_)⟩
  have := h a (x, ⟨⟩)
  rw [ctx_cons, ← val_upd] at this; exact this

theorem Tm.v1 {Γ i j} : Tm (K := U) (j :: i :: Γ) (fun e => e.2.1) i := Tm.v0.vs
theorem Tm.v2 {Γ i j k} : Tm (K := U) (j :: k :: i :: Γ) (fun e => e.2.2.1) i := Tm.v1.vs
theorem Tm.v3 {Γ i j k l} : Tm (K := U) (j :: k :: l :: i :: Γ) (fun e => e.2.2.2.1) i := Tm.v2.vs
theorem Tm.v4 {Γ i j k l m} : Tm (K := U) (j :: k :: l :: m :: i :: Γ) (fun e => e.2.2.2.2.1) i := Tm.v3.vs
theorem Tm.v5 {Γ i j k l m n} : Tm (K := U) (j :: k :: l :: m :: n :: i :: Γ) (fun e => e.2.2.2.2.2.1) i := Tm.v4.vs
/-- Stratification checker for formulas whose terms are variables and parameters. -/
macro "tstrat" : tactic => `(tactic| ((repeat' first
  | (with_reducible apply Tm.cst) | (with_reducible apply Tm.v0) | (with_reducible apply Tm.v1) | (with_reducible apply Tm.v2)
  | (with_reducible apply Tm.v3) | (with_reducible apply Tm.v4) | (with_reducible apply Tm.v5)
  | (with_reducible apply Def.and) | (with_reducible apply Def.or) | (with_reducible apply Def.not)
  | (with_reducible apply Def.iff) | (with_reducible apply Def.ex) | (with_reducible apply Def.all)
  | (with_reducible apply Def.imp) | (with_reducible apply Def.mem) | (with_reducible apply Def.eq))
  <;> exact 0))

/-- The set of tiers, its union, and its intersection, which is `∅`.  The union is not equal
to its power set. -/
theorem union_inter (H : IsHZ A) : ∃ T h i,
    (A.IsSet T ∧ ∀ y, A.mem y T ↔ A.Tier y) ∧
    (A.IsSet h ∧ ∀ x, A.mem x h ↔ A.Hier x) ∧
    (A.IsSet i ∧ ∀ x, A.mem x i ↔ ∀ y, A.mem y T → A.mem x y) ∧
    i = A.emp ∧ ∃ x, A.IsSet x ∧ A.Sub x h ∧ ¬ A.mem x h := by
  have B := H.toBase
  haveI : Nonempty U := ⟨A.emp⟩
  obtain ⟨W, _, hW⟩ := B.union A.P
  obtain ⟨W', _, hW'⟩ := B.union W
  obtain ⟨T, hT, h1⟩ := H.sep' 0 (p := fun y => A.Tier y) (by
    unfold Str.Tier Str.App Str.OPair Str.Sing Str.UPair; tstrat) W'
  have h1 : ∀ y, A.mem y T ↔ A.Tier y := fun y => (h1 y).trans ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨a, _, p, hp, ho⟩ := h
    obtain ⟨z, _, hz⟩ := B.pairing a y
    exact (hW' y).2 ⟨z, (hz y).2 (.inr rfl), (hW z).2 ⟨p, (ho z).2 (.inr hz), hp⟩⟩, h⟩⟩
  obtain ⟨h, hh, h2⟩ := B.union T
  have h2 : ∀ x, A.mem x h ↔ A.Hier x := fun x => (h2 x).trans
    ⟨fun ⟨y, h3, h4⟩ => ⟨y, (h1 y).1 h4, h3⟩, fun ⟨y, h3, h4⟩ => ⟨y, h4, (h1 y).2 h3⟩⟩
  obtain ⟨i, hi, h3⟩ := H.sep' 0 (p := fun x => ∀ y, A.mem y T → A.mem x y) (by tstrat) h
  obtain ⟨a, ha⟩ := B.J_ne
  obtain ⟨s, hs⟩ := sing_ex' B.ep a
  have ms := B.J_succ a s ha hs
  have hne : a ≠ s := fun e => not_self_sing B ha (by rw [← e] at hs; exact hs)
  obtain ⟨p, hp, _⟩ := B.P_fun.2.2 a ha
  obtain ⟨q, hq, _⟩ := B.P_fun.2.2 s ms
  have tp : A.Tier p := ⟨a, ha, hp⟩
  have tq : A.Tier q := ⟨s, ms, hq⟩
  have h3 : ∀ x, A.mem x i ↔ ∀ y, A.mem y T → A.mem x y := fun x =>
    (h3 x).trans ⟨fun h => h.2, fun hx => ⟨(h2 x).2 ⟨p, tp, hx p ((h1 p).2 tp)⟩, hx⟩⟩
  refine ⟨T, h, i, ⟨hT, h1⟩, ⟨hh, h2⟩, ⟨hi, h3⟩, ?_, ?_⟩
  · refine hi.resolve_right fun ⟨x, hx⟩ => hne ?_
    have hx := (h3 x).1 hx
    exact B.P_disj a s p q x hp hq (hx p ((h1 p).2 tp)) (hx q ((h1 q).2 tq))
  · have ne : ∀ {r}, A.Tier r → A.NE r := by
      rintro r ⟨b, hb, hr⟩
      obtain ⟨_, _, h0, S⟩ := Seq.exists B.toCore hb
      rw [app_uniq B.P_fun B.ep hr (h0 ▸ S.tier 0)]; exact tier_ne B.toCore S 0
    obtain ⟨x, hx⟩ := ne tp
    obtain ⟨y, hy⟩ := ne tq
    obtain ⟨z, hz, hz'⟩ := B.pairing x y
    refine ⟨z, hz, fun w hw => ?_, fun hh => hne ?_⟩
    · rcases (hz' w).1 hw with rfl | rfl
      · exact (h2 _).2 ⟨p, tp, hx⟩
      · exact (h2 _).2 ⟨q, tq, hy⟩
    · obtain ⟨r, ⟨b, hb, hr⟩, hzr⟩ := (h2 z).1 hh
      obtain ⟨c, hc, hs'⟩ := B.J_pred b hb
      obtain ⟨r', hr', _⟩ := B.P_fun.2.2 c hc
      obtain ⟨u, hu, _⟩ := B.e_fun.2.2 c hc
      have mx := (hz' x).2 (.inl rfl)
      have my := (hz' y).2 (.inr rfl)
      rcases (B.P_step c b r' r u hc hs' hr' hr hu z).1 hzr with h4 | rfl
      · exact (B.P_disj a c p r' x hp hr' hx (h4.2 x mx)).trans
          (B.P_disj s c q r' y hq hr' hy (h4.2 y my)).symm
      · exact absurd (.inr ⟨x, mx⟩) ((B.e_ur z).2 ⟨c, hc, hu⟩)

/-- If each tier were the full power set of the previous one, with a common empty set, the
intersection of the tiers would be equal to its own power set. -/
theorem shared_empty {k : U} (P_fun : A.FunJ A.P)
    (J_pred : ∀ a, A.mem a A.J → ∃ b, A.mem b A.J ∧ A.Sing a b)
    (J_succ : ∀ a s, A.mem a A.J → A.Sing s a → A.mem s A.J)
    (sing : ∀ a, ∃ s, A.Sing s a)
    (full : ∀ a s p p', A.mem a A.J → A.Sing s a → A.App A.P a p → A.App A.P s p' →
      ∀ x, A.mem x p' ↔ A.Sub x p)
    (hk : ∀ x, A.mem x k ↔ ∀ a p, A.mem a A.J → A.App A.P a p → A.mem x p) :
    ∀ x, A.mem x k ↔ A.Sub x k := by
  intro x; rw [hk]; constructor
  · intro h y hy
    refine (hk y).2 fun a p ha hp => ?_
    obtain ⟨s, hs⟩ := sing a
    have ms := J_succ a s ha hs
    obtain ⟨p', hp', _⟩ := P_fun.2.2 s ms
    exact (full a s p p' ha hs hp hp' x).1 (h s p' ms hp') y hy
  · intro h s p' hs hp'
    obtain ⟨a, ha, hsa⟩ := J_pred s hs
    obtain ⟨p, hp, _⟩ := P_fun.2.2 a ha
    exact (full a s p p' ha hsa hp hp' x).2 fun y hy => (hk y).1 (h y hy) a p ha hp
/-- Such an object is impossible if `{x ∈ k : x ∉ x}` exists. -/
theorem no_self_power {k r : U} (hk : ∀ x, A.mem x k ↔ A.Sub x k)
    (hr : ∀ x, A.mem x r ↔ A.mem x k ∧ ¬ A.mem x x) : False := by
  have h1 : A.mem r k := (hk r).2 fun x hx => ((hr x).1 hx).1
  by_cases h : A.mem r r
  · exact ((hr r).1 h).2 h
  · exact h ((hr r).2 ⟨h1, h⟩)

/-! ### Automatic stratification -/
def iter {X : Type _} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iter f n x)
theorem iter_add {X : Type _} (f : X → X) (m n x) : iter f (m+n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [show m+1+n = m+n+1 by omega]; simp only [iter, ih]
theorem iter_inj {X : Type _} {f : X → X} (h : ∀ x y, f x = f y → x = y) :
    ∀ n x y, iter f n x = iter f n y → x = y
  | 0, _, _, e => e
  | n+1, x, y, e => iter_inj h n x y (h _ _ e)

/-- An injection without cycles admits an integer height. -/
theorem height {X : Type _} (f : X → X) (h : ∀ x y, f x = f y → x = y)
    (hc : ∀ n x, iter f (n+1) x ≠ x) : ∃ d : X → Int, ∀ x, d (f x) = d x + 1 := by
  let R : X → X → Prop := fun x y => ∃ m n, iter f m x = iter f n y
  have hR : ∀ x, R (f x) = R x := fun x => by
    funext y; apply propext; constructor
    · rintro ⟨m, n, e⟩; exact ⟨m+1, n, by rw [iter_add]; exact e⟩
    · rintro ⟨m, n, e⟩
      refine ⟨m, n+1, ?_⟩
      have : iter f m (f x) = iter f (m+1) x := (iter_add f m 1 x).symm
      rw [this]; simp only [iter, e]
  let r : X → X := fun x => @Classical.epsilon X ⟨x⟩ (R x)
  have hr : ∀ x, R x (r x) := fun x => Classical.epsilon_spec (p := R x) ⟨x, 0, 0, rfl⟩
  have hr' : ∀ x, r (f x) = r x := fun x => by simp only [r, hR]
  have canc : ∀ a b x, iter f a x = iter f b x → a = b := fun a b x e => by
    have key : ∀ a b, a < b → iter f a x ≠ iter f b x := fun a b hab e => by
      obtain ⟨c, rfl⟩ : ∃ c, b = a + (c+1) := ⟨b-a-1, by omega⟩
      rw [iter_add] at e; exact hc c x (iter_inj h a _ _ e).symm
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd e (key a b h)
    · exact h
    · exact absurd e.symm (key b a h)
  refine ⟨fun x => ((hr x).choose_spec.choose : Int) - (hr x).choose, fun x => ?_⟩
  show ((hr (f x)).choose_spec.choose : Int) - (hr (f x)).choose =
    (hr x).choose_spec.choose - (hr x).choose + 1
  have e1 := (hr x).choose_spec.choose_spec
  have e2 := (hr (f x)).choose_spec.choose_spec
  generalize (hr x).choose_spec.choose = n at *
  generalize (hr x).choose = m at *
  generalize (hr (f x)).choose_spec.choose = n' at *
  generalize (hr (f x)).choose = m' at *
  rw [hr'] at e2
  have e3 : iter f m' (f x) = iter f (m'+1) x := (iter_add f m' 1 x).symm
  rw [e3] at e2
  have e4 : iter f (n' + m) x = iter f (n + (m'+1)) x := by
    rw [iter_add, iter_add, e1, e2, ← iter_add, ← iter_add, Nat.add_comm]
  have := canc _ _ _ e4
  omega

theorem index_height (H : A.Base) : ∃ d : U → Int, ∀ a s, A.mem a A.J → A.Sing s a → d s = d a + 1 := by
  let X := {a : U // A.mem a A.J}
  have hx : ∀ x : X, ∃ y : X, A.Sing y.1 x.1 := fun x => by
    obtain ⟨s, hs⟩ := sing_ex' H.ep x.1
    exact ⟨⟨s, H.J_succ _ _ x.2 hs⟩, hs⟩
  let f : X → X := fun x => (hx x).choose
  have hf : ∀ x, A.Sing (f x).1 x.1 := fun x => (hx x).choose_spec
  obtain ⟨d, hd⟩ := height f (fun x y e => Subtype.ext (sing_inj' (hf x) (e ▸ hf y)))
    (fun n x e => no_cycle H (a := fun i => (iter f i x).1) x.2 (fun i => hf _) n
      (congrArg Subtype.val e))
  refine ⟨fun a => open Classical in if h : A.mem a A.J then d ⟨a, h⟩ else 0, fun a s ha hs => ?_⟩
  have ms := H.J_succ a s ha hs
  have : f ⟨a, ha⟩ = ⟨s, ms⟩ := Subtype.ext (sing_uniq H.ep (hf _) hs)
  simp only [ha, ms, dite_true, ← hd, this]

/-- `x` lies in the tier with index `a`. -/
def InT (A : Str U) (x a : U) : Prop := A.mem a A.J ∧ ∃ p, A.App A.P a p ∧ A.mem x p

theorem inT_mem (H : A.Base) {x y a b : U} (hx : InT A x a) (hy : InT A y b) (h : A.mem x y) :
    A.Sing b a := by
  obtain ⟨ha, p, hp, hx⟩ := hx
  obtain ⟨hb, q, hq, hy⟩ := hy
  obtain ⟨c, hc, hs⟩ := H.J_pred b hb
  obtain ⟨r, hr, _⟩ := H.P_fun.2.2 c hc
  obtain ⟨u, hu, _⟩ := H.e_fun.2.2 c hc
  rcases (H.P_step c b r q u hc hs hr hq hu y).1 hy with h1 | rfl
  · rw [H.P_disj a c p r x hp hr hx (h1.2 x h)]; exact hs
  · exact absurd (.inr ⟨x, h⟩) ((H.e_ur y).2 ⟨c, hc, hu⟩)
theorem inT_tier (H : A.Base) {q b : U} (hq : A.Tier q) (h : InT A q b) :
    ∃ a, A.mem a A.J ∧ A.App A.P a q ∧ A.Sing b a := by
  obtain ⟨a, ha, hq⟩ := hq
  obtain ⟨_, p, h0, S⟩ := Seq.exists H.toCore ha
  obtain ⟨x, hx⟩ := tier_ne H.toCore S 0
  have e : q = p 0 := app_uniq H.P_fun H.ep hq (h0 ▸ S.tier 0)
  rw [← e] at hx
  exact ⟨a, ha, hq, inT_mem H ⟨ha, q, hq, hx⟩ h hx⟩

/-- Every tier-bounded formula is equivalent to a stratified one, for given tiers of its variables. -/
theorem auto_strat (H : A.Base) {d : U → Int} (hd : ∀ a s, A.mem a A.J → A.Sing s a → d s = d a + 1)
    (Q : Nat → Prop) (v0 : Nat → U) (hQ : ∀ n, Q n → A.Tier (v0 n)) (φ : Fm) :
    φ.TB Q → ∀ ι : Nat → U, (∀ n, Q n → InT A (v0 n) (ι n)) → ∃ ψ : Fm, ψ.TB Q ∧
      ψ.Strat (fun n => d (ι n)) ∧ ∀ v, (∀ n, InT A (v n) (ι n)) → (∀ n, Q n → v n = v0 n) →
        (ψ.sat A.mem v ↔ φ.sat A.mem v) := by
  induction φ using Fm.TB.induct with
  | case1 i j =>
    intro _ ι hq
    by_cases h : A.mem (ι i) A.J ∧ A.Sing (ι j) (ι i)
    · exact ⟨.mem i j, trivial, hd _ _ h.1 h.2, fun _ _ _ => Iff.rfl⟩
    · exact ⟨.fls, trivial, trivial, fun v hv _ => ⟨False.elim, fun hh =>
        h ⟨(hv i).1, inT_mem H (hv i) (hv j) hh⟩⟩⟩
  | case2 i j =>
    intro _ ι hq
    by_cases h : ι i = ι j
    · exact ⟨.eq i j, trivial, congrArg d h, fun _ _ _ => Iff.rfl⟩
    · refine ⟨.fls, trivial, trivial, fun v hv _ => ⟨False.elim, fun hh => h ?_⟩⟩
      obtain ⟨_, p, hp, h1⟩ := hv i
      obtain ⟨_, q, hq, h2⟩ := hv j
      have hh : v i = v j := hh
      exact H.P_disj _ _ p q _ hp hq h1 (hh ▸ h2)
  | case3 => intro _ ι _; exact ⟨.fls, trivial, trivial, fun _ _ _ => Iff.rfl⟩
  | case4 p q hp hq =>
    intro h ι hι
    obtain ⟨p', a1, a2, a3⟩ := hp h.1 ι hι
    obtain ⟨q', b1, b2, b3⟩ := hq h.2 ι hι
    exact ⟨.imp p' q', ⟨a1, b1⟩, ⟨a2, b2⟩, fun v h1 h2 => by
      simp only [Fm.sat, a3 v h1 h2, b3 v h1 h2]⟩
  | case5 i k j p hp =>
    rintro ⟨rfl, h1, h2, h3⟩ ι hι
    obtain ⟨b, hb, hPb, hs⟩ := inT_tier H (hQ j h2) (hι j h2)
    have hji : j ≠ k := fun e => h1 (e ▸ h2)
    obtain ⟨p', a1, a2, a3⟩ := hp h3 (upd ι k b) (fun n hn => by
      have : n ≠ k := fun e => h1 (e ▸ hn)
      simp only [upd, this, ite_false]; exact hι n hn)
    refine ⟨.all k (.imp (.mem k j) p'), ⟨rfl, h1, h2, a1⟩, ⟨d b, ?_, ?_⟩, fun v hv hv' => ?_⟩
    · simp only [Fm.Strat, upd, hji, ite_false, ite_true]; exact hd _ _ hb hs
    · rw [upd_comp] at a2; exact a2
    · refine forall_congr' fun x => ?_
      have e1 : ∀ x, (Fm.mem k j).sat A.mem (upd v k x) ↔ A.mem x (v0 j) := fun x => by
        simp only [Fm.sat, upd, hji, ite_false, ite_true, hv' j h2]
      constructor
      · intro h hx
        refine (a3 _ (fun n => ?_) (fun n hn => ?_)).1 (h hx)
        · by_cases hn : n = k
          · simp only [upd, hn, ite_true]; exact ⟨hb, _, hPb, (e1 x).1 hx⟩
          · simp only [upd, hn, ite_false]; exact hv n
        · have : n ≠ k := fun e => h1 (e ▸ hn)
          simp only [upd, this, ite_false]; exact hv' n hn
      · intro h hx
        refine (a3 _ (fun n => ?_) (fun n hn => ?_)).2 (h hx)
        · by_cases hn : n = k
          · simp only [upd, hn, ite_true]; exact ⟨hb, _, hPb, (e1 x).1 hx⟩
          · simp only [upd, hn, ite_false]; exact hv n
        · have : n ≠ k := fun e => h1 (e ▸ hn)
          simp only [upd, this, ite_false]; exact hv' n hn
  | case6 i p hne =>
    intro h; exfalso
    unfold Fm.TB at h
    split at h <;> simp_all

/-- When Separation of `H_Z^-` is applied to a tier, stratification need not be required. -/
theorem sep_tier (H : IsHZb A) (φ : Fm) (Q : Nat → Prop) (hφ : φ.TB Q) (h0 : ¬ Q 0)
    (v : Nat → U) (hv : ∀ n, n ≠ 0 → A.Hier (v n)) (hQ : ∀ n, Q n → A.Tier (v n)) {q : U}
    (hq : A.Tier q) :
    ∃ b, A.IsSet b ∧ ∀ x, A.mem x b ↔ A.mem x q ∧ φ.sat A.mem (upd v 0 x) := by
  obtain ⟨d, hd⟩ := index_height H.toBase
  obtain ⟨a, ha, hqa⟩ := hq
  have hi : ∀ n, ∃ i, n ≠ 0 → InT A (v n) i := fun n => by
    by_cases hn : n = 0
    · exact ⟨a, fun h => absurd hn h⟩
    · obtain ⟨p, ⟨i, hi, hp⟩, hx⟩ := hv n hn; exact ⟨i, fun _ => ⟨hi, p, hp, hx⟩⟩
  let ι : Nat → U := upd (fun n => (hi n).choose) 0 a
  have hι : ∀ n, n ≠ 0 → InT A (v n) (ι n) := fun n hn => by
    simp only [ι, upd, hn, ite_false]; exact (hi n).choose_spec hn
  have q0 : ∀ n, Q n → n ≠ 0 := fun n hn e => h0 (e ▸ hn)
  obtain ⟨ψ, h1, h2, h3⟩ := auto_strat H.toBase hd Q v hQ φ hφ ι (fun n hn => hι n (q0 n hn))
  obtain ⟨b, hb, hb'⟩ := H.sep ψ Q ⟨_, h2⟩ h1 h0 v hv hQ q
  refine ⟨b, hb, fun x => (hb' x).trans (and_congr_right fun hx => h3 _ (fun n => ?_) fun n hn => ?_)⟩
  · by_cases hn : n = 0
    · subst hn; exact ⟨ha, q, hqa, hx⟩
    · have := hι n hn; simp only [upd, hn, ite_false]; exact this
  · simp only [upd, q0 n hn, ite_false]
end IZ
