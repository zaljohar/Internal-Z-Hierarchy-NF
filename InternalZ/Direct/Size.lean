/-
Sizes of finite sets in the starting theory, by type-level conditions only: comparability, the
pigeonhole principle, and the relation `2^Y ≤ Z` between subsets of one set.
-/
import InternalZ.Direct.Shift
namespace IZ.Dir
universe u
variable {M : Type u} {E : M → M → Prop} {S : M → Prop} {j : M → M}

theorem shift_val {A : Type _} {g : Nat} (c c' w : Nat → A) (hc : ∀ l, c' (l + g) = c l) :
    (fun n => val c' w (if n % 2 = 0 then n + 2 * g else n)) = val c w := by
  funext n; simp only [val]
  by_cases hn : n % 2 = 0
  · have a1 : (n + 2 * g) % 2 = 0 := by omega
    have a2 : (n + 2 * g) / 2 = n / 2 + g := by omega
    simp only [hn, ite_true, a1, a2, hc]
  · simp only [hn, ite_false]
section
variable [Nonempty M]
/-- Substitution of terms in a definable relation, with types. -/
theorem Def.sub3 {i k l : Nat} {R : M → M → M → Prop} (h : Def E [i,k,l] (fun e => R e.1 e.2.1 e.2.2.1))
    {Γ} {f g t : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g k) (ht : Tm Γ t l) :
    Def E Γ (fun e => R (f e) (g e) (t e)) := by
  have h' : Def E (i :: k :: l :: Γ) (fun e => R e.1 e.2.1 e.2.2.1) := by
    obtain ⟨φ, w, τ, hs, h⟩ := h
    let r : Nat → Nat := fun n => if n % 2 = 0 then n + 2 * Γ.length else n
    have ri : ∀ a b, r a = r b → a = b := fun a b e => by
      simp only [r] at e; split at e <;> split at e <;> omega
    refine ⟨φ.ren r, w, τ, ?_, fun d e => ?_⟩
    · rw [strat_ren ri, shift_val (ctxT [i,k,l]) _ _ fun n => ?_]
      · exact hs
      · rcases n with _ | _ | _ | n
        all_goals try (simp only [ctxT, List.length_cons, List.length_nil]; grind)
        rw [ctxT_ge _ _ (by simp only [List.length_cons]; omega), ctxT_ge _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    · rw [sat_ren ri, shift_val (ctx d [i,k,l] (e.1, e.2.1, e.2.2.1, ⟨⟩)) _ _ fun n => ?_]
      · exact h d _
      · rcases n with _ | _ | _ | n
        all_goals try (simp only [ctx, List.length_cons, List.length_nil]; grind)
        rw [ctx_ge _ _ _ _ (by simp only [List.length_cons]; omega), ctx_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
  refine (Def.ex l (q := fun c e => ∃ b a, a = f e ∧ b = g e ∧ c = t e ∧ R a b c) (.ex k
    (q := fun b (e : Env M (l :: Γ)) => ∃ a, a = f e.2 ∧ b = g e.2 ∧ e.1 = t e.2 ∧ R a b e.1) (.ex i
    (q := fun a (e : Env M (k :: l :: Γ)) => a = f e.2.2 ∧ e.1 = g e.2.2 ∧ e.2.1 = t e.2.2 ∧ R a e.1 e.2.1)
    ((Def.eq i v0 hf.vs.vs.vs).and ((Def.eq k v1 hg.vs.vs.vs).and ((Def.eq l v2 ht.vs.vs.vs).and h')))))).congr fun e => ?_
  constructor
  · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩; exact h
  · exact fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩
theorem Def.sub2 {i k : Nat} {R : M → M → Prop} (h : Def E [i,k,k] (fun e => R e.1 e.2.1))
    {Γ} {f g : Env M Γ → M} (hf : Tm Γ f i) (hg : Tm Γ g k) : Def E Γ (fun e => R (f e) (g e)) :=
  Def.sub3 (R := fun a b _ => R a b) h hf hg hg
theorem Def.sub1 {i : Nat} {R : M → Prop} (h : Def E [i,i,i] (fun e => R e.1))
    {Γ} {f : Env M Γ → M} (hf : Tm Γ f i) : Def E Γ (fun e => R (f e)) :=
  Def.sub3 (R := fun a _ _ => R a) h hf hf hf
end

/-- `|A| ≤ |B|`. -/
def Le (E : M → M → Prop) (A B : M) : Prop := ∃ f, Emb E f A B
/-- `z` codes the subset `s` of `Y` by the relation `R`. -/
def Cd (E : M → M → Prop) (R Y s z : M) : Prop := ∀ y, E y Y → (E y s ↔ SRel E R z y)
/-- `2^|Y| ≤ |Z|`: the subsets of `Y` are coded by the elements of a subset `D` of `Z`. -/
def PLe (E : M → M → Prop) (Y Z : M) : Prop := ∃ R D, ∀ s, (∀ q, E q s → E q Y) →
  ∃ z, (E z Z ∧ E z D ∧ Cd E R Y s z) ∧ ∀ z', E z' Z → E z' D → Cd E R Y s z' → z' = z
/-- `Y` has the largest size with `2^|Y| ≤ |Z|`. -/
def Lg (E : M → M → Prop) (Y Z : M) : Prop :=
  PLe E Y Z ∧ ∀ Y', (∀ q, E q Y' → E q Z) → PLe E Y' Z → Le E Y' Y
/-- Finiteness: every nonempty set of subsets of `A` has a minimal element. -/
def TF (E : M → M → Prop) (A : M) : Prop := ∀ F, (∀ Y, E Y F → ∀ q, E q Y → E q A) → (∃ Y, E Y F) →
  ∃ Y, E Y F ∧ ∀ Z, E Z F → (∀ q, E q Z → E q Y) → ∀ q, E q Y → E q Z

section
variable [Nonempty M]
theorem Def.emb {Γ i} {r a b : Env M Γ → M} (hr : Tm Γ r (i+3)) (ha : Tm Γ a (i+1)) (hb : Tm Γ b (i+1)) :
    Def E Γ (fun e => Emb E (r e) (a e) (b e)) := by
  refine Def.sub3 (R := Emb E) (Def.congr (p := fun (e : Env M [i+3,i+1,i+1]) => (∀ a b, SRel E e.1 a b → E a e.2.1 ∧ E b e.2.2.1) ∧
    (∀ a, E a e.2.1 → ∃ b, SRel E e.1 a b) ∧ ∀ a a' b b', SRel E e.1 a b → SRel E e.1 a' b' → (a = a' ↔ b = b'))
    (by st) fun e => ?_) hr ha hb
  exact ⟨fun h => ⟨fun {_ _} => h.1 _ _, fun {_} => h.2.1 _, fun {_ _ _ _} => h.2.2 _ _ _ _⟩,
    fun h => ⟨fun _ _ => h.ty, fun _ => h.ex, fun _ _ _ _ => h.iff⟩⟩
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.emb)
theorem Def.le {Γ i} {a b : Env M Γ → M} (ha : Tm Γ a (i+1)) (hb : Tm Γ b (i+1)) :
    Def E Γ (fun e => Le E (a e) (b e)) :=
  Def.sub2 (R := Le E) (Def.ex (i+3) (q := fun f (e : Env M [i+1,i+1,i+1]) => Emb E f e.1 e.2.1) (by st)) ha hb
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.le)
theorem Def.ple {Γ i} {a b : Env M Γ → M} (ha : Tm Γ a (i+1)) (hb : Tm Γ b (i+1)) :
    Def E Γ (fun e => PLe E (a e) (b e)) :=
  Def.sub2 (R := PLe E) (Def.ex (i+3) (q := fun R (e : Env M [i+1,i+1,i+1]) => ∃ D, ∀ s, (∀ q, E q s → E q e.1) →
    ∃ z, (E z e.2.1 ∧ E z D ∧ Cd E R e.1 s z) ∧ ∀ z', E z' e.2.1 → E z' D → Cd E R e.1 s z' → z' = z)
    (Def.ex (i+1) (by unfold Cd; st))) ha hb
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.ple)
theorem Def.lg {Γ i} {a b : Env M Γ → M} (ha : Tm Γ a (i+1)) (hb : Tm Γ b (i+1)) :
    Def E Γ (fun e => Lg E (a e) (b e)) := Def.sub2 (R := Lg E) (by unfold Lg; st) ha hb
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.lg)
theorem Def.tf {Γ i} {a : Env M Γ → M} (ha : Tm Γ a (i+1)) : Def E Γ (fun e => TF E (a e)) :=
  Def.sub1 (R := TF E) (by unfold TF; st) ha
macro_rules | `(tactic| st_step) => `(tactic| with_reducible apply Def.tf)
end

section
variable (h : IsBoffa0 E S j)
include h
theorem Le.sub {A B : M} (hs : ∀ x, E x A → E x B) : Le E A B := by
  haveI := h.ne
  obtain ⟨f, hf, _⟩ := emb_of h 0 (R := fun a b => a = b) (by st) (A := A) (B := B) (fun a ha => ⟨a, hs a ha, rfl⟩)
    fun a a' b b' _ _ _ _ h1 h2 => by subst h1; subst h2; exact Iff.rfl
  exact ⟨f, hf⟩
theorem Le.trans {A B C : M} : Le E A B → Le E B C → Le E A C := fun ⟨_, h1⟩ ⟨_, h2⟩ =>
  let ⟨k, hk, _⟩ := h1.comp h h2; ⟨k, hk⟩
/-- An injection that is not onto extends by one element. -/
theorem Emb.ext1 {A A' B a c f : M} (hf : Emb E f A B) (hA : ∀ x, E x A' → E x A ∨ x = a) (ha : ¬ E a A)
    (hc : E c B) (hfc : ∀ x, ¬ SRel E f x c) : Le E A' B := by
  haveI := h.ne
  have hh : ∀ y, ¬ SRel E f a y := fun y hy => ha (hf.ty hy).1
  obtain ⟨g, hg, _⟩ := emb_of h 0 (R := fun x b => SRel E f x b ∨ (x = a ∧ b = c)) (by st) (A := A') (B := B)
    (fun x hx => by
      rcases hA x hx with h1 | rfl
      · obtain ⟨b, hb⟩ := hf.ex h1; exact ⟨b, (hf.ty hb).2, .inl hb⟩
      · exact ⟨c, hc, .inr ⟨rfl, rfl⟩⟩) (fun x x' b b' _ _ _ _ h1 h2 => by
      rcases h1 with h1 | ⟨rfl, rfl⟩ <;> rcases h2 with h2 | ⟨rfl, rfl⟩
      · exact hf.iff h1 h2
      · exact ⟨fun e => absurd (e ▸ h1) (hh _), fun e => absurd (e ▸ h1) (hfc _)⟩
      · exact ⟨fun e => absurd (e ▸ h2) (hh _), fun e => absurd (e ▸ h2) (hfc _)⟩
      · simp)
  exact ⟨g, hg⟩
theorem Emb.onto {A B f : M} (hf : Emb E f A B) (ho : ∀ c, E c B → ∃ a, SRel E f a c) : Le E B A := by
  obtain ⟨A', g, hA, hg, _⟩ := hf.inv h
  exact (Le.sub h fun x hx => (hA x).2 (ho x hx)).trans h ⟨g, hg⟩
/-- `|A ∪ {a}| ≤ |B|` unless `|B| ≤ |A|`. -/
theorem Le.succ {A A' B a : M} (hl : Le E A B) (hn : ¬ Le E B A) (hA : ∀ x, E x A' → E x A ∨ x = a) :
    Le E A' B := by
  by_cases ha : E a A
  · exact (Le.sub h fun x hx => (hA x hx).elim id fun e => e ▸ ha).trans h hl
  obtain ⟨f, hf⟩ := hl
  by_cases hc : ∃ c, E c B ∧ ∀ x, ¬ SRel E f x c
  · obtain ⟨c, hc, hfc⟩ := hc; exact hf.ext1 h hA ha hc hfc
  · exact absurd (hf.onto h fun c hc' => Classical.byContradiction fun hh => hc ⟨c, hc', fun x hx => hh ⟨x, hx⟩⟩) hn

/-- Minimal elements of definable families of subsets of a finite set. -/
theorem TF.min {A : M} (hA : TF E A) {p : M → Prop} (hp : Def E [1] (fun e => p e.1))
    (hne : ∃ Y, S Y ∧ (∀ q, E q Y → E q A) ∧ p Y) :
    ∃ Y, S Y ∧ (∀ q, E q Y → E q A) ∧ p Y ∧ ∀ Z, S Z → p Z → (∀ q, E q Z → E q Y) → Z = Y := by
  obtain ⟨P, _, hP⟩ := pw_ex h A
  obtain ⟨F, _, hF⟩ := cmp h 1 hp P
  obtain ⟨Y0, a1, a2, a3⟩ := hne
  obtain ⟨Y, hY, hm⟩ := hA F (fun Y hY => ((hP Y).1 ((hF Y).1 hY).1).2) ⟨Y0, (hF _).2 ⟨(hP _).2 ⟨a1, a2⟩, a3⟩⟩
  obtain ⟨b1, b2⟩ := (hF Y).1 hY
  obtain ⟨b3, b4⟩ := (hP Y).1 b1
  exact ⟨Y, b3, b4, b2, fun Z c1 c2 c3 => h.ext _ _ c1 b3 fun q => ⟨c3 q,
    hm Z ((hF Z).2 ⟨(hP Z).2 ⟨c1, fun q hq => b4 q (c3 q hq)⟩, c2⟩) c3 q⟩⟩
theorem TF.max {A : M} (hA : TF E A) {p : M → Prop} (hp : Def E [1] (fun e => p e.1))
    (hne : ∃ Y, S Y ∧ (∀ q, E q Y → E q A) ∧ p Y) :
    ∃ Y, S Y ∧ (∀ q, E q Y → E q A) ∧ p Y ∧ ∀ Z, S Z → (∀ q, E q Z → E q A) → p Z → (∀ q, E q Y → E q Z) → Z = Y := by
  haveI := h.ne
  have co : ∀ Y, ∃ W, S W ∧ ∀ q, E q W ↔ E q A ∧ ¬ E q Y := fun Y => cmp h 0 (by st) A
  obtain ⟨P, _, hP⟩ := pw_ex h A
  obtain ⟨F, _, hF⟩ := cmp h 1 hp P
  obtain ⟨Y0, a1, a2, a3⟩ := hne
  obtain ⟨W0, c1, c2⟩ := co Y0
  have hF' : ∀ Y, E Y F ↔ (S Y ∧ ∀ q, E q Y → E q A) ∧ p Y := fun Y => by rw [hF, hP]
  obtain ⟨W, _, _, ⟨Y, d1, d2⟩, d3⟩ := hA.min h (p := fun W => ∃ Y, E Y F ∧ ∀ q, E q W ↔ E q A ∧ ¬ E q Y) (by st)
    ⟨W0, c1, fun q hq => ((c2 q).1 hq).1, Y0, (hF' _).2 ⟨⟨a1, a2⟩, a3⟩, c2⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := (hF' Y).1 d1
  refine ⟨Y, e1, e2, e3, fun Z f1 f2 f3 f4 => ?_⟩
  obtain ⟨V, g1, g2⟩ := co Z
  have := d3 V g1 ⟨Z, (hF' _).2 ⟨⟨f1, f2⟩, f3⟩, g2⟩ fun q hq =>
    (d2 q).2 ⟨((g2 q).1 hq).1, fun hh => ((g2 q).1 hq).2 (f4 q hh)⟩
  subst this
  refine h.ext _ _ f1 e1 fun q => ⟨fun hq => Classical.byContradiction fun hh => ?_, f4 q⟩
  exact ((g2 q).1 ((d2 q).2 ⟨f2 q hq, hh⟩)).2 hq
omit h in
theorem TF.sub {A B : M} (hA : TF E A) (hs : ∀ q, E q B → E q A) : TF E B :=
  fun F h1 h2 => hA F (fun Y hY q hq => hs q (h1 Y hY q hq)) h2

/-- A finite set is comparable with every set. -/
theorem TF.cmp {A : M} (hA : TF E A) (B : M) : Le E A B ∨ Le E B A := by
  haveI := h.ne
  by_cases hh : ∃ Y, S Y ∧ (∀ q, E q Y → E q A) ∧ ¬ Le E Y B
  · obtain ⟨Y, h1, h2, h3, h4⟩ := hA.min h (by st) hh
    refine .inr (Classical.byContradiction fun hn => h3 ?_)
    have : ∃ a, E a Y := Classical.byContradiction fun hy => h3 (Le.sub h fun x hx => absurd ⟨x, hx⟩ hy)
    obtain ⟨a, ha⟩ := this
    obtain ⟨Z, z1, z2⟩ := Dir.cmp h 0 (p := fun q => q ≠ a) (by st) Y
    have hZ : Le E Z B := Classical.byContradiction fun hZ => by
      have := h4 Z z1 hZ fun q hq => ((z2 q).1 hq).1
      subst this; exact ((z2 a).1 ha).2 rfl
    refine hZ.succ h (a := a) (fun hB => hn (hB.trans h (Le.sub h fun q hq => h2 q ((z2 q).1 hq).1))) fun x hx => ?_
    by_cases e : x = a
    · exact .inr e
    · exact .inl ((z2 x).2 ⟨hx, e⟩)
  · refine .inl (Classical.byContradiction fun hn => hh ?_)
    obtain ⟨A', a1, a2⟩ := Dir.cmp h 0 (p := fun _ => True) (by st) A
    exact ⟨A', a1, fun q hq => ((a2 q).1 hq).1, fun hl => hn ((Le.sub h fun q hq => (a2 q).2 ⟨hq, trivial⟩).trans h hl)⟩

/-- The pigeonhole principle. -/
theorem TF.pig {A f : M} (hA : TF E A) (hf : Emb E f A A) {c : M} (hc : E c A) : ∃ a, SRel E f a c := by
  haveI := h.ne
  refine Classical.byContradiction fun hh => ?_
  obtain ⟨A', a1, a2⟩ := Dir.cmp h 0 (p := fun _ => True) (by st) A
  obtain ⟨Y, y1, y2, ⟨g, hg⟩, y4⟩ := hA.min h (p := fun Y => Le E A Y) (by st)
    ⟨A', a1, fun q hq => ((a2 q).1 hq).1, Le.sub h fun q hq => (a2 q).2 ⟨hq, trivial⟩⟩
  obtain ⟨y, hy⟩ := hg.ex hc
  obtain ⟨Z, z1, z2⟩ := Dir.cmp h 0 (p := fun q => q ≠ y) (by st) Y
  obtain ⟨k, hk, hk'⟩ := hf.comp h hg
  obtain ⟨k', hk2, _⟩ := hk.restr h (A' := A) (B' := Z) (fun _ h => h) fun a b _ hab => (z2 b).2 ⟨(hk.ty hab).2, by
    rintro rfl
    obtain ⟨b', h1, h2⟩ := (hk' _ _).1 hab
    rw [(hg.iff h2 hy).2 rfl] at h1; exact hh ⟨a, h1⟩⟩
  have := y4 Z z1 ⟨k', hk2⟩ fun q hq => ((z2 q).1 hq).1
  subst this
  exact ((z2 y).1 (hg.ty hy).2).2 rfl

/-- `2^|Y| ≤ |Z|` is monotone. -/
theorem PLe.mono {Y Z Y1 Z1 : M} (hp : PLe E Y Z) (h1 : Le E Y1 Y) (h2 : Le E Z Z1) : PLe E Y1 Z1 := by
  haveI := h.ne
  obtain ⟨R, D, hR⟩ := hp
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  -- the codes used are those of the images `f[s]`
  obtain ⟨R1, hR1⟩ := rel_ex h 0 (R := fun z1 y1 => ∃ z y, SRel E g z z1 ∧ SRel E f y1 y ∧ SRel E R z y) (by st) Z1 Y1
  obtain ⟨I, _, hI⟩ := Dir.cmp h 0 (p := fun y => ∃ a, SRel E f a y) (by st) Y
  obtain ⟨D1, _, hD1⟩ := Dir.cmp h 0 (p := fun z1 => ∃ z, SRel E g z z1 ∧ E z D ∧ ∀ y, E y Y → SRel E R z y → E y I) (by st) Z1
  refine ⟨R1, D1, fun s hs => ?_⟩
  obtain ⟨t, _, ht⟩ := Dir.cmp h 0 (p := fun y => ∃ a, E a s ∧ SRel E f a y) (by st) Y
  have ht' : ∀ {a y}, SRel E f a y → (E y t ↔ E a s) := fun {a y} hay => (ht y).trans
    ⟨fun ⟨_, a', h3, h4⟩ => by rw [(hf.iff hay h4).2 rfl]; exact h3, fun ha => ⟨(hf.ty hay).2, a, ha, hay⟩⟩
  obtain ⟨z, ⟨hz, hzD, hzc⟩, hzu⟩ := hR t fun q hq => ((ht q).1 hq).1
  obtain ⟨z1, hz1⟩ := hg.ex hz
  refine ⟨z1, ⟨(hg.ty hz1).2, (hD1 _).2 ⟨(hg.ty hz1).2, z, hz1, hzD, fun y hy hh => ?_⟩, fun y1 hy1 => ?_⟩, fun w1 hw1 hw2 hw3 => ?_⟩
  · obtain ⟨_, a, _, ha⟩ := (ht y).1 ((hzc y hy).2 hh); exact (hI y).2 ⟨hy, a, ha⟩
  · obtain ⟨y, hy⟩ := hf.ex hy1
    rw [hR1, ← ht' hy, hzc y (hf.ty hy).2]
    refine ⟨fun h3 => ⟨(hg.ty hz1).2, hy1, z, y, hz1, hy, h3⟩, ?_⟩
    rintro ⟨_, _, z', y', h3, h4, h5⟩
    rw [(hg.iff hz1 h3).2 rfl, (hf.iff hy h4).1 rfl]; exact h5
  · obtain ⟨_, w, a1, a2, a3⟩ := (hD1 _).1 hw2
    have : w = z := hzu w (hg.ty a1).1 a2 fun y hy => by
      by_cases hi : E y I
      · obtain ⟨_, a, ha⟩ := (hI y).1 hi
        rw [ht' ha, hw3 a (hf.ty ha).1, hR1]
        refine ⟨?_, fun h5 => ⟨hw1, (hf.ty ha).1, w, y, a1, ha, h5⟩⟩
        rintro ⟨_, _, z', y', h3, h4, h5⟩
        rw [(hg.iff a1 h3).2 rfl, (hf.iff ha h4).1 rfl]; exact h5
      · exact ⟨fun h3 => absurd ((hI y).2 ⟨hy, let ⟨_, a, _, h4⟩ := (ht y).1 h3; ⟨a, h4⟩⟩) hi, fun h3 => absurd (a3 y hy h3) hi⟩
    subst this
    exact ((hg.iff a1 hz1).1 rfl)
/-- Cantor's theorem. -/
theorem PLe.cantor {Y Z : M} (hp : PLe E Y Z) : ¬ Le E Z Y := by
  haveI := h.ne
  rintro ⟨f, hf⟩
  obtain ⟨R, D, hR⟩ := hp
  obtain ⟨s, _, hs⟩ := Dir.cmp h 0 (p := fun y => ∃ z, SRel E f z y ∧ ¬ SRel E R z y) (by st) Y
  obtain ⟨z, ⟨hz, _, hc⟩, _⟩ := hR s fun q hq => ((hs q).1 hq).1
  obtain ⟨y, hy⟩ := hf.ex hz
  have : SRel E R z y ↔ ¬ SRel E R z y := (hc y (hf.ty hy).2).symm.trans ((hs y).trans
    ⟨fun ⟨_, z', h1, h2⟩ => by rwa [← (hf.iff h1 hy).2 rfl], fun hn => ⟨(hf.ty hy).2, z, hy, hn⟩⟩)
  exact iff_not_self this
theorem PLe.le {Y Z : M} (hY : TF E Y) (hp : PLe E Y Z) : Le E Y Z := (hY.cmp h Z).resolve_right (hp.cantor h)

/-- A nonempty finite set has a logarithm. -/
theorem Lg.ex {Z z0 : M} (hZ : TF E Z) (hz : E z0 Z) : ∃ Y, S Y ∧ (∀ q, E q Y → E q Z) ∧ Lg E Y Z := by
  haveI := h.ne
  obtain ⟨o, ho, h0⟩ := h.empty
  obtain ⟨D, hD⟩ := sg_ex h z0
  have p0 : PLe E o Z := ⟨o, D, fun s _ => ⟨z0, ⟨hz, (hD z0).2 rfl, fun y hy => absurd hy (h0 y)⟩, fun z' _ h1 _ => (hD z').1 h1⟩⟩
  obtain ⟨Y, y1, y2, y3, y4⟩ := hZ.max h (p := fun Y => PLe E Y Z) (by st) ⟨o, ho, fun q hq => absurd hq (h0 q), p0⟩
  refine ⟨Y, y1, y2, y3, fun Y' h1 h2 => ?_⟩
  refine Classical.byContradiction fun hn => ?_
  have hl := ((hZ.sub y2).cmp h Y').resolve_right hn
  have : ∃ a, E a Z ∧ ¬ E a Y := Classical.byContradiction fun hh => y3.cantor h (Le.sub h fun x hx =>
    Classical.byContradiction fun hx' => hh ⟨x, hx, hx'⟩)
  obtain ⟨a, ha, ha'⟩ := this
  obtain ⟨W, w1, w2⟩ := ins_ex h Y a
  have := y4 W w1 (fun q hq => ((w2 q).1 hq).elim (y2 q) fun e => e ▸ ha)
    (h2.mono h (hl.succ h hn fun x => (w2 x).1) (Le.sub h fun _ h => h)) fun q hq => (w2 q).2 (.inl hq)
  subst this; exact ha' ((w2 a).2 (.inr rfl))
/-- The logarithm is monotone, so it is unique up to size. -/
theorem Lg.mono {Y1 Z1 Y2 Z2 : M} (hY : TF E Y1) (h1 : Lg E Y1 Z1) (h2 : Lg E Y2 Z2) (hz : Le E Z1 Z2) : Le E Y1 Y2 := by
  obtain ⟨f, hf⟩ := (h1.1.le h hY).trans h hz
  obtain ⟨A, g, hA, hg, _⟩ := hf.inv h
  obtain ⟨k, hk, _⟩ := hf.restr h (A' := Y1) (B' := A) (fun _ h => h) fun a b _ hab => (hA b).2 ⟨a, hab⟩
  exact Le.trans h ⟨k, hk⟩ (h2.2 A (fun q hq => let ⟨a, ha⟩ := (hA q).1 hq; (hf.ty ha).2) (h1.1.mono h ⟨g, hg⟩ hz))
/-- If `|Z| = 2^|Y|`, then `Y` is the logarithm of `Z`. -/
theorem Lg.exact {Y Z R : M} (hY : TF E Y) (hZ : TF E Z) (hp : PLe E Y Z)
    (hR : ∀ z z', E z Z → E z' Z → (∀ y, E y Y → (SRel E R z y ↔ SRel E R z' y)) → z = z') : Lg E Y Z := by
  haveI := h.ne
  refine ⟨hp, fun Y' h1 h2 => Classical.byContradiction fun hn => ?_⟩
  obtain ⟨f, hf⟩ := (hY.cmp h Y').resolve_right hn
  have : ∃ c, E c Y' ∧ ∀ x, ¬ SRel E f x c := Classical.byContradiction fun hc =>
    hn (hf.onto h fun c hc' => Classical.byContradiction fun hh => hc ⟨c, hc', fun x hx => hh ⟨x, hx⟩⟩)
  obtain ⟨c, hc, hfc⟩ := this
  obtain ⟨R', D, hR'⟩ := h2
  obtain ⟨g, hg, hg'⟩ := emb_of h 0 (R := fun z w => E w D ∧ ∀ y', E y' Y' → ((∃ y, SRel E f y y' ∧ SRel E R z y) ↔ SRel E R' w y'))
    (by st) (A := Z) (B := Z) (fun z hz => by
      obtain ⟨s, _, hs⟩ := Dir.cmp h 0 (p := fun y' => ∃ y, SRel E f y y' ∧ SRel E R z y) (by st) Y'
      obtain ⟨w, ⟨w1, w2, w3⟩, _⟩ := hR' s fun q hq => ((hs q).1 hq).1
      exact ⟨w, w1, w2, fun y' hy' => ⟨fun hh => (w3 y' hy').1 ((hs y').2 ⟨hy', hh⟩), fun hh => ((hs y').1 ((w3 y' hy').2 hh)).2⟩⟩)
    (fun z z' w w' hz hz' hw hw' ⟨d1, e1⟩ ⟨d2, e2⟩ => by
      constructor
      · rintro rfl
        obtain ⟨s, _, hs⟩ := Dir.cmp h 0 (p := fun y' => ∃ y, SRel E f y y' ∧ SRel E R z y) (by st) Y'
        obtain ⟨v, _, hv⟩ := hR' s fun q hq => ((hs q).1 hq).1
        have k : ∀ u, (∀ y', E y' Y' → ((∃ y, SRel E f y y' ∧ SRel E R z y) ↔ SRel E R' u y')) → Cd E R' Y' s u :=
          fun u hu y' hy' => (hs y').trans ⟨fun hh => (hu y' hy').1 hh.2, fun hh => ⟨hy', (hu y' hy').2 hh⟩⟩
        rw [hv w hw d1 (k w e1), hv w' hw' d2 (k w' e2)]
      · rintro rfl
        have k : ∀ {z z'}, (∀ y', E y' Y' → ((∃ y, SRel E f y y' ∧ SRel E R z y) ↔ SRel E R' w y')) →
            (∀ y', E y' Y' → ((∃ y, SRel E f y y' ∧ SRel E R z' y) ↔ SRel E R' w y')) → ∀ y, E y Y → SRel E R z y → SRel E R z' y := by
          intro z z' e1 e2 y hy hzy
          obtain ⟨y', hy'⟩ := hf.ex hy
          obtain ⟨y2, h3, h4⟩ := (e2 y' (hf.ty hy').2).2 ((e1 y' (hf.ty hy').2).1 ⟨y, hy', hzy⟩)
          rw [(hf.iff hy' h3).2 rfl]; exact h4
        exact hR z z' hz hz' fun y hy => ⟨k e1 e2 y hy, k e2 e1 y hy⟩)
  obtain ⟨w, ⟨w1, _, w3⟩, _⟩ := hR' Y' fun _ h => h
  obtain ⟨z, hz⟩ := hZ.pig h hg w1
  obtain ⟨y, h3, _⟩ := (((hg' _ _).1 hz).2.2.2 c hc).2 ((w3 c hc).1 hc)
  exact hfc y h3
end
end IZ.Dir
