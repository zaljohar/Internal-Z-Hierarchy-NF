/-
Boffa set theory in the form of version 3 (full ZF with an automorphism and Boffa's shift of
cardinals) satisfies all axioms of the starting theory `IsBoffa`.
-/
import InternalZ.Direct.Full
namespace IZ
universe u

section
variable {M : Type u} (E : M → M → Prop)
/-- `z = x ∪ {x}`. -/
def Suc (x z : M) : Prop := ∀ w, E w z ↔ E w x ∨ w = x
/-- `p` is the power set of `x`. -/
def Pow (x p : M) : Prop := ∀ z, E z p ↔ ∀ w, E w z → E w x
/-- `a` and `b` are equinumerous; the bijection is a set of Kuratowski pairs. -/
def Equi (a b : M) : Prop := ∃ g,
  (∀ x, E x a → ∃ y, (E y b ∧ SRel E g x y) ∧ ∀ y', E y' b ∧ SRel E g x y' → y' = y) ∧
  ∀ y, E y b → ∃ x, (E x a ∧ SRel E g x y) ∧ ∀ x', E x' a ∧ SRel E g x' y → x' = x
/-- `κ` is the Scott cardinal of `a`: the set of the sets equinumerous to `a` of least rank. -/
def Scott (lower : M → M → Prop) (κ a : M) : Prop :=
  (∃ x, E x κ) ∧ ∀ x, E x κ ↔ Equi E x a ∧ ∀ y, Equi E y a → ¬ lower y x
end

/-- The theory of version 3: all of ZF, with Foundation and with Separation and Replacement for all
formulas of `∈, =`; an automorphism `j`; and a cardinal `κ` with `j(κ) = 2^κ`.  As in version 3, any
relation `lower` is allowed for the comparison of ranks in the definition of Scott cardinals. -/
structure IsBoffaZF {M : Type u} (E : M → M → Prop) (lower : M → M → Prop) (j : M → M) : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  empty : ∃ x, ∀ z, ¬ E z x
  pairing : ∀ x y, ∃ s, ∀ z, E z s ↔ z = x ∨ z = y
  union : ∀ x, ∃ s, ∀ z, E z s ↔ ∃ y, E z y ∧ E y x
  power : ∀ x, ∃ s, Pow E x s
  infinity : ∃ a, (∃ e, (∀ x, ¬ E x e) ∧ E e a) ∧ ∀ x, E x a → ∃ y, E y a ∧ Suc E x y
  foundation : ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a
  sep : ∀ φ : Fm, ∀ (v : Nat → M) a, ∃ b, ∀ x, E x b ↔ E x a ∧ φ.sat E (upd v 0 x)
  rep : ∀ φ : Fm, ∀ (v : Nat → M) a,
    (∀ x, E x a → ∃ y, φ.sat E (upd (upd v 0 x) 1 y) ∧ ∀ y', φ.sat E (upd (upd v 0 x) 1 y') → y' = y) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ φ.sat E (upd (upd v 0 x) 1 y)
  j_inj : ∀ x y, j x = j y → x = y
  j_surj : ∀ y, ∃ x, j x = y
  j_mem : ∀ x y, E (j x) (j y) ↔ E x y
  shift : ∃ κ a c, E a κ ∧ Scott E lower κ a ∧ Pow E a c ∧ Scott E lower (j κ) c

namespace Dir
variable {M : Type u} {E lower : M → M → Prop} {j : M → M}
section
variable (h : IsBoffaZF E lower j)
include h
theorem zf_irrefl (x : M) : ¬ E x x := fun hx => by
  obtain ⟨s, hs⟩ := h.pairing x x
  obtain ⟨y, hy, hz⟩ := h.foundation s ⟨x, (hs x).2 (.inl rfl)⟩
  have : y = x := or_self_iff.1 ((hs y).1 hy)
  subst this; exact hz y hx hy
theorem zf_no2 {x y : M} (h1 : E x y) : ¬ E y x := fun h2 => by
  obtain ⟨s, hs⟩ := h.pairing x y
  obtain ⟨z, hz, hz'⟩ := h.foundation s ⟨x, (hs x).2 (.inl rfl)⟩
  rcases (hs z).1 hz with rfl | rfl
  · exact hz' _ h2 ((hs _).2 (.inr rfl))
  · exact hz' _ h1 ((hs _).2 (.inl rfl))
theorem zf_core : IsBoffa0 E (fun _ => True) j where
  ext x y _ _ := h.ext x y
  nonempty_set _ _ _ := trivial
  empty := h.empty.imp fun _ h => ⟨trivial, h⟩
  pairing x y := (h.pairing x y).imp fun _ h => ⟨trivial, h⟩
  union x := (h.union x).imp fun _ h => ⟨trivial, h⟩
  power x := (h.power x).imp fun _ h => ⟨trivial, h⟩
  sep φ _ v a := (h.sep φ v a).imp fun _ h => ⟨trivial, h⟩
  irrefl := zf_irrefl h
  j_set _ := Iff.rfl
  j_inj := h.j_inj
  j_surj := h.j_surj
  j_mem := h.j_mem
theorem zf_ne : Nonempty M := (zf_core h).ne
theorem fcmp {p : M → Prop} (hp : FDef E [0] (fun e => p e.1)) (a : M) : ∃ b, ∀ x, E x b ↔ E x a ∧ p x :=
  haveI := zf_ne h; fsep h.sep hp a

section
variable [Nonempty M]
omit h
theorem FDef.suc {Γ i k} {a b : Env M Γ → M} (ha : Tm Γ a i) (hb : Tm Γ b k) :
    FDef E Γ (fun e => Suc E (a e) (b e)) := .sub2 (R := Suc E) (by unfold Suc; fo) ha hb
theorem FDef.pow {Γ i k} {a b : Env M Γ → M} (ha : Tm Γ a i) (hb : Tm Γ b k) :
    FDef E Γ (fun e => Pow E (a e) (b e)) := .sub2 (R := Pow E) (by unfold Pow; fo) ha hb
end
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply FDef.suc)
macro_rules | `(tactic| fo_step) => `(tactic| with_reducible apply FDef.pow)

/-- Replacement for partial functions. -/
theorem frep {R : M → M → Prop} (hR : FDef E [0,0,0] (fun e => R e.1 e.2.1)) (a : M)
    (hf : ∀ x, E x a → ∀ y y', R x y → R x y' → y = y') : ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  haveI := zf_ne h
  obtain ⟨a', ha'⟩ := fcmp h (p := fun x => ∃ y, R x y) (.ex (q := fun y (e : Env M [0]) => R e.1 y) (.sub2 hR v1 v0)) a
  obtain ⟨d⟩ := zf_ne h
  obtain ⟨φ, w, h2⟩ : FDef E [0,0] (fun e => R e.2.1 e.1) := .sub2 hR v1 v0
  have hr2 : ∀ x y, (fun n => upd (upd (val (ctx d [] ⟨⟩) w) 0 x) 2 y n) = val (ctx d [0,0] (y, x, ⟨⟩)) w := fun x y => by
    have e1 : upd (val (ctx d [] ⟨⟩) w) (2*0) x = val (ctx d [0] (x, ⟨⟩)) w :=
      (val_upd (ctx d [] ⟨⟩) w 0 x).trans (by rw [ctx_cons]; rfl)
    have e2 : upd (val (ctx d [0] (x, ⟨⟩)) w) (2*1) y = val (ctx d [0,0] (y, x, ⟨⟩)) w :=
      (val_upd (ctx d [0] (x, ⟨⟩)) w 1 y).trans (by rw [ctx_cons (Γ := [0])]; rfl)
    show upd (upd (val (ctx d [] ⟨⟩) w) (2*0) x) (2*1) y = _
    rw [e1, e2]
  -- exchange the variables 1 and 2
  let s : Nat → Nat := fun n => if n = 1 then 2 else if n = 2 then 1 else n
  have hs : ∀ a b, s a = s b → a = b := fun a b e => by simp only [s] at e; grind
  let v : Nat → M := fun n => val (ctx d [] ⟨⟩) w (s n)
  have key : ∀ x y, (φ.ren s).sat E (upd (upd v 0 x) 1 y) ↔ R x y := fun x y => by
    refine Iff.trans ?_ (h2 d (y, x, ⟨⟩))
    rw [sat_ren hs, ← hr2]
    have : (fun n => upd (upd v 0 x) 1 y (s n)) = fun n => upd (upd (val (ctx d [] ⟨⟩) w) 0 x) 2 y n := by
      funext n; simp only [upd, v, s]; grind
    rw [this]
  obtain ⟨b, hb⟩ := h.rep (φ.ren s) v a' fun x hx => by
    obtain ⟨hx, y, hy⟩ := (ha' x).1 hx
    exact ⟨y, (key _ _).2 hy, fun y' h' => hf x hx _ _ ((key _ _).1 h') hy⟩
  refine ⟨b, fun y => (hb y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, h'⟩; exact ⟨x, ((ha' x).1 hx).1, (key _ _).1 h'⟩
  · rintro ⟨x, hx, h'⟩; exact ⟨x, (ha' x).2 ⟨hx, y, h'⟩, (key _ _).2 h'⟩

theorem suc_ex (x : M) : ∃ z, Suc E x z := let ⟨z, _, hz⟩ := ins_ex (zf_core h) x x; ⟨z, hz⟩
theorem suc_inj {x x' z : M} (h1 : Suc E x z) (h2 : Suc E x' z) : x = x' := by
  rcases (h2 x).1 ((h1 x).2 (.inr rfl)) with a | a
  · rcases (h1 x').1 ((h2 x').2 (.inr rfl)) with b | b
    · exact absurd b (zf_no2 h a)
    · exact b.symm
  · exact a
theorem suc_uniq {x z z' : M} (h1 : Suc E x z) (h2 : Suc E x z') : z = z' :=
  h.ext _ _ fun w => (h1 w).trans (h2 w).symm

/-- `W` is generated from `a` by the function `G`. -/
structure Gen (E G : M → M → Prop) (a W : M) : Prop where
  base : E a W
  step : ∀ x y, E x W → G x y → E y W
  ind : ∀ B, E a B → (∀ x y, E x W → E x B → G x y → E y B) → ∀ x, E x W → E x B
theorem Gen.induct {G : M → M → Prop} {a W : M} (hW : Gen E G a W) {p : M → Prop} (hp : FDef E [0] (fun e => p e.1))
    (h0 : p a) (h1 : ∀ x y, E x W → p x → G x y → p y) : ∀ x, E x W → p x := fun x hx => by
  obtain ⟨B, hB⟩ := fcmp h hp W
  refine ((hB x).1 (hW.ind B ((hB a).2 ⟨hW.base, h0⟩) (fun x y hx hxB hxy => ?_) x hx)).2
  exact (hB y).2 ⟨hW.step x y hx hxy, h1 x y hx ((hB x).1 hxB).2 hxy⟩
theorem Gen.cases {G : M → M → Prop} (hG : FDef E [0,0,0] (fun e => G e.1 e.2.1)) {a W : M} (hW : Gen E G a W) :
    ∀ x, E x W → x = a ∨ ∃ y, E y W ∧ G y x := by
  haveI := zf_ne h
  refine hW.induct h (.or (by fo) (.ex (q := fun y (e : Env M [0]) => E y W ∧ G y e.1) (.and (by fo) (.sub2 hG v0 v1)))) (.inl rfl) ?_
  exact fun x y hx _ hxy => .inr ⟨x, hx, hxy⟩

theorem omega_ex : ∃ o ω, (∀ z, ¬ E z o) ∧ Gen E (Suc E) o ω := by
  haveI := zf_ne h
  obtain ⟨a, ⟨o, ho, hoa⟩, hs⟩ := h.infinity
  obtain ⟨ω, hω⟩ := fcmp h (p := fun x => ∀ I, E o I → (∀ y z, E y I → Suc E y z → E z I) → E x I) (by fo) a
  have ha : ∀ y z, E y a → Suc E y z → E z a := fun y z hy hyz => by
    obtain ⟨z', h1, h2⟩ := hs y hy; rw [suc_uniq h hyz h2]; exact h1
  refine ⟨o, ω, ho, (hω o).2 ⟨hoa, fun I h1 _ => h1⟩, fun x y hx hxy => ?_, fun B h1 h2 x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := (hω x).1 hx
    exact (hω y).2 ⟨ha _ _ h1 hxy, fun I h3 h4 => h4 _ _ (h2 I h3 h4) hxy⟩
  · obtain ⟨B', hB'⟩ := fcmp h (p := fun x => E x B) (by fo) ω
    exact ((hB' x).1 (((hω x).1 hx).2 B' ((hB' o).2 ⟨(hω o).2 ⟨hoa, fun I h1 _ => h1⟩, h1⟩) fun y z hy hyz => by
      obtain ⟨h3, h4⟩ := (hB' y).1 hy
      obtain ⟨h5, h6⟩ := (hω y).1 h3
      exact (hB' z).2 ⟨(hω z).2 ⟨ha _ _ h5 hyz, fun I h3 h4 => h4 _ _ (h6 I h3 h4) hyz⟩, h2 _ _ h3 h4 hyz⟩)).2

/-- Iteration of a definable function. -/
theorem gen_ex {G : M → M → Prop} (hG : FDef E [0,0,0] (fun e => G e.1 e.2.1)) (hf : ∀ x, ∃ y, G x y)
    (hu : ∀ x y y', G x y → G x y' → y = y') (a : M) : ∃ W, Gen E G a W := by
  haveI := zf_ne h
  obtain ⟨o, ω, ho, hω⟩ := omega_ex h
  let Der : M → Prop := fun r => ∀ k z, SRel E r k z → (k = o ∧ z = a) ∨ ∃ k' z', SRel E r k' z' ∧ Suc E k' k ∧ G z' z
  let Rec : M → M → Prop := fun n y => ∃ r, Der r ∧ SRel E r n y
  have hRec : FDef E [0,0,0] (fun e => Rec e.1 e.2.1) := by
    refine .ex (q := fun r (e : Env M [0,0,0]) => Der r ∧ SRel E r e.1 e.2.1) (.and ?_ (by fo))
    refine .all (q := fun k (e : Env M [0,0,0,0]) => ∀ z, SRel E e.1 k z → (k = o ∧ z = a) ∨ ∃ k' z', SRel E e.1 k' z' ∧ Suc E k' k ∧ G z' z)
      (.all (q := fun z (e : Env M [0,0,0,0,0]) => SRel E e.2.1 e.1 z → (e.1 = o ∧ z = a) ∨
        ∃ k' z', SRel E e.2.1 k' z' ∧ Suc E k' e.1 ∧ G z' z) (.imp (by fo) (.or (by fo) ?_)))
    exact .ex (q := fun k' (e : Env M [0,0,0,0,0,0]) => ∃ z', SRel E e.2.2.1 k' z' ∧ Suc E k' e.2.1 ∧ G z' e.1)
      (.ex (q := fun z' (e : Env M [0,0,0,0,0,0,0]) => SRel E e.2.2.2.1 e.1 z' ∧ Suc E e.1 e.2.2.1 ∧ G z' e.2.1)
        (.and (by fo) (.and (by fo) (.sub2 hG v0 v2))))
  have add : ∀ r k z, ∃ r', ∀ u v, SRel E r' u v ↔ SRel E r u v ∨ (u = k ∧ v = z) := fun r k z => by
    obtain ⟨p, hp⟩ := spair_ex (zf_core h) k z
    obtain ⟨r', _, hr'⟩ := ins_ex (zf_core h) r p
    refine ⟨r', fun u v => ⟨?_, ?_⟩⟩
    · rintro ⟨q, hq, hquv⟩
      rcases (hr' q).1 hq with h1 | rfl
      · exact .inl ⟨q, h1, hquv⟩
      · exact .inr (spair_inj (zf_core h) hquv hp)
    · rintro (⟨q, hq, hquv⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, (hr' q).2 (.inl hq), hquv⟩
      · exact ⟨p, (hr' p).2 (.inr rfl), hp⟩
  have r0 : Rec o a := by
    obtain ⟨r, hr⟩ := add o o a
    refine ⟨r, fun k z hkz => ?_, (hr _ _).2 (.inr ⟨rfl, rfl⟩)⟩
    rcases (hr k z).1 hkz with ⟨p, hp, _⟩ | h1
    · exact absurd hp (ho p)
    · exact .inl h1
  have rs : ∀ {k k' z z'}, Rec k z → Suc E k k' → G z z' → Rec k' z' := by
    rintro k k' z z' ⟨r, h1, h2⟩ h3 h4
    obtain ⟨r', hr⟩ := add r k' z'
    refine ⟨r', fun u v huv => ?_, (hr _ _).2 (.inr ⟨rfl, rfl⟩)⟩
    rcases (hr u v).1 huv with h5 | ⟨rfl, rfl⟩
    · exact (h1 u v h5).imp id fun ⟨a, b, h6, h7⟩ => ⟨a, b, (hr _ _).2 (.inl h6), h7⟩
    · exact .inr ⟨k, z, (hr _ _).2 (.inl h2), h3, h4⟩
  have i0 : ∀ {y}, Rec o y → y = a := by
    rintro y ⟨r, h1, h2⟩
    rcases h1 _ _ h2 with h3 | ⟨k, _, _, h4, _⟩
    · exact h3.2
    · exact absurd ((h4 k).2 (.inr rfl)) (ho k)
  have is : ∀ {k k' y}, Rec k' y → Suc E k k' → ∃ z, Rec k z ∧ G z y := by
    rintro k k' y ⟨r, h1, h2⟩ h3
    rcases h1 _ _ h2 with ⟨rfl, _⟩ | ⟨u, z, h4, h5, h6⟩
    · exact absurd ((h3 k).2 (.inr rfl)) (ho k)
    · rw [suc_inj h h3 h5]; exact ⟨z, ⟨r, h1, h4⟩, h6⟩
  have uq : ∀ n, E n ω → ∀ y y', Rec n y → Rec n y' → y = y' := by
    refine hω.induct h (.all (q := fun y (e : Env M [0]) => ∀ y', Rec e.1 y → Rec e.1 y' → y = y') (.all
      (q := fun y' (e : Env M [0,0]) => Rec e.2.1 e.1 → Rec e.2.1 y' → e.1 = y')
      (.imp (.sub2 hRec v2 v1) (.imp (.sub2 hRec v2 v0) (by fo))))) (fun y y' h1 h2 => (i0 h1).trans (i0 h2).symm) ?_
    intro k k' _ ih hk y y' h1 h2
    obtain ⟨z, h3, h4⟩ := is h1 hk
    obtain ⟨z', h5, h6⟩ := is h2 hk
    rw [ih _ _ h3 h5] at h4; exact hu _ _ _ h4 h6
  obtain ⟨W, hW⟩ := frep h hRec ω uq
  refine ⟨W, (hW a).2 ⟨o, hω.base, r0⟩, fun x y hx hxy => ?_, fun B h1 h2 x hx => ?_⟩
  · obtain ⟨n, hn, h1⟩ := (hW x).1 hx
    obtain ⟨n', hn'⟩ := suc_ex h n
    exact (hW y).2 ⟨n', hω.step _ _ hn hn', rs h1 hn' hxy⟩
  · obtain ⟨n, hn, h3⟩ := (hW x).1 hx
    refine hω.induct h (p := fun n => ∀ y, Rec n y → E y B) (.all (q := fun y (e : Env M [0]) => Rec e.1 y → E y B)
      (.imp (.sub2 hRec v1 v0) (by fo))) (fun y hy => i0 hy ▸ h1) ?_ n hn x h3
    intro k k' hk ih hkk y hy
    obtain ⟨z, h4, h5⟩ := is hy hkk
    exact h2 _ _ ((hW z).2 ⟨k, hk, h4⟩) (ih z h4) h5

/-- Every set is included in a transitive set. -/
theorem zf_cover (x : M) : ∃ t, STrans E t ∧ ∀ z, E z x → E z t := by
  haveI := zf_ne h
  obtain ⟨W, hW⟩ := gen_ex h (G := fun u v => ∀ z, E z v ↔ E z u ∨ ∃ y, E z y ∧ E y u) (by fo)
    (fun u => by
      obtain ⟨s, hs⟩ := h.union u
      obtain ⟨v, _, hv⟩ := un_ex (zf_core h) u s
      exact ⟨v, fun z => (hv z).trans (or_congr Iff.rfl (hs z))⟩)
    (fun u v v' h1 h2 => h.ext _ _ fun z => (h1 z).trans (h2 z).symm) x
  obtain ⟨t, ht⟩ := h.union W
  refine ⟨t, fun y hy z hz => ?_, fun z hz => (ht z).2 ⟨x, hz, hW.base⟩⟩
  obtain ⟨u, h1, h2⟩ := (ht y).1 hy
  obtain ⟨s, hs⟩ := h.union u
  obtain ⟨v, _, hv⟩ := un_ex (zf_core h) u s
  exact (ht z).2 ⟨v, (hv z).2 (.inr ((hs z).2 ⟨y, hz, h1⟩)),
    hW.step _ _ h2 fun z => (hv z).trans (or_congr Iff.rfl (hs z))⟩

/-- Foundation gives acyclicity. -/
theorem zf_acyc (y : M) : ¬ SDesc E y y := fun hy => by
  haveI := zf_ne h
  obtain ⟨s, hs⟩ := h.pairing y y
  obtain ⟨t, ht, hst⟩ := zf_cover h s
  obtain ⟨A, hA⟩ := fcmp h (p := fun z => SDesc E z y ∧ SDesc E y z) (by fo) t
  obtain ⟨z, hz, hmin⟩ := h.foundation A ⟨y, (hA y).2 ⟨hst y ((hs y).2 (.inl rfl)), hy, hy⟩⟩
  obtain ⟨hzt, hzy, hyz⟩ := (hA z).1 hz
  have up : ∀ w, E w z → SDesc E w y := fun w hw t ht h1 => ht z (hzy t ht h1) w hw
  obtain ⟨t', ht', hz'⟩ := zf_cover h z
  obtain ⟨T, hT⟩ := fcmp h (p := fun u => E u z ∨ ∃ w, E w z ∧ SDesc E u w) (by fo) t'
  have : E y T := hyz T (fun u hu q hq => by
    obtain ⟨h1, h2⟩ := (hT u).1 hu
    refine (hT q).2 ⟨ht' u h1 q hq, .inr ?_⟩
    rcases h2 with h2 | ⟨w, h2, h3⟩
    · exact ⟨u, h2, fun _ _ h => h q hq⟩
    · exact ⟨w, h2, fun t ht h => ht u (h3 t ht h) q hq⟩) fun u hu => (hT u).2 ⟨hz' u hu, .inl hu⟩
  rcases ((hT y).1 this).2 with h1 | ⟨w, h1, h2⟩
  · exact hmin y h1 ((hA y).2 ⟨hst y ((hs y).2 (.inl rfl)), hy, hy⟩)
  · exact hmin w h1 ((hA w).2 ⟨ht z hzt w h1, up w h1, h2⟩)
end
end Dir
end IZ
