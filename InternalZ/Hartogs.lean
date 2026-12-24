/-
With unrestricted Separation and Replacement the axioms H1 and H4 are inconsistent,
provided that the values of `e` have no elements.
The argument compares the Hartogs numbers of the tiers along the chain.
-/
import InternalZ.Uniform
import InternalZ.Pairs
namespace IZ
universe u
variable {U : Type u}

/-- The axioms used: those of `ZF` with urelements, without Infinity and Foundation. -/
structure Str.ZFU (A : Str U) : Prop where
  ext : ∀ x y, A.IsSet x → A.IsSet y → (∀ z, A.mem z x ↔ A.mem z y) → x = y
  empty : ∀ x, ¬ A.mem x A.emp
  pairing : ∀ x y, ∃ s, A.IsSet s ∧ A.UPair s x y
  union : ∀ x, ∃ s, A.IsSet s ∧ ∀ z, A.mem z s ↔ ∃ y, A.mem z y ∧ A.mem y x
  power : ∀ x, ∃ s, A.IsSet s ∧ ∀ z, A.mem z s ↔ A.Sub z x
  sep : ∀ φ v, A.Sep φ v
  rep : ∀ φ v, A.Rep φ v

theorem Str.ZFU.ep {A : Str U} (h : A.ZFU) : A.EP := ⟨h.ext, h.pairing⟩

/-- Definability with parameters in one structure. -/
abbrev DA (A : Str U) (Γ : List Nat) (p : Env U Γ → Prop) : Prop :=
  Un (I := Unit) (U := fun _ => U) (fun _ => A.mem) True Γ (fun _ e => p e)

section
variable {A : Str U} [Nonempty U]

theorem Str.ZFU.sep' (H : A.ZFU) {p : U → Prop} (h : DA A [0] (fun e => p e.1)) (a : U) :
    ∃ b, A.IsSet b ∧ ∀ x, A.mem x b ↔ A.mem x a ∧ p x := by
  obtain ⟨φ, w0, h⟩ := h
  obtain ⟨b, h1, h2⟩ := H.sep φ (val (ctx a [] ⟨⟩) (w0 ())) a
  refine ⟨b, h1, fun x => (h2 x).trans (and_congr_right fun _ => ?_)⟩
  have := h w0 (fun _ => rfl) () a (x, ⟨⟩)
  rw [ctx_cons, ← val_upd] at this; exact this

def s12 (n : Nat) : Nat := if n = 1 then 2 else if n = 2 then 1 else n
theorem s12_inj : ∀ x y, s12 x = s12 y → x = y := by intro x y; simp only [s12]; grind

theorem Str.ZFU.rep' (H : A.ZFU) {p : U → U → Prop} (h : DA A [0, 0] (fun e => p e.2.1 e.1)) (a : U)
    (hf : ∀ x y y', A.mem x a → p x y → p x y' → y = y') :
    ∃ b, A.IsSet b ∧ ∀ y, A.mem y b ↔ ∃ x, A.mem x a ∧ p x y := by
  obtain ⟨φ, w0, h⟩ := h
  let v : Nat → U := fun n => val (ctx a [] ⟨⟩) (w0 ()) (s12 n)
  have key : ∀ x y, (φ.ren s12).sat A.mem (upd (upd v 0 x) 1 y) ↔ p x y := fun x y => by
    have h' := h w0 (fun _ => rfl) () a (y, x, ⟨⟩)
    rw [ctx_cons, ← val_upd, ctx_cons, ← val_upd] at h'
    rw [sat_ren s12_inj]
    have : (fun n => upd (upd v 0 x) 1 y (s12 n)) = upd (upd (val (ctx a [] ⟨⟩) (w0 ())) 0 x) 2 y := by
      funext n; simp only [upd, v, s12]; grind
    rw [this]; exact h'
  obtain ⟨b, h1, h2⟩ := H.rep (φ.ren s12) v a (fun x hx y y' h1 h2 =>
    hf x y y' hx ((key _ _).1 h1) ((key _ _).1 h2))
  exact ⟨b, h1, fun y => (h2 y).trans (by simp only [key])⟩

namespace Hart
variable (A)
/-- `x ≤ α`: `x ∈ α` or `x = α`. -/
def Lt (x α : U) : Prop := A.mem x α ∨ x = α
/-- Von Neumann ordinals. -/
def Ord (α : U) : Prop := A.IsSet α ∧ (∀ x, A.mem x α → A.IsSet x) ∧
  (∀ x, A.mem x α → ∀ y, A.mem y x → A.mem y α) ∧
  (∀ x, A.mem x α → ∀ y, A.mem y x → ∀ z, A.mem z y → A.mem z x) ∧
  ∀ Y, A.NE Y → A.Sub Y α → ∃ m, A.mem m Y ∧ ∀ z, A.mem z Y → ¬ A.mem z m
/-- `f` is injective from `{β : β ≤ α}` to `X`. -/
def Emb (f α X : U) : Prop :=
  (∀ β, Lt A β α → ∃ y, A.mem y X ∧ A.App f β y ∧ ∀ y', A.App f β y' → y' = y) ∧
  ∀ β γ y, Lt A β α → Lt A γ α → A.App f β y → A.App f γ y → β = γ
/-- `y = f γ` for some `γ ≤ β`. -/
def Im (f β y : U) : Prop := ∃ γ, Lt A γ β ∧ A.App f γ y
def Seg (f β s : U) : Prop := A.IsSet s ∧ ∀ y, A.mem y s ↔ Im A f β y
/-- The code of `f`: the set of its initial segments. -/
def Code (f α c : U) : Prop := A.IsSet c ∧ ∀ s, A.mem s c ↔ ∃ β, Lt A β α ∧ Seg A f β s
def KK (X α k : U) : Prop := A.IsSet k ∧ ∀ c, A.mem c k ↔ ∃ f, Emb A f α X ∧ Code A f α c
def Good (X α : U) : Prop := Ord A α ∧ ∃ f, Emb A f α X
/-- `η` is the set of the ordinals `α` such that `α + 1` injects into `X`. -/
def Eta (X η : U) : Prop := A.IsSet η ∧ ∀ α, A.mem α η ↔ Good A X α

macro "ha" : tactic => `(tactic| (
  try unfold Eta
  try unfold KK
  try unfold Good
  try unfold Code
  try unfold Seg
  try unfold Im
  try unfold Emb
  try unfold Ord
  try unfold Lt
  try unfold Str.App
  try unfold Str.OPair
  try unfold Str.Sing Str.UPair
  try unfold Str.IsSet
  try unfold Str.NE
  try unfold Str.Sub
  undef))

variable {A} (H : A.ZFU)
include H

/-- A definable relation between two sets is given by a set of pairs. -/
theorem rel {R : U → U → Prop} (hR : DA A [0, 0] (fun e => R e.2.1 e.1)) (D Y : U)
    (hD : ∀ x y, R x y → A.mem x D ∧ A.mem y Y) : ∃ f, ∀ x y, A.App f x y ↔ R x y := by
  obtain ⟨q, _, hq⟩ := H.pairing D Y
  obtain ⟨W, _, hW⟩ := H.union q
  obtain ⟨P1, _, h1⟩ := H.power W
  obtain ⟨P2, _, h2⟩ := H.power P1
  have hR' : DA A [0, 0, 0] (fun e => R e.2.1 e.1) :=
    (Un.wk2 hR)
  obtain ⟨f, _, hf⟩ := H.sep' (p := fun p => ∃ x y, R x y ∧ A.OPair p x y) (by
    unfold Str.OPair Str.Sing Str.UPair
    refine Un.ex (Un.ex (Un.and hR' ?_)); undef) P2
  refine ⟨f, fun x y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨p, hp, ho⟩
    obtain ⟨_, x', y', h, ho'⟩ := (hf p).1 hp
    obtain ⟨rfl, rfl⟩ := opair_inj H.ep ho ho'
    exact h
  · obtain ⟨p, _, hp⟩ := opair_ex H.ep x y
    have hx : A.mem x W := (hW x).2 ⟨D, (hD x y h).1, (hq _).2 (.inl rfl)⟩
    have hy : A.mem y W := (hW y).2 ⟨Y, (hD x y h).2, (hq _).2 (.inr rfl)⟩
    refine ⟨p, (hf p).2 ⟨(h2 p).2 fun s hs => (h1 s).2 fun t ht => ?_, x, y, h, hp⟩, hp⟩
    rcases (hp s).1 hs with h | h
    · rw [(h t).1 ht]; exact hx
    · rcases (h t).1 ht with e | e <;> rw [e] <;> assumption

/-! ### Ordinals -/
omit H in
theorem ord_elem {α x : U} (h : Ord A α) (hx : A.mem x α) : Ord A x :=
  ⟨h.2.1 x hx, fun y hy => h.2.1 y (h.2.2.1 x hx y hy), h.2.2.2.1 x hx,
    fun y hy => h.2.2.2.1 y (h.2.2.1 x hx y hy),
    fun Y h1 h2 => h.2.2.2.2 Y h1 fun z hz => h.2.2.1 x hx z (h2 z hz)⟩
omit H in
theorem ord_trans {α x y : U} (h : Ord A α) (hx : A.mem x α) (hy : A.mem y x) : A.mem y α :=
  h.2.2.1 x hx y hy
theorem ord_irr {α : U} (h : Ord A α) : ¬ A.mem α α := fun hh => by
  obtain ⟨s, _, hs⟩ := H.pairing α α
  have hs : ∀ z, A.mem z s ↔ z = α := fun z => (hs z).trans or_self_iff
  obtain ⟨m, hm, h2⟩ := h.2.2.2.2 s ⟨α, (hs _).2 rfl⟩ fun z hz => by rw [(hs z).1 hz]; exact hh
  have := (hs m).1 hm; subst this
  exact h2 m hm hh
theorem ord_min {p : U → Prop} (hp : DA A [0] (fun e => p e.1)) {α : U} (h : Ord A α) (h0 : p α) :
    ∃ β, Ord A β ∧ p β ∧ ∀ γ, A.mem γ β → ¬ p γ := by
  by_cases hh : ∃ γ, A.mem γ α ∧ p γ
  · obtain ⟨Y, _, hY⟩ := H.sep' hp α
    obtain ⟨γ, hγ⟩ := hh
    obtain ⟨m, hm, h2⟩ := h.2.2.2.2 Y ⟨γ, (hY γ).2 hγ⟩ fun z hz => ((hY z).1 hz).1
    have hm := (hY m).1 hm
    exact ⟨m, ord_elem h hm.1, hm.2, fun γ hγ hpg =>
      h2 γ ((hY γ).2 ⟨ord_trans h hm.1 hγ, hpg⟩) hγ⟩
  · exact ⟨α, h, h0, fun γ hγ hpg => hh ⟨γ, hγ, hpg⟩⟩

theorem ord_lin {α β : U} (ha : Ord A α) (hb : Ord A β) : A.mem α β ∨ α = β ∨ A.mem β α := by
  apply Classical.byContradiction; intro hn
  obtain ⟨α, ha, ⟨β, hb, hn⟩, h1⟩ := ord_min H (α := α)
    (p := fun α => ∃ β, Ord A β ∧ ¬ (A.mem α β ∨ α = β ∨ A.mem β α)) (by ha) ha ⟨β, hb, hn⟩
  obtain ⟨β, hb, hn, h2⟩ := ord_min H (α := β)
    (p := fun β => ¬ (A.mem α β ∨ α = β ∨ A.mem β α)) (by ha) hb hn
  refine hn (.inr (.inl (H.ext _ _ ha.1 hb.1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)))
  · have := Classical.byContradiction fun h => h1 x hx ⟨β, hb, h⟩
    rcases this with h | rfl | h
    · exact h
    · exact absurd (.inr (.inr hx)) hn
    · exact absurd (.inr (.inr (ord_trans ha hx h))) hn
  · have := Classical.byContradiction fun h => h2 x hx h
    rcases this with h | rfl | h
    · exact absurd (.inl (ord_trans hb hx h)) hn
    · exact absurd (.inl hx) hn
    · exact h
omit H in
theorem lt_ord {α β : U} (ha : Ord A α) (h : Lt A β α) : Ord A β := by
  rcases h with h | rfl
  · exact ord_elem ha h
  · exact ha
omit H in
theorem lt_trans {α β γ : U} (ha : Ord A α) (h : Lt A β α) (h' : Lt A γ β) : Lt A γ α := by
  rcases h with h | rfl
  · rcases h' with h' | rfl
    · exact .inl (ord_trans ha h h')
    · exact .inl h
  · exact h'
omit H in
theorem lt_mem {β γ δ : U} (hb : Ord A β) (h : A.mem γ β) (h' : Lt A δ γ) : A.mem δ β := by
  rcases h' with h' | rfl
  · exact ord_trans hb h h'
  · exact h

/-- A transitive set of ordinals is an ordinal. -/
theorem ord_of {η : U} (hs : A.IsSet η) (h1 : ∀ x, A.mem x η → Ord A x)
    (h2 : ∀ x, A.mem x η → ∀ y, A.mem y x → A.mem y η) : Ord A η := by
  refine ⟨hs, fun x hx => (h1 x hx).1, h2, fun x hx => (h1 x hx).2.2.1, fun Y ⟨y, hy⟩ hY => ?_⟩
  obtain ⟨m, _, hm, h⟩ := ord_min H (p := fun x => A.mem x Y) (by undef) (h1 y (hY y hy)) hy
  exact ⟨m, hm, fun z hz hzm => h z hzm hz⟩

/-! ### Codes -/
omit H in
theorem im_not {f α X β γ : U} (ho : Ord A α) (he : Emb A f α X) (hb : Lt A β α)
    (hg : A.mem γ β) (irr : ¬ A.mem β β) (h : ∀ y, Im A f β y → Im A f γ y) : False := by
  obtain ⟨y, _, hy, _⟩ := he.1 β hb
  obtain ⟨δ, hd, hdy⟩ := h y ⟨β, .inr rfl, hy⟩
  have hd' := lt_mem (lt_ord ho hb) hg hd
  have := he.2 β δ y hb (lt_trans ho hb (.inl hd')) hy hdy
  subst this; exact irr hd'

/-- Equal codes have the same initial segments, at the same ordinals. -/
theorem seg_eq {f f' α α' X X' c : U} (ha : Ord A α) (ha' : Ord A α') (he : Emb A f α X)
    (he' : Emb A f' α' X') (hc : Code A f α c) (hc' : Code A f' α' c)
    (hs : ∀ β, Lt A β α → ∃ s, Seg A f β s) (hs' : ∀ β, Lt A β α' → ∃ s, Seg A f' β s)
    {β : U} (hb : Lt A β α) : Lt A β α' ∧ ∀ y, Im A f β y ↔ Im A f' β y := by
  apply Classical.byContradiction; intro hn
  obtain ⟨β, ob, ⟨hb, hn⟩, hmin⟩ := ord_min H (α := β)
    (p := fun β => Lt A β α ∧ ¬ (Lt A β α' ∧ ∀ y, Im A f β y ↔ Im A f' β y)) (by ha)
    (lt_ord ha hb) ⟨hb, hn⟩
  have ih : ∀ γ, A.mem γ β → Lt A γ α' ∧ ∀ y, Im A f γ y ↔ Im A f' γ y := fun γ hg =>
    Classical.byContradiction fun h => hmin γ hg ⟨lt_trans ha hb (.inl hg), h⟩
  obtain ⟨s, h1⟩ := hs β hb
  obtain ⟨β', hb', h2⟩ := (hc'.2 s).1 ((hc.2 s).2 ⟨β, hb, h1⟩)
  have h3 : ∀ y, Im A f β y ↔ Im A f' β' y := fun y => (h1.2 y).symm.trans (h2.2 y)
  rcases ord_lin H ob (lt_ord ha' hb') with h | rfl | h
  · have hba : Lt A β α' := lt_trans ha' hb' (.inl h)
    obtain ⟨t, h4⟩ := hs' β hba
    obtain ⟨δ, hd, h5⟩ := (hc.2 t).1 ((hc'.2 t).2 ⟨β, hba, h4⟩)
    have h6 : ∀ y, Im A f' β y ↔ Im A f δ y := fun y => (h4.2 y).symm.trans (h5.2 y)
    have sub : ∀ δ, Lt A β δ → Ord A δ → ∀ y, Im A f β y → Im A f δ y :=
      fun δ h o y ⟨γ, hg, hy⟩ => ⟨γ, lt_trans o h hg, hy⟩
    have fin : Lt A β δ → False := fun hh =>
      im_not ha' he' hb' h (ord_irr H (lt_ord ha' hb')) fun y hy =>
        (h6 y).2 (sub δ hh (lt_ord ha hd) y ((h3 y).2 hy))
    rcases ord_lin H ob (lt_ord ha hd) with h7 | h7 | h7
    · exact fin (.inl h7)
    · exact fin (.inr h7)
    · exact im_not ha' he' hba h7 (ord_irr H ob) fun y hy => ((ih δ h7).2 y).1 ((h6 y).1 hy)
  · exact hn ⟨hb', h3⟩
  · exact im_not ha he hb h (ord_irr H ob) fun y hy => ((ih β' h).2 y).2 ((h3 y).1 hy)

theorem code_inj {f f' α α' X X' c : U} (ha : Ord A α) (ha' : Ord A α') (he : Emb A f α X)
    (he' : Emb A f' α' X') (hc : Code A f α c) (hc' : Code A f' α' c)
    (hs : ∀ β, Lt A β α → ∃ s, Seg A f β s) (hs' : ∀ β, Lt A β α' → ∃ s, Seg A f' β s) :
    α = α' := by
  have h1 := (seg_eq H ha ha' he he' hc hc' hs hs' (.inr rfl)).1
  have h2 := (seg_eq H ha' ha he' he hc' hc hs' hs (.inr rfl)).1
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (ord_trans ha h2 h1) (ord_irr H ha)
    · exact h2.symm
  · exact h1

/-- `Y` contains all nonempty subsets of `X`. -/
def Up (A : Str U) (X Y : U) : Prop := ∀ x, A.NE x → A.Sub x X → A.mem x Y

theorem seg_ex {f α X Y β : U} (hY : Up A X Y) (ha : Ord A α) (he : Emb A f α X) (hb : Lt A β α) :
    ∃ s, Seg A f β s ∧ A.mem s Y := by
  obtain ⟨s, h1, h2⟩ := H.sep' (p := fun y => Im A f β y) (by ha) X
  have h3 : ∀ y, A.mem y s ↔ Im A f β y := fun y => (h2 y).trans ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨γ, hg, hy⟩ := h
    obtain ⟨y', h4, _, h5⟩ := he.1 γ (lt_trans ha hb hg)
    rw [h5 y hy]; exact h4, h⟩⟩
  obtain ⟨y, _, h4, _⟩ := he.1 β hb
  exact ⟨s, ⟨h1, h3⟩, hY s ⟨y, (h3 y).2 ⟨β, .inr rfl, h4⟩⟩ fun z hz => ((h2 z).1 hz).1⟩

theorem code_ex {f α X Y Z : U} (hY : Up A X Y) (hZ : Up A Y Z) (ha : Ord A α)
    (he : Emb A f α X) : ∃ c, Code A f α c ∧ A.mem c Z := by
  obtain ⟨c, h1, h2⟩ := H.sep' (p := fun s => ∃ β, Lt A β α ∧ Seg A f β s) (by ha) Y
  have key : ∀ s, (∃ β, Lt A β α ∧ Seg A f β s) → A.mem s Y := by
    rintro s ⟨β, hb, hs⟩
    obtain ⟨t, ht, hm⟩ := seg_ex H hY ha he hb
    rw [H.ext s t hs.1 ht.1 fun y => (hs.2 y).trans (ht.2 y).symm]; exact hm
  have h3 : ∀ s, A.mem s c ↔ ∃ β, Lt A β α ∧ Seg A f β s := fun s =>
    (h2 s).trans ⟨fun h => h.2, fun h => ⟨key s h, h⟩⟩
  obtain ⟨t, ht, _⟩ := seg_ex H hY ha he (.inr rfl)
  exact ⟨c, ⟨h1, h3⟩, hZ c ⟨t, (h3 t).2 ⟨α, .inr rfl, ht⟩⟩ fun z hz => ((h2 z).1 hz).1⟩

theorem kk_ex {α X Y Z W : U} (hY : Up A X Y) (hZ : Up A Y Z) (hW : Up A Z W) (h : Good A X α) :
    ∃ k, KK A X α k ∧ A.mem k W ∧ A.NE k := by
  obtain ⟨ha, f, he⟩ := h
  obtain ⟨k, h1, h2⟩ := H.sep' (p := fun c => ∃ f, Emb A f α X ∧ Code A f α c) (by ha) Z
  have key : ∀ s, (∃ f, Emb A f α X ∧ Code A f α s) → A.mem s Z := by
    rintro s ⟨f, hf, hs⟩
    obtain ⟨t, ht, hm⟩ := code_ex H hY hZ ha hf
    rw [H.ext s t hs.1 ht.1 fun y => (hs.2 y).trans (ht.2 y).symm]; exact hm
  have h3 : ∀ s, A.mem s k ↔ ∃ f, Emb A f α X ∧ Code A f α s := fun s =>
    (h2 s).trans ⟨fun h => h.2, fun h => ⟨key s h, h⟩⟩
  obtain ⟨c, hc, _⟩ := code_ex H hY hZ ha he
  have ne : A.NE k := ⟨c, (h3 c).2 ⟨f, he, hc⟩⟩
  exact ⟨k, ⟨h1, h3⟩, hW k ne fun z hz => ((h2 z).1 hz).1, ne⟩

theorem kk_inj {α α' X Y k : U} (hY : Up A X Y) (h : Good A X α) (h' : Good A X α')
    (hk : KK A X α k) (hk' : KK A X α' k) (hne : A.NE k) : α = α' := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨f, h1, h2⟩ := (hk.2 c).1 hc
  obtain ⟨f', h3, h4⟩ := (hk'.2 c).1 hc
  exact code_inj H h.1 h'.1 h1 h3 h2 h4
    (fun β hb => by obtain ⟨s, hs, _⟩ := seg_ex H hY h.1 h1 hb; exact ⟨s, hs⟩)
    (fun β hb => by obtain ⟨s, hs, _⟩ := seg_ex H hY h'.1 h3 hb; exact ⟨s, hs⟩)

theorem eta_ex {X Y Z W : U} (hY : Up A X Y) (hZ : Up A Y Z) (hW : Up A Z W) :
    ∃ η, Eta A X η ∧ Ord A η := by
  obtain ⟨η, h1, h2⟩ := H.rep' (p := fun k α => (A.NE k ∧ KK A X α k) ∧ Good A X α) (by ha) W
    (fun k α α' _ h h' => kk_inj H hY h.2 h'.2 h.1.2 h'.1.2 h.1.1)
  have h3 : ∀ α, A.mem α η ↔ Good A X α := fun α => (h2 α).trans
    ⟨fun ⟨k, _, h⟩ => h.2, fun h => by
      obtain ⟨k, hk, hm, hn⟩ := kk_ex H hY hZ hW h
      exact ⟨k, hm, ⟨hn, hk⟩, h⟩⟩
  refine ⟨η, ⟨h1, h3⟩, ord_of H h1 (fun x hx => ((h3 x).1 hx).1) fun x hx y hy => ?_⟩
  obtain ⟨ho, f, hf⟩ := (h3 x).1 hx
  have : ∀ β, Lt A β y → Lt A β x := fun β hb => lt_trans ho (.inl hy) hb
  exact (h3 y).2 ⟨ord_elem ho hy, f, fun β hb => hf.1 β (this β hb),
    fun β γ z hb hg => hf.2 β γ z (this β hb) (this γ hg)⟩

/-- The Hartogs number strictly increases over three steps. -/
theorem eta_lt {X Y Z W u η η' : U} (hY : Up A X Y) (hZ : Up A Y Z) (hW : Up A Z W)
    (hu : A.mem u W) (hu' : ¬ A.NE u) (h : Eta A X η) (o : Ord A η) (h' : Eta A W η') :
    A.mem η η' := by
  obtain ⟨s, _, hs⟩ := H.pairing η η
  obtain ⟨q, _, hq⟩ := H.pairing η s
  obtain ⟨D, _, hD⟩ := H.union q
  have hD' : ∀ β, Lt A β η → A.mem β D := fun β hb => by
    rcases hb with hb | rfl
    · exact (hD _).2 ⟨η, hb, (hq _).2 (.inl rfl)⟩
    · exact (hD _).2 ⟨s, (hs _).2 (.inl rfl), (hq _).2 (.inr rfl)⟩
  obtain ⟨f, hf⟩ := rel H (R := fun α k => (A.mem α η ∧ A.mem k W ∧ A.NE k ∧ KK A X α k) ∨
    (α = η ∧ k = u)) (by ha) D W (by
      rintro α k (⟨h1, h2, _⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hD' _ (.inl h1), h2⟩
      · exact ⟨hD' _ (.inr rfl), hu⟩)
  refine (h'.2 η).2 ⟨o, f, ?_, ?_⟩
  · intro β hb
    by_cases hh : A.mem β η
    · obtain ⟨k, hk, hm, hn⟩ := kk_ex H hY hZ hW ((h.2 β).1 hh)
      refine ⟨k, hm, (hf _ _).2 (.inl ⟨hh, hm, hn, hk⟩), fun k' hk' => ?_⟩
      rcases (hf _ _).1 hk' with ⟨_, _, _, h2⟩ | ⟨rfl, _⟩
      · exact H.ext _ _ h2.1 hk.1 fun z => (h2.2 z).trans (hk.2 z).symm
      · exact absurd hh (ord_irr H o)
    · obtain rfl := hb.resolve_left hh
      refine ⟨u, hu, (hf _ _).2 (.inr ⟨rfl, rfl⟩), fun k' hk' => ?_⟩
      rcases (hf _ _).1 hk' with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact absurd h1 hh
      · exact h1
  · intro β γ k _ _ h1 h2
    rcases (hf _ _).1 h1 with ⟨a1, _, a2, a3⟩ | ⟨rfl, rfl⟩ <;>
      rcases (hf _ _).1 h2 with ⟨b1, _, b2, b3⟩ | ⟨rfl, b2⟩
    · exact kk_inj H hY ((h.2 _).1 a1) ((h.2 _).1 b1) a3 b3 a2
    · subst b2; exact absurd a2 hu'
    · exact absurd b2 hu'
    · rfl
end Hart
end

section
variable {A : Str U}

/-- The hierarchy axioms that are used: H1, H4, and that the values of `e` have no elements. -/
structure Str.PowerChain (A : Str U) : Prop where
  J_ne : A.NE A.J
  J_pred : ∀ a, A.mem a A.J → ∃ b, A.mem b A.J ∧ A.Sing a b
  J_succ : ∀ a s, A.mem a A.J → A.Sing s a → A.mem s A.J
  e_fun : A.FunJ A.e
  e_empty : ∀ a u, A.App A.e a u → ¬ A.NE u
  P_fun : A.FunJ A.P
  P_step : ∀ a s p p' u, A.mem a A.J → A.Sing s a → A.App A.P a p → A.App A.P s p' →
    A.App A.e a u → ∀ x, A.mem x p' ↔ (A.NE x ∧ A.Sub x p) ∨ x = u

/-- The hypothesis `e_empty` cannot be dropped: H4 also holds for `P(a) = {a}` and `e(a) = {a}`.
Here `s = {a}` is both `P(a)` and `e(a)`, and `t = {s}` is `P({a})`. -/
theorem degenerate (E : A.EP) {a s t : U} (hs : A.Sing s a) (ht : A.Sing t s) (x : U) :
    A.mem x t ↔ (A.NE x ∧ A.Sub x s) ∨ x = s := by
  rw [ht x]; refine ⟨.inr, fun h => h.elim (fun ⟨⟨y, hy⟩, hx⟩ => ?_) id⟩
  obtain rfl := (hs y).1 (hx y hy)
  exact sing_uniq E (fun z => ⟨fun hz => (hs z).1 (hx z hz), fun e => e ▸ hy⟩) hs

open Hart in
/-- **Unrestricted Separation and Replacement refute the hierarchy.** -/
theorem hartogs (H : A.ZFU) (C : A.PowerChain) : False := by
  haveI : Nonempty U := ⟨A.emp⟩
  have up : ∀ a s, A.mem a A.J → A.Sing s a → ∀ p, A.App A.P a p → ∃ q u, A.App A.P s q ∧
      Up A p q ∧ A.mem u q ∧ ¬ A.NE u := fun a s ha hs p hp => by
    obtain ⟨q, hq, _⟩ := C.P_fun.2.2 s (C.J_succ a s ha hs)
    obtain ⟨u, hu, _⟩ := C.e_fun.2.2 a ha
    have := C.P_step a s p q u ha hs hp hq hu
    exact ⟨q, u, hq, fun x h1 h2 => (this x).2 (.inl ⟨h1, h2⟩), (this u).2 (.inr rfl),
      C.e_empty a u hu⟩
  have eta : ∀ a, A.mem a A.J → ∀ p, A.App A.P a p → ∃ η, Eta A p η ∧ Ord A η := fun a ha p hp => by
    obtain ⟨s, _, hs⟩ := H.pairing a a
    have hs : A.Sing s a := fun z => (hs z).trans or_self_iff
    obtain ⟨t, _, ht⟩ := H.pairing s s
    have ht : A.Sing t s := fun z => (ht z).trans or_self_iff
    obtain ⟨r, _, hr⟩ := H.pairing t t
    have hr : A.Sing r t := fun z => (hr z).trans or_self_iff
    have ms := C.J_succ a s ha hs
    obtain ⟨q, _, hq, u1, _⟩ := up a s ha hs p hp
    obtain ⟨q2, _, hq2, u2, _⟩ := up s t ms ht q hq
    obtain ⟨q3, _, hq3, u3, _⟩ := up t r (C.J_succ _ _ ms ht) hr q2 hq2
    exact eta_ex H u1 u2 u3
  obtain ⟨a, ha⟩ := C.J_ne
  obtain ⟨p, hp, _⟩ := C.P_fun.2.2 a ha
  obtain ⟨η, h1, o⟩ := eta a ha p hp
  obtain ⟨η, o, ⟨a, p, ha, hp, h1⟩, hmin⟩ := ord_min H (α := η)
    (p := fun η => ∃ a p, A.mem a A.J ∧ A.App A.P a p ∧ Eta A p η) (by ha) o ⟨a, p, ha, hp, h1⟩
  obtain ⟨b, hb, sb⟩ := C.J_pred a ha
  obtain ⟨c, hc, sc⟩ := C.J_pred b hb
  obtain ⟨d, hd, sd⟩ := C.J_pred c hc
  obtain ⟨q, hq, _⟩ := C.P_fun.2.2 d hd
  obtain ⟨θ, h2, o2⟩ := eta d hd q hq
  obtain ⟨q1, _, hq1, u1, _⟩ := up d c hd sd q hq
  obtain ⟨q2, _, hq2, u2, _⟩ := up c b hc sc q1 hq1
  obtain ⟨q3, u, hq3, u3, hu, hu'⟩ := up b a hb sb q2 hq2
  obtain ⟨p', _, h3⟩ := C.P_fun.2.2 a ha
  have e : q3 = p := (h3 _ hq3).trans (h3 _ hp).symm
  subst e
  exact hmin θ (eta_lt H u1 u2 u3 hu hu' h2 o2 h1) ⟨d, q, hd, hq, h2⟩

/-- No model of the axioms of `H_Z` satisfies Separation and Replacement for all formulas. -/
theorem no_full_schemata (h : A.Base) (hs : ∀ φ v, A.Sep φ v) (hr : ∀ φ v, A.Rep φ v) : False :=
  haveI : Nonempty U := ⟨A.emp⟩
  hartogs { h with sep := hs, rep := hr }
    { h with e_empty := fun a u ha hu => (h.e_ur u).2 (by
        obtain ⟨p, hp, ho⟩ := ha
        obtain ⟨b, y, hb, ho'⟩ := h.e_fun.2.1 p hp
        have HH : ∃ b, A.mem b A.J ∧ A.App A.e b u := by
          refine ⟨a, ?_, p, hp, ho⟩
          obtain ⟨rfl, _⟩ := opair_inj h.ep ho ho'
          exact hb
        exact HH) (.inr hu) }
end
end IZ
