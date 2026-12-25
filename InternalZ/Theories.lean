/-
`NF`, `H_Z` and `H_Z^-` as explicit first-order theories, and the syntactic form of the
main theorem: `Con(NF) ↔ Con(H_Z) ↔ Con(H_Z^-)`.
-/
import InternalZ.Logic
import InternalZ.Main
namespace IZ
open FOL
universe u

/-! ### Languages -/
/-- The language of `NF`: `∈` and `=` only. -/
def L0 : Lang := ⟨Empty, Empty, fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩
inductive Cst | emp | J | P | e
def Cst.enc : Cst → Nat | emp => 0 | J => 1 | P => 2 | e => 3
/-- The language of `H_Z`: `∈`, `=`, the constants `∅, J, P, e` and the function symbol `F`. -/
def LH : Lang := ⟨Cst, Unit, Cst.enc, fun _ => 0, fun a b => by cases a <;> cases b <;> simp [Cst.enc],
  fun _ _ _ => rfl⟩

def toStr {U : Type u} (M : Strc LH U) : Str U :=
  ⟨M.mem, M.con .emp, M.con .J, M.con .P, M.con .e, M.app ()⟩
def ofStr {U : Type u} (A : Str U) : Strc LH U :=
  ⟨fun | .emp => A.emp | .J => A.J | .P => A.P | .e => A.e, fun _ => A.F, A.mem⟩

/-! ### Abbreviations -/
namespace Sx
variable {L : Lang}
prefix:max "#" => Term.var
def and (p q : Fml L) : Fml L := (Fml.imp p q.neg).neg
def or (p q : Fml L) : Fml L := .imp p.neg q
def iff (p q : Fml L) : Fml L := and (.imp p q) (.imp q p)
def ex (p : Fml L) : Fml L := (Fml.all p.neg).neg
def top : Fml L := .imp .fls .fls
/-- `f 0 ∧ … ∧ f (n-1)`. -/
def conj (f : Nat → Fml L) : Nat → Fml L
  | 0 => top
  | n+1 => and (conj f n) (f n)
infixr:35 " ⋏ " => and
infixr:30 " ⋎ " => or
infixr:25 " ⟹ " => Fml.imp
infix:20 " ⟺ " => iff
infix:50 " ∊ " => Fml.mem
infix:50 " ≐ " => Fml.eq
/-- Shift of a term under a quantifier. -/
def _root_.IZ.FOL.Term.s (t : Term L) : Term L := t.sub sh

section
variable {U : Type u} (M : Strc L U) (v : Nat → U)
@[simp] theorem sat_neg (p : Fml L) : p.neg.sat M v ↔ ¬ p.sat M v := Iff.rfl
@[simp] theorem sat_and (p q : Fml L) : (p ⋏ q).sat M v ↔ p.sat M v ∧ q.sat M v := by
  simp [and]
@[simp] theorem sat_or (p q : Fml L) : (p ⋎ q).sat M v ↔ p.sat M v ∨ q.sat M v := by
  simp only [or, Fml.sat, sat_neg]; exact ⟨fun h => Classical.byCases .inl fun h' => .inr (h h'),
    fun h h' => h.resolve_left h'⟩
@[simp] theorem sat_iff (p q : Fml L) : (p ⟺ q).sat M v ↔ (p.sat M v ↔ q.sat M v) := by
  simp only [iff, sat_and, Fml.sat]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
@[simp] theorem sat_ex (p : Fml L) : (ex p).sat M v ↔ ∃ x, p.sat M (cons x v) := by
  simp [ex]
@[simp] theorem sat_top : (top : Fml L).sat M v ↔ True := by simp [top]
@[simp] theorem sat_conj (f : Nat → Fml L) (n) :
    (conj f n).sat M v ↔ ∀ k, k < n → (f k).sat M v := by
  induction n with
  | zero => simp [conj]
  | succ n ih =>
    simp only [conj, sat_and, ih]
    exact ⟨fun h k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h.1 k) fun e => e ▸ h.2,
      fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩⟩
@[simp] theorem val_s (t : Term L) (x : U) : t.s.val M (cons x v) = t.val M v := by
  rw [Term.s, Term.val_sub]; rfl
end

/-- Translation of a formula with named variables; `r` gives the index of each free variable. -/
def _root_.IZ.Fm.db (L : Lang) : (Nat → Nat) → Fm → Fml L
  | r, .mem i j => #(r i) ∊ #(r j)
  | r, .eq i j => #(r i) ≐ #(r j)
  | _, .fls => .fls
  | r, .imp p q => p.db L r ⟹ q.db L r
  | r, .all i p => .all (p.db L fun n => if n = i then 0 else r n + 1)
@[simp] theorem sat_db {U : Type u} (M : Strc L U) (φ : Fm) : ∀ (r : Nat → Nat) (v : Nat → U),
    (φ.db L r).sat M v ↔ φ.sat M.mem fun n => v (r n) := by
  induction φ with
  | mem i j => intro r v; exact Iff.rfl
  | eq i j => intro r v; exact Iff.rfl
  | fls => intro r v; exact Iff.rfl
  | imp p q hp hq => intro r v; simp only [Fm.db, Fml.sat, Fm.sat, hp, hq]
  | all i p hp =>
    intro r v; simp only [Fm.db, Fml.sat, Fm.sat, hp]
    refine forall_congr' fun x => ?_
    have : (fun n => cons x v (if n = i then 0 else r n + 1)) = upd (fun n => v (r n)) i x := by
      funext n; simp only [upd]; split <;> rfl
    rw [this]
end Sx
open Sx

/-! ### `NF` -/
/-- `∀x ∀y (∀z (z ∈ x ↔ z ∈ y) → x = y)` -/
def extAx : Fml L0 := .all <| .all <| .all (#0 ∊ #2 ⟺ #0 ∊ #1) ⟹ #1 ≐ #0
/-- `∃y ∀x (x ∈ y ↔ φ)`, where `x` is variable `0` of `φ` and `y` does not occur in `φ`. -/
def comprAx (φ : Fm) : Fml L0 :=
  ex <| .all (#0 ∊ #1 ⟺ φ.db L0 fun n => if n = 0 then 0 else n + 1)
/-- The axioms of Quine's `NF`: Extensionality and Comprehension for stratified formulas. -/
def NF (p : Fml L0) : Prop := p = extAx ∨ ∃ φ : Fm, φ.Stratified ∧ p = comprAx φ

theorem nf_models {U : Type u} [Nonempty U] (M : Strc L0 U) : Models M NF ↔ IsNF U M.mem := by
  have key : ∀ (φ : Fm) (v : Nat → U), (comprAx φ).sat M v ↔
      ∃ y, ∀ x, M.mem x y ↔ φ.sat M.mem (upd (fun n => v (n-1)) 0 x) := fun φ v => by
    simp only [comprAx, sat_ex, Fml.sat, sat_iff, sat_db]
    refine exists_congr fun y => forall_congr' fun x => iff_congr Iff.rfl ?_
    have : (fun n => cons x (cons y v) (if n = 0 then 0 else n + 1)) =
        upd (fun n => v (n-1)) 0 x := by
      funext n; cases n with
      | zero => rfl
      | succ n => rfl
    rw [this]
  constructor
  · intro h
    obtain ⟨x0⟩ := ‹Nonempty U›
    refine ⟨⟨x0⟩, ?_, fun φ hφ v => ?_⟩
    · have := h _ (.inl rfl) (fun _ => x0)
      simp only [extAx, Fml.sat, sat_iff] at this; exact this
    · obtain ⟨y, hy⟩ := (key φ _).1 (h _ (.inr ⟨φ, hφ, rfl⟩) fun n => v (n+1))
      refine ⟨y, fun x => (hy x).trans ?_⟩
      have : upd (fun n => v (n-1+1)) 0 x = upd v 0 x := by
        funext n; cases n <;> rfl
      rw [this]
  · rintro h p (rfl | ⟨φ, hφ, rfl⟩) v
    · simp only [extAx, Fml.sat, sat_iff]; exact h.ext
    · exact (key φ v).2 (h.comp φ hφ _)

/-! ### The hierarchy axioms -/
namespace HAx
def emp : Term LH := .con .emp
def J : Term LH := .con .J
def P : Term LH := .con .P
def e : Term LH := .con .e
def F (t : Term LH) : Term LH := .app () t

def NE (x : Term LH) : Fml LH := ex (#0 ∊ x.s)
def IsSet (x : Term LH) : Fml LH := x ≐ emp ⋎ NE x
def Sub (x y : Term LH) : Fml LH := .all (#0 ∊ x.s ⟹ #0 ∊ y.s)
def Sing (s a : Term LH) : Fml LH := .all (#0 ∊ s.s ⟺ #0 ≐ a.s)
def UPair (s a b : Term LH) : Fml LH := .all (#0 ∊ s.s ⟺ #0 ≐ a.s ⋎ #0 ≐ b.s)
def OPair (p a b : Term LH) : Fml LH := .all (#0 ∊ p.s ⟺ Sing #0 a.s ⋎ UPair #0 a.s b.s)
def App (f a y : Term LH) : Fml LH := ex (#0 ∊ f.s ⋏ OPair #0 a.s y.s)
def FunJ (f : Term LH) : Fml LH := IsSet f ⋏
  .all (#0 ∊ f.s ⟹ ex (ex (#1 ∊ J ⋏ OPair #2 #1 #0))) ⋏
  .all (#0 ∊ J ⟹ ex (App f.s.s #1 #0 ⋏ .all (App f.s.s.s #2 #0 ⟹ #0 ≐ #1)))
def Finite (x : Term LH) : Fml LH := .all (NE #0 ⟹ .all (#0 ∊ #1 ⟹ IsSet #0 ⋏ Sub #0 x.s.s) ⟹
  ex (#0 ∊ #1 ⋏ .all (#0 ∊ #2 ⟹ Sub #0 #1 ⟹ Sub #1 #0)))
def Tier (p : Term LH) : Fml LH := ex (#0 ∊ J ⋏ App P #0 p.s)
def Hier (x : Term LH) : Fml LH := ex (Tier #0 ⋏ x.s ∊ #0)

section
variable {U : Type u} (M : Strc LH U) (v : Nat → U)
@[simp] theorem v_emp : emp.val M v = (toStr M).emp := rfl
@[simp] theorem v_J : J.val M v = (toStr M).J := rfl
@[simp] theorem v_P : P.val M v = (toStr M).P := rfl
@[simp] theorem v_e : e.val M v = (toStr M).e := rfl
@[simp] theorem v_F (t) : (F t).val M v = (toStr M).F (t.val M v) := rfl
@[simp] theorem s_NE (x) : (NE x).sat M v ↔ (toStr M).NE (x.val M v) := by
  simp only [NE, sat_ex, Fml.sat, val_s]; exact Iff.rfl
@[simp] theorem s_IsSet (x) : (IsSet x).sat M v ↔ (toStr M).IsSet (x.val M v) := by
  simp only [IsSet, sat_or, s_NE, Fml.sat]; exact Iff.rfl
@[simp] theorem s_Sub (x y) : (Sub x y).sat M v ↔ (toStr M).Sub (x.val M v) (y.val M v) := by
  simp only [Sub, Fml.sat, val_s]; exact Iff.rfl
@[simp] theorem s_Sing (x y) : (Sing x y).sat M v ↔ (toStr M).Sing (x.val M v) (y.val M v) := by
  simp only [Sing, Fml.sat, val_s, sat_iff]; exact Iff.rfl
@[simp] theorem s_UPair (x y z) :
    (UPair x y z).sat M v ↔ (toStr M).UPair (x.val M v) (y.val M v) (z.val M v) := by
  simp only [UPair, Fml.sat, val_s, sat_iff, sat_or]; exact Iff.rfl
@[simp] theorem s_OPair (x y z) :
    (OPair x y z).sat M v ↔ (toStr M).OPair (x.val M v) (y.val M v) (z.val M v) := by
  simp only [OPair, Fml.sat, val_s, sat_iff, sat_or, s_Sing, s_UPair]; exact Iff.rfl
@[simp] theorem s_App (x y z) :
    (App x y z).sat M v ↔ (toStr M).App (x.val M v) (y.val M v) (z.val M v) := by
  simp only [App, Fml.sat, val_s, sat_ex, sat_and, s_OPair]; exact Iff.rfl
@[simp] theorem s_FunJ (f) : (FunJ f).sat M v ↔ (toStr M).FunJ (f.val M v) := by
  simp only [FunJ, Fml.sat, val_s, sat_ex, sat_and, s_OPair, s_IsSet, s_App]; exact Iff.rfl
@[simp] theorem s_Finite (f) : (Finite f).sat M v ↔ (toStr M).Finite (f.val M v) := by
  simp only [Finite, Fml.sat, val_s, sat_ex, sat_and, s_NE, s_IsSet, s_Sub]; exact Iff.rfl
@[simp] theorem s_Tier (p) : (Tier p).sat M v ↔ (toStr M).Tier (p.val M v) := by
  simp only [Tier, Fml.sat, val_s, sat_ex, sat_and, s_App]; exact Iff.rfl
@[simp] theorem s_Hier (p) : (Hier p).sat M v ↔ (toStr M).Hier (p.val M v) := by
  simp only [Hier, Fml.sat, val_s, sat_ex, sat_and, s_Tier]; exact Iff.rfl
end

def ext : Fml LH := .all <| .all <| IsSet #1 ⟹ IsSet #0 ⟹ .all (#0 ∊ #2 ⟺ #0 ∊ #1) ⟹ #1 ≐ #0
def empty : Fml LH := .all (#0 ∊ emp).neg
def pairing : Fml LH := .all <| .all <| ex (IsSet #0 ⋏ UPair #0 #2 #1)
def union : Fml LH := .all <| ex (IsSet #0 ⋏ .all (#0 ∊ #1 ⟺ ex (#1 ∊ #0 ⋏ #0 ∊ #3)))
def power : Fml LH := .all <| ex (IsSet #0 ⋏ .all (#0 ∊ #1 ⟺ Sub #0 #2))
def infinity : Fml LH := ex (IsSet #0 ⋏ emp ∊ #0 ⋏ .all (#0 ∊ #1 ⟹
  ex (IsSet #0 ⋏ .all (#0 ∊ #1 ⟺ #0 ∊ #2 ⋎ #0 ≐ #2) ⋏ #0 ∊ #2)))
def J_set : Fml LH := IsSet J
def J_ne : Fml LH := NE J
def J_pred : Fml LH := .all (#0 ∊ J ⟹ ex (#0 ∊ J ⋏ Sing #1 #0))
def J_succ : Fml LH := .all <| .all <| #1 ∊ J ⟹ Sing #0 #1 ⟹ #0 ∊ J
def J_chain : Fml LH := .all <| Sub #0 J ⟹
  (.all <| .all <| #1 ∊ J ⟹ Sing #0 #1 ⟹ (#1 ∊ #2 ⟺ #0 ∊ #2)) ⟹
  .all (#0 ∊ #1).neg ⋎ Sub J #0
def J_inf : Fml LH := (Finite J).neg
def e_fun : Fml LH := FunJ e
def e_inj : Fml LH := .all <| .all <| .all <| App e #2 #0 ⟹ App e #1 #0 ⟹ #2 ≐ #1
def e_ur : Fml LH := .all ((IsSet #0).neg ⟺ ex (#0 ∊ J ⋏ App e #0 #1))
def P_fun : Fml LH := FunJ P
def P_set : Fml LH := .all (Tier #0 ⟹ IsSet #0)
def P_step : Fml LH := .all <| .all <| .all <| .all <| .all <|
  #4 ∊ J ⟹ Sing #3 #4 ⟹ App P #4 #2 ⟹ App P #3 #1 ⟹ App e #4 #0 ⟹
    .all (#0 ∊ #2 ⟺ (NE #0 ⋏ Sub #0 #3) ⋎ #0 ≐ #1)
def P_disj : Fml LH := .all <| .all <| .all <| .all <| .all <|
  App P #4 #2 ⟹ App P #3 #1 ⟹ #0 ∊ #2 ⟹ #0 ∊ #1 ⟹ #4 ≐ #3
def P_emp : Fml LH := (Hier emp).neg
def P_J : Fml LH := .all (#0 ∊ J ⟹ (Hier #0).neg)
def F_bij : Fml LH := .all <| .all <| .all <| .all <|
  #3 ∊ J ⟹ Sing #2 #3 ⟹ App P #3 #1 ⟹ App P #2 #0 ⟹
    .all (#0 ∊ #2 ⟹ F #0 ∊ #1) ⋏
    (.all <| .all <| #1 ∊ #3 ⟹ #0 ∊ #3 ⟹ F #1 ≐ F #0 ⟹ #1 ≐ #0) ⋏
    .all (#0 ∊ #1 ⟹ ex (#0 ∊ #3 ⋏ F #0 ≐ #1))
def F_coh : Fml LH := .all (Hier #0 ⟹ .all (#0 ∊ F #1 ⟺ ex (#0 ∊ #2 ⋏ #1 ≐ F #0)))
def F_out : Fml LH := .all ((Hier #0).neg ⟹ F #0 ≐ #0)

/-- All axioms except the schemata: A1–A4 and H1–H7. -/
def baseAx : List (Fml LH) :=
  [ext, empty, pairing, union, power, infinity, J_set, J_ne, J_pred, J_succ, J_chain, J_inf,
   e_fun, e_inj, e_ur, P_fun, P_set, P_step, P_disj, P_emp, P_J, F_bij, F_coh, F_out]

theorem base_iff {U : Type u} (M : Strc LH U) :
    (∀ p, p ∈ baseAx → ∀ v, p.sat M v) ↔ (toStr M).Base := by
  constructor
  · intro h
    have h : ∀ p, p ∈ baseAx → p.sat M (fun _ => (toStr M).emp) := fun p hp => h p hp _
    simp only [baseAx, List.forall_mem_cons, ext, empty, pairing, union, power, infinity, J_set, J_ne,
      J_pred, J_succ, J_chain, J_inf, e_fun, e_inj, e_ur, P_fun, P_set, P_step, P_disj, P_emp, P_J,
      F_bij, F_coh, F_out, Fml.sat, sat_ex, sat_and, sat_or, sat_iff, sat_neg, s_NE, s_IsSet, s_Sub,
      s_Sing, s_UPair, s_App, s_FunJ, s_Finite, s_Tier, s_Hier, v_emp, v_J, v_P, v_e, v_F] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _⟩ := h
    exact ⟨⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩, h6⟩
  · intro h p hp v
    revert p
    simp only [baseAx, List.forall_mem_cons, ext, empty, pairing, union, power, infinity, J_set, J_ne,
      J_pred, J_succ, J_chain, J_inf, e_fun, e_inj, e_ur, P_fun, P_set, P_step, P_disj, P_emp, P_J,
      F_bij, F_coh, F_out, Fml.sat, sat_ex, sat_and, sat_or, sat_iff, sat_neg, s_NE, s_IsSet, s_Sub,
      s_Sing, s_UPair, s_App, s_FunJ, s_Finite, s_Tier, s_Hier, v_emp, v_J, v_P, v_e, v_F]
    exact ⟨h.ext, h.empty, h.pairing, h.union, h.power, h.infinity, h.J_set, h.J_ne, h.J_pred,
      h.J_succ, h.J_chain, h.J_inf, h.e_fun, h.e_inj, h.e_ur, h.P_fun, h.P_set, h.P_step, h.P_disj,
      h.P_emp, h.P_J, h.F_bij, h.F_coh, h.F_out, by simp⟩

/-- `∀a ∃b (b is a set ∧ ∀x (x ∈ b ↔ x ∈ a ∧ φ))`; `x` is variable `0` of `φ`. -/
def sep (φ : Fm) : Fml LH := .all <| ex <| IsSet #0 ⋏
  .all (#0 ∊ #1 ⟺ #0 ∊ #2 ⋏ φ.db LH fun n => if n = 0 then 0 else n + 2)
/-- `∀a (φ is functional on a → ∃b (b is a set ∧ ∀y (y ∈ b ↔ ∃x (x ∈ a ∧ φ))))`;
`x` and `y` are the variables `0` and `1` of `φ`. -/
def rep (φ : Fm) : Fml LH := .all <|
  .all (#0 ∊ #1 ⟹ .all (.all
    ((φ.db LH fun n => if n = 0 then 2 else if n = 1 then 1 else n + 2) ⟹
     (φ.db LH fun n => if n = 0 then 2 else if n = 1 then 0 else n + 2) ⟹ #1 ≐ #0))) ⟹
  ex (IsSet #0 ⋏ .all (#0 ∊ #1 ⟺
    ex (#0 ∊ #3 ⋏ φ.db LH fun n => if n = 0 then 0 else if n = 1 then 1 else n + 2)))

theorem s_sep {U : Type u} (M : Strc LH U) (φ : Fm) (v : Nat → U) :
    (sep φ).sat M v ↔ (toStr M).Sep φ (fun n => v (n-1)) := by
  simp only [sep, Fml.sat, sat_ex, sat_and, sat_iff, s_IsSet, sat_db, Str.Sep]
  refine forall_congr' fun a => exists_congr fun b => and_congr Iff.rfl (forall_congr' fun x =>
    iff_congr Iff.rfl (and_congr Iff.rfl ?_))
  have : (fun n => cons x (cons b (cons a v)) (if n = 0 then 0 else n + 2)) =
      upd (fun n => v (n-1)) 0 x := by funext n; cases n <;> rfl
  rw [this]; exact Iff.rfl

theorem s_rep {U : Type u} (M : Strc LH U) (φ : Fm) (v : Nat → U) :
    (rep φ).sat M v ↔ (toStr M).Rep φ (fun n => v (n-2)) := by
  simp only [rep, Fml.sat, sat_ex, sat_and, sat_iff, s_IsSet, sat_db, Str.Rep]
  have e1 : ∀ a x y y', (fun n => cons y' (cons y (cons x (cons a v)))
      (if n = 0 then 2 else if n = 1 then 1 else n + 2)) =
      upd (upd (fun n => v (n-2)) 0 x) 1 y := fun a x y y' => by
    funext n; match n with | 0 => rfl | 1 => rfl | n+2 => rfl
  have e2 : ∀ a x y y', (fun n => cons y' (cons y (cons x (cons a v)))
      (if n = 0 then 2 else if n = 1 then 0 else n + 2)) =
      upd (upd (fun n => v (n-2)) 0 x) 1 y' := fun a x y y' => by
    funext n; match n with | 0 => rfl | 1 => rfl | n+2 => rfl
  have e3 : ∀ a b y x, (fun n => cons x (cons y (cons b (cons a v)))
      (if n = 0 then 0 else if n = 1 then 1 else n + 2)) =
      upd (upd (fun n => v (n-2)) 0 x) 1 y := fun a b y x => by
    funext n; match n with | 0 => rfl | 1 => rfl | n+2 => rfl
  simp only [e1, e2, e3]; exact Iff.rfl
end HAx
open HAx

/-- The axioms of `H_Z`. -/
def HZ (p : Fml LH) : Prop :=
  p ∈ baseAx ∨ ∃ φ : Fm, φ.Stratified ∧ (p = sep φ ∨ p = rep φ)

theorem hz_models {U : Type u} (M : Strc LH U) : Models M HZ ↔ IsHZ (toStr M) := by
  constructor
  · intro h
    refine { (base_iff M).1 fun p hp => h p (.inl hp) with sep := ?_, rep := ?_ }
    · intro φ hφ v a
      obtain ⟨b, h1, h2⟩ := (s_sep M φ fun n => v (n+1)).1 (h _ (.inr ⟨φ, hφ, .inl rfl⟩) _) a
      refine ⟨b, h1, fun x => (h2 x).trans ?_⟩
      have : upd (fun n => v (n-1+1)) 0 x = upd v 0 x := by funext n; cases n <;> rfl
      rw [this]
    · intro φ hφ v
      have h1 := (s_rep M φ fun n => v (n+2)).1 (h _ (.inr ⟨φ, hφ, .inr rfl⟩) _)
      have : ∀ x y, upd (upd (fun n => v (n-2+2)) 0 x) 1 y = upd (upd v 0 x) 1 y := fun x y => by
        funext n; match n with | 0 => rfl | 1 => rfl | n+2 => rfl
      simp only [Str.Rep, this] at h1; exact h1
  · rintro h p (hp | ⟨φ, hφ, rfl | rfl⟩) v
    · exact (base_iff M).2 h.toBase p hp v
    · exact (s_sep M φ v).2 (h.sep φ hφ _)
    · exact (s_rep M φ v).2 (h.rep φ hφ _)

/-! ### The tier-bounded fragment -/
/-- All variables of `φ` are `< N`. -/
def Fm.Lt (N : Nat) : Fm → Prop
  | .mem i j => i < N ∧ j < N
  | .eq i j => i < N ∧ j < N
  | .fls => True
  | .imp p q => p.Lt N ∧ q.Lt N
  | .all i p => i < N ∧ p.Lt N
theorem Fm.Lt.mono {N M : Nat} (h : N ≤ M) : ∀ {φ : Fm}, φ.Lt N → φ.Lt M := by
  intro φ; induction φ with
  | mem i j => intro h; simp only [Fm.Lt] at *; omega
  | eq i j => intro h; simp only [Fm.Lt] at *; omega
  | fls => exact id
  | imp p q hp hq => exact fun h => ⟨hp h.1, hq h.2⟩
  | all i p hp => intro h; exact ⟨by have := h.1; omega, hp h.2⟩
theorem Fm.lt_ex (φ : Fm) : ∃ N, φ.Lt N := by
  induction φ with
  | mem i j => exact ⟨i+j+1, by omega, by omega⟩
  | eq i j => exact ⟨i+j+1, by omega, by omega⟩
  | fls => exact ⟨0, trivial⟩
  | imp p q hp hq =>
    obtain ⟨n, hn⟩ := hp; obtain ⟨m, hm⟩ := hq
    exact ⟨max n m, hn.mono (Nat.le_max_left _ _), hm.mono (Nat.le_max_right _ _)⟩
  | all i p hp =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨max n (i+1), by omega, hn.mono (Nat.le_max_left _ _)⟩
theorem Fm.sat_congr {U : Type u} {E : U → U → Prop} {N : Nat} (φ : Fm) : ∀ {v w : Nat → U},
    φ.Lt N → (∀ n, n < N → v n = w n) → (φ.sat E v ↔ φ.sat E w) := by
  induction φ with
  | mem i j => intro v w h e; simp only [Fm.sat, e _ h.1, e _ h.2]
  | eq i j => intro v w h e; simp only [Fm.sat, e _ h.1, e _ h.2]
  | fls => intro _ _ _ _; exact Iff.rfl
  | imp p q hp hq => intro v w h e; simp only [Fm.sat, hp h.1 e, hq h.2 e]
  | all i p hp =>
    intro v w h e
    refine forall_congr' fun x => hp h.2 fun n hn => ?_
    simp only [upd]; split
    · rfl
    · exact e n hn

open Classical in
/-- The side conditions of a schema whose first `k` variables are not parameters: every
parameter is an element of the hierarchy, and the bounds of the quantifiers are tiers. -/
noncomputable def side' (k N : Nat) (Q : Nat → Prop) : Fml LH :=
  conj (fun n => if n < k then top else Hier #(n-k) ⋏ if Q n then Tier #(n-k) else top) N
theorem s_side {U : Type u} (M : Strc LH U) (k N : Nat) (Q : Nat → Prop) (v : Nat → U) :
    (side' k N Q).sat M v ↔ ∀ n, n < N → k ≤ n →
      (toStr M).Hier (v (n-k)) ∧ (Q n → (toStr M).Tier (v (n-k))) := by
  simp only [side', sat_conj]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  by_cases h : n < k
  · simp only [h, ite_true, sat_top, true_iff]; intro h'; omega
  · by_cases hq : Q n
    · simp only [h, hq, ite_true, ite_false, sat_and, s_Hier, s_Tier]
      exact ⟨fun h _ => ⟨h.1, fun _ => h.2⟩, fun h' => ⟨(h' (by omega)).1, (h' (by omega)).2 trivial⟩⟩
    · simp only [h, hq, ite_false, sat_and, s_Hier, sat_top]
      exact ⟨fun h _ => ⟨h.1, fun h => h.elim⟩, fun h' => ⟨(h' (by omega)).1, trivial⟩⟩

/-- The axioms of `H_Z^-`: the schemata are restricted to stratified tier-bounded formulas
with parameters in the hierarchy.  `Q` is the set of variables that bound quantifiers, and
all variables of `φ` are `< N`. -/
def HZb (p : Fml LH) : Prop :=
  p ∈ baseAx ∨ ∃ (φ : Fm) (Q : Nat → Prop) (N : Nat), φ.Stratified ∧ φ.TB Q ∧ φ.Lt N ∧ ¬ Q 0 ∧
    ((p = (side' 1 N Q ⟹ sep φ)) ∨ (¬ Q 1 ∧ p = (side' 2 N Q ⟹ rep φ)))

theorem hzb_models {U : Type u} (M : Strc LH U) : Models M HZb ↔ IsHZb (toStr M) := by
  constructor
  · intro h
    refine { (base_iff M).1 fun p hp => h p (.inl hp) with sep := ?_, rep := ?_ }
    · intro φ Q hφ hb h0 v h1 h2 a
      obtain ⟨N, hN⟩ := φ.lt_ex
      have h3 := h _ (.inr ⟨φ, Q, N, hφ, hb, hN, h0, .inl rfl⟩) (fun n => v (n+1))
        ((s_side M 1 N Q _).2 fun n _ hn => by
          show (toStr M).Hier (v (n-1+1)) ∧ (Q n → (toStr M).Tier (v (n-1+1)))
          rw [show n-1+1 = n by omega]; exact ⟨h1 n (by omega), h2 n⟩)
      obtain ⟨b, h1, h2⟩ := (s_sep M φ _).1 h3 a
      refine ⟨b, h1, fun x => (h2 x).trans ?_⟩
      have : upd (fun n => v (n-1+1)) 0 x = upd v 0 x := by funext n; cases n <;> rfl
      rw [this]
    · intro φ Q hφ hb h0 h0' v h1 h2
      obtain ⟨N, hN⟩ := φ.lt_ex
      have h3 := h _ (.inr ⟨φ, Q, N, hφ, hb, hN, h0, .inr ⟨h0', rfl⟩⟩) (fun n => v (n+2))
        ((s_side M 2 N Q _).2 fun n _ hn => by
          show (toStr M).Hier (v (n-2+2)) ∧ (Q n → (toStr M).Tier (v (n-2+2)))
          rw [show n-2+2 = n by omega]; exact ⟨h1 n (by omega) (by omega), h2 n⟩)
      have h1 := (s_rep M φ _).1 h3
      have : ∀ x y, upd (upd (fun n => v (n-2+2)) 0 x) 1 y = upd (upd v 0 x) 1 y := fun x y => by
        funext n; match n with | 0 => rfl | 1 => rfl | n+2 => rfl
      simp only [Str.Rep, this] at h1; exact h1
  · intro h
    have B := h.toBase
    obtain ⟨t, ht, ht'⟩ : ∃ t, (toStr M).Tier t ∧ (toStr M).Hier t := by
      obtain ⟨a, ha⟩ := B.J_ne
      obtain ⟨_, p, _, S⟩ := Seq.exists B.toCore ha
      exact ⟨p 0, ⟨_, S.mem 0, S.tier 0⟩, hier_of B.toCore S (tier_mem B.toCore S 0)⟩
    rintro p (hp | ⟨φ, Q, N, hφ, hb, hN, h0, rfl | ⟨h0', rfl⟩⟩) v
    · exact (base_iff M).2 B p hp v
    · intro hs
      have hs := (s_side M 1 N Q v).1 hs
      refine (s_sep M φ v).2 fun a => ?_
      obtain ⟨b, h1, h2⟩ := h.sep φ Q hφ hb h0 (fun n => if n < N then v (n-1) else t)
        (fun n hn => by
          show (toStr M).Hier (if n < N then v (n-1) else t); split
          · exact (hs n ‹_› (by omega)).1
          · exact ht')
        (fun n hn => by
          show (toStr M).Tier (if n < N then v (n-1) else t); split
          · exact (hs n ‹_› (Nat.pos_of_ne_zero fun e => h0 (e ▸ hn))).2 hn
          · exact ht) a
      refine ⟨b, h1, fun x => (h2 x).trans (and_congr_right fun _ => φ.sat_congr hN fun n hn => ?_)⟩
      simp only [upd, hn, ite_true]
    · intro hs
      have hs := (s_side M 2 N Q v).1 hs
      refine (s_rep M φ v).2 ?_
      have h1 := h.rep φ Q hφ hb h0 h0' (fun n => if n < N then v (n-2) else t)
        (fun n hn hn' => by
          show (toStr M).Hier (if n < N then v (n-2) else t); split
          · exact (hs n ‹_› (by omega)).1
          · exact ht')
        (fun n hn => by
          show (toStr M).Tier (if n < N then v (n-2) else t); split
          · refine (hs n ‹_› ?_).2 hn
            have : n ≠ 0 := fun e => h0 (e ▸ hn)
            have : n ≠ 1 := fun e => h0' (e ▸ hn)
            omega
          · exact ht)
      have e : ∀ x y, φ.sat (toStr M).mem (upd (upd (fun n => if n < N then v (n-2) else t) 0 x) 1 y) ↔
          φ.sat (toStr M).mem (upd (upd (fun n => v (n-2)) 0 x) 1 y) := fun x y =>
        φ.sat_congr hN fun n hn => by simp only [upd, hn, ite_true]
      simp only [Str.Rep, e] at h1; exact h1

/-! ### Consistency -/
theorem con_NF : Con NF ↔ ∃ (K : Type) (E : K → K → Prop), IsNF K E := by
  rw [con_iff]; constructor
  · rintro ⟨U, M, hU, h⟩; exact ⟨U, M.mem, (nf_models M).1 h⟩
  · rintro ⟨K, E, h⟩
    haveI := h.nonempty
    exact ⟨K, ⟨fun x => x.elim, fun x => x.elim, E⟩, h.nonempty, (nf_models _).2 h⟩
theorem con_HZ : Con HZ ↔ ∃ (U : Type) (A : Str U), IsHZ A := by
  rw [con_iff]; constructor
  · rintro ⟨U, M, _, h⟩; exact ⟨U, toStr M, (hz_models M).1 h⟩
  · rintro ⟨U, A, h⟩; exact ⟨U, ofStr A, ⟨A.emp⟩, (hz_models _).2 h⟩
theorem con_HZb : Con HZb ↔ ∃ (U : Type) (A : Str U), IsHZb A := by
  rw [con_iff]; constructor
  · rintro ⟨U, M, _, h⟩; exact ⟨U, toStr M, (hzb_models M).1 h⟩
  · rintro ⟨U, A, h⟩; exact ⟨U, ofStr A, ⟨A.emp⟩, (hzb_models _).2 h⟩

/-- **Main theorem, syntactic form.** `H_Z`, `H_Z^-` and `NF` are equiconsistent. -/
theorem con_main : (Con HZ ↔ Con NF) ∧ (Con HZb ↔ Con NF) := by
  rw [con_NF, con_HZ, con_HZb]; exact main
end IZ
