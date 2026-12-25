/-
Set-coded injections, and small set operations in the starting theory.
-/
import InternalZ.Direct.Calc
namespace IZ.Dir
universe u
variable {M : Type u} {E : M → M → Prop}

/-- `f` is a set-coded injection of `A` into `B`. -/
structure Emb (E : M → M → Prop) (f A B : M) : Prop where
  ty : ∀ {a b}, SRel E f a b → E a A ∧ E b B
  ex : ∀ {a}, E a A → ∃ b, SRel E f a b
  iff : ∀ {a a' b b'}, SRel E f a b → SRel E f a' b' → (a = a' ↔ b = b')

section
variable {S : M → Prop} {j : M → M} (h : IsBoffa E S j)
include h
theorem emb_of (i : Nat) {R : M → M → Prop} (hR : Def E [i, i] (fun e => R e.2.1 e.1)) {A B : M}
    (h1 : ∀ a, E a A → ∃ b, E b B ∧ R a b)
    (h2 : ∀ a a' b b', E a A → E a' A → E b B → E b' B → R a b → R a' b' → (a = a' ↔ b = b')) :
    ∃ f, Emb E f A B ∧ ∀ a b, SRel E f a b ↔ E a A ∧ E b B ∧ R a b := by
  obtain ⟨f, hf⟩ := rel_ex h i hR A B
  refine ⟨f, ⟨fun h => ⟨((hf _ _).1 h).1, ((hf _ _).1 h).2.1⟩, fun ha => ?_, fun h3 h4 => ?_⟩, hf⟩
  · obtain ⟨b, hb, hr⟩ := h1 _ ha; exact ⟨b, (hf _ _).2 ⟨ha, hb, hr⟩⟩
  · have h3 := (hf _ _).1 h3; have h4 := (hf _ _).1 h4
    exact h2 _ _ _ _ h3.1 h4.1 h3.2.1 h4.2.1 h3.2.2 h4.2.2
theorem Emb.comp {f g A B C : M} (hf : Emb E f A B) (hg : Emb E g B C) :
    ∃ k, Emb E k A C ∧ ∀ a c, SRel E k a c ↔ ∃ b, SRel E f a b ∧ SRel E g b c := by
  haveI := h.ne
  obtain ⟨k, hk, hk'⟩ := emb_of h 0 (R := fun a c => ∃ b, SRel E f a b ∧ SRel E g b c) (by st)
    (A := A) (B := C) (fun a ha => by
      obtain ⟨b, hb⟩ := hf.ex ha
      obtain ⟨c, hc⟩ := hg.ex (hf.ty hb).2
      exact ⟨c, (hg.ty hc).2, b, hb, hc⟩) (fun a a' c c' _ _ _ _ ⟨b, h1, h2⟩ ⟨b', h3, h4⟩ =>
        (hf.iff h1 h3).trans (hg.iff h2 h4))
  exact ⟨k, hk, fun a c => (hk' a c).trans
    ⟨fun h => h.2.2, fun ⟨b, h1, h2⟩ => ⟨(hf.ty h1).1, (hg.ty h2).2, b, h1, h2⟩⟩⟩
theorem Emb.restr {f A B A' B' : M} (hf : Emb E f A B) (h1 : ∀ a, E a A' → E a A)
    (h2 : ∀ a b, E a A' → SRel E f a b → E b B') :
    ∃ k, Emb E k A' B' ∧ ∀ a c, SRel E k a c ↔ E a A' ∧ SRel E f a c := by
  haveI := h.ne
  obtain ⟨k, hk, hk'⟩ := emb_of h 0 (R := fun a c => SRel E f a c) (by st)
    (A := A') (B := B') (fun a ha => by
      obtain ⟨b, hb⟩ := hf.ex (h1 a ha)
      exact ⟨b, h2 _ _ ha hb, hb⟩) (fun a a' c c' _ _ _ _ h1 h2 => hf.iff h1 h2)
  exact ⟨k, hk, fun a c => (hk' a c).trans
    ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨h3, h4⟩ => ⟨h3, h2 _ _ h3 h4, h4⟩⟩⟩
theorem Emb.inv {f A B : M} (hf : Emb E f A B) :
    ∃ A' g, (∀ b, E b A' ↔ ∃ a, SRel E f a b) ∧ Emb E g A' A ∧ ∀ b a, SRel E g b a ↔ SRel E f a b := by
  haveI := h.ne
  obtain ⟨A', _, hA⟩ := cmp h 0 (p := fun b => ∃ a, SRel E f a b) (by st) B
  have hA : ∀ b, E b A' ↔ ∃ a, SRel E f a b := fun b => (hA b).trans
    ⟨fun h => h.2, fun ⟨a, h⟩ => ⟨(hf.ty h).2, a, h⟩⟩
  obtain ⟨g, hg, hg'⟩ := emb_of h 0 (R := fun b a => SRel E f a b) (by st) (A := A') (B := A)
    (fun b hb => by obtain ⟨a, ha⟩ := (hA b).1 hb; exact ⟨a, (hf.ty ha).1, ha⟩)
    (fun b b' a a' _ _ _ _ h1 h2 => (hf.iff h1 h2).symm)
  exact ⟨A', g, hA, hg, fun b a => (hg' b a).trans
    ⟨fun h => h.2.2, fun h => ⟨(hA b).2 ⟨a, h⟩, (hf.ty h).1, h⟩⟩⟩
theorem srel_j (r a b : M) : SRel E (j r) (j a) (j b) ↔ SRel E r a b := Boffa.it_rel h 1 r a b
theorem Emb.un_j {f A B : M} (hf : Emb E f (j A) (j B)) :
    ∃ g, Emb E g A B ∧ ∀ a b, SRel E g a b ↔ SRel E f (j a) (j b) := by
  obtain ⟨g, rfl⟩ := h.j_surj f
  refine ⟨g, ⟨fun h1 => ?_, fun ha => ?_, fun h1 h2 => ?_⟩, fun a b => (srel_j h g a b).symm⟩
  · have := hf.ty ((srel_j h _ _ _).2 h1)
    exact ⟨(h.j_mem _ _).1 this.1, (h.j_mem _ _).1 this.2⟩
  · obtain ⟨b, hb⟩ := hf.ex ((h.j_mem _ _).2 ha)
    obtain ⟨b, rfl⟩ := h.j_surj b
    exact ⟨b, (srel_j h _ _ _).1 hb⟩
  · have := hf.iff ((srel_j h _ _ _).2 h1) ((srel_j h _ _ _).2 h2)
    exact ⟨fun e => h.j_inj _ _ (this.1 (congrArg j e)), fun e => h.j_inj _ _ (this.2 (congrArg j e))⟩
theorem Emb.do_j {f A B : M} (hf : Emb E f A B) : Emb E (j f) (j A) (j B) := by
  constructor
  · intro a b h1
    obtain ⟨a, rfl⟩ := h.j_surj a; obtain ⟨b, rfl⟩ := h.j_surj b
    have := hf.ty ((srel_j h _ _ _).1 h1)
    exact ⟨(h.j_mem _ _).2 this.1, (h.j_mem _ _).2 this.2⟩
  · intro a ha
    obtain ⟨a, rfl⟩ := h.j_surj a
    obtain ⟨b, hb⟩ := hf.ex ((h.j_mem _ _).1 ha)
    exact ⟨_, (srel_j h _ _ _).2 hb⟩
  · intro a a' b b' h1 h2
    obtain ⟨a, rfl⟩ := h.j_surj a; obtain ⟨b, rfl⟩ := h.j_surj b
    obtain ⟨a', rfl⟩ := h.j_surj a'; obtain ⟨b', rfl⟩ := h.j_surj b'
    have := hf.iff ((srel_j h _ _ _).1 h1) ((srel_j h _ _ _).1 h2)
    exact ⟨fun e => congrArg j (this.1 (h.j_inj _ _ e)), fun e => congrArg j (this.2 (h.j_inj _ _ e))⟩

/-- `A ∪ B`. -/
theorem un_ex (A B : M) : ∃ C, S C ∧ ∀ x, E x C ↔ E x A ∨ E x B := by
  obtain ⟨u, _, hu⟩ := h.pairing A B
  obtain ⟨v, h1, hv⟩ := h.union u
  refine ⟨v, h1, fun x => (hv x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, h1, h2⟩
    rcases (hu y).1 h2 with rfl | rfl
    · exact .inl h1
    · exact .inr h1
  · rintro (h1 | h1)
    · exact ⟨A, h1, (hu A).2 (.inl rfl)⟩
    · exact ⟨B, h1, (hu B).2 (.inr rfl)⟩
/-- `A ∪ {a}`. -/
theorem ins_ex (A a : M) : ∃ C, S C ∧ ∀ x, E x C ↔ E x A ∨ x = a := by
  obtain ⟨c, hc⟩ := sg_ex h a
  obtain ⟨C, h1, h2⟩ := un_ex h A c
  exact ⟨C, h1, fun x => (h2 x).trans (or_congr Iff.rfl (hc x))⟩
/-- The set of the subsets of `A` that are sets. -/
theorem pw_ex (A : M) : ∃ P, S P ∧ ∀ s, E s P ↔ S s ∧ ∀ q, E q s → E q A := by
  haveI := h.ne
  obtain ⟨e, he, h0⟩ := h.empty
  obtain ⟨P, _, hP⟩ := h.power A
  obtain ⟨Q, hS, hQ⟩ := cmp h 1 (p := fun s => (∃ q, E q s) ∨ s = e) (by st) P
  refine ⟨Q, hS, fun s => (hQ s).trans ?_⟩
  rw [hP]
  constructor
  · rintro ⟨h1, ⟨q, hq⟩ | rfl⟩
    · exact ⟨h.nonempty_set _ _ hq, h1⟩
    · exact ⟨he, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    by_cases hn : ∃ q, E q s
    · exact .inl hn
    · exact .inr (h.ext _ _ h1 he fun z => ⟨fun hz => absurd ⟨z, hz⟩ hn, fun hz => absurd hz (h0 z)⟩)
theorem not_self (x : M) : ¬ E x x := fun hx =>
  have : SDesc E x x := fun _ _ hs => hs _ hx
  h.acyc x x this this
end
end IZ.Dir
