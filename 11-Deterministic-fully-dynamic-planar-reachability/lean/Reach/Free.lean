module
public import Reach.Pairing

@[expose] public section

/-! Maintaining the horizontal part of the dual forest. X records deleted
primal labels. B records active horizontal labels only. This layer deals
with contractions internal to the upper quotient. -/
namespace Reach.Free
open Flux

variable {V E : Type}

def unite (X B : PredV E) : PredV E := fun e => X e ∨ B e
def insert (X : PredV E) (e : E) : PredV E := fun a => X a ∨ a = e
def remove (B : PredV E) (b : E) : PredV E := fun a => B a ∧ a ≠ b
def null (d : Ends V E) (P : PredV E) (c : Signal V) :=
  ∀ a, P a → delta d c a = false
def respects (f : V → V) (c : Signal V) :=
  ∀ x y, f x = f y → c x = c y
def inside (d : Ends V E) (f : V → V) (a : E) := f (d a).1 = f (d a).2

structure Witness (d : Ends V E) (X B : PredV E) (b : E) (c : Signal V) : Prop where
  one : delta d c b = true
  dead : null d X c
  rest : ∀ a, B a → a ≠ b → delta d c a = false

structure Good (d : Ends V E) (L F : List E) (X B : PredV E) (f : V → V) : Prop where
  dead : ∀ a, X a → a ∈ L
  horiz : ∀ a, B a → a ∈ L ∧ a ∈ F ∧ ¬X a
  same : ∀ a, unite X B a → inside d f a
  fibers : ∀ c, null d (unite X B) c → respects f c
  bridges : ∀ b, B b → ∃ c, Witness d X B b c

variable {d : Ends V E} {L F : List E} {X B : PredV E} {f : V → V} {a b e : E}

theorem monochrome {c : Signal V} (h : inside d f a) (ok : respects f c) :
    delta d c a = false := by rw [delta,ok _ _ h,Bool.xor_self]

theorem init [DecidableEq V] [DecidableEq E] {C : Choices V E}
    (order : Order d C) (sub : names C ⊆ L)
    (reach : ∀ v, Path (whole d (names C)) v (f v))
    (keep : ∀ e, e ∈ names C → inside d f e) :
    Good d L (names C) (fun _ => False) (fun e => e ∈ names C) f := by
  refine ⟨fun _ a => False.elim a,fun _ m => ⟨sub m,m,fun h => h⟩,
    fun _ h => keep _ (h.resolve_left id),?_,?_⟩
  · intro c flat x y eq
    have up (x) := constant (c := c) (fun _ m => flat _ (.inr m)) (reach x)
    rw [up x,up y,eq]
  · intro b m
    obtain ⟨c,h⟩ := potential order (unit b)
    exact ⟨c,by rw [h _ m]; simp [unit],fun _ a => False.elim a,
      fun a k ne => by rw [h _ k]; simp [unit,ne]⟩

/-- Cancel the gradients on any given list of B labels. Each witness
used in the elimination is assumed zero at the newly deleted edge. -/
theorem cancel (state : Good d L F X B f)
    (cannot : ∀ b, B b → ∀ c, Witness d X B b c → delta d c e = false)
    (g : Signal V) (ok : null d X g) (l : List E) :
    ∃ c, null d X c ∧ delta d c e = delta d g e ∧
      ∀ a, a ∈ l → B a → delta d c a = false := by
  induction l with
  | nil => exact ⟨g,ok,rfl,by simp⟩
  | cons b l ih =>
    obtain ⟨c,h,eq,clean⟩ := ih
    by_cases flag : B b ∧ delta d c b = true
    · obtain ⟨t,Lt⟩ := state.bridges _ flag.1
      refine ⟨plus c t,?_,?_,?_⟩
      · intro a m
        rw [delta_plus,plus,h a m,Lt.dead a m]; rfl
      · rw [delta_plus,plus,cannot _ flag.1 _ Lt,Bool.xor_false,eq]
      · intro a m k
        rw [delta_plus,plus]
        by_cases ne : a = b
        · rw [ne,Lt.one,flag.2]; rfl
        · rw [clean _ ((List.mem_cons.mp m).resolve_left ne) k,Lt.rest a k ne]; rfl
    · refine ⟨c,h,eq,?_⟩
      intro a m k
      rcases List.mem_cons.mp m with rfl|m
      · have off : ¬delta d c a = true := fun p => flag ⟨k,p⟩
        simpa using off
      · exact clean _ m k

theorem removable (state : Good d L F X B f) (within : inside d f e)
    (g : Signal V) (ok : null d X g) (diff : delta d g e = true) :
    ∃ b c, B b ∧ Witness d X B b c ∧ delta d c e = true := by
  by_cases has : ∃ b c, B b ∧ Witness d X B b c ∧ delta d c e = true
  · exact has
  have none (b : E) (u : B b) (c : Signal V) (h : Witness d X B b c) :
      delta d c e = false := by
    have k : ¬delta d c e = true := fun a => has ⟨b,c,u,h,a⟩
    simpa using k
  obtain ⟨c,dead,eq,all⟩ := cancel state none g ok L
  have n : null d (unite X B) c := by
    rintro a (m|m)
    · exact dead _ m
    · exact all _ (state.horiz _ m).1 m
  have bad := monochrome within (state.fibers c n)
  rw [eq,diff] at bad
  contradiction

theorem internal_swap (state : Good d L F X B f)
    (m : e ∈ L) (within : inside d f e) (_paid : B b)
    {c : Signal V} (w : Witness d X B b c) (cross : delta d c e = true) :
    Good d L F (insert X e) (remove B b) f := by
  constructor
  · rintro a (old|rfl)
    · exact state.dead a old
    · exact m
  · rintro a ⟨h,ne⟩
    obtain ⟨k,p,t⟩ := state.horiz a h
    refine ⟨k,p,?_⟩
    rintro (died|rfl)
    · exact t died
    · rw [w.rest a h ne] at cross; contradiction
  · rintro a ((h|rfl)|⟨h,_⟩)
    · exact state.same a (.inl h)
    · exact within
    · exact state.same a (.inr h)
  · intro k flat
    have zeroE : delta d k e = false := flat _ (.inl (.inr rfl))
    by_cases zeroB : delta d k b = false
    · apply state.fibers k
      rintro a (old|old)
      · exact flat _ (.inl (.inl old))
      · by_cases eq : a = b
        · exact eq.symm ▸ zeroB
        · exact flat _ (.inr ⟨old,eq⟩)
    · have h : null d (unite X B) (plus k c) := by
        rintro a (old|old)
        · rw [delta_plus,plus,flat _ (.inl (.inl old)),w.dead _ old]; rfl
        · by_cases eq : a = b
          · have bit : delta d k b = true := by simpa using zeroB
            rw [eq,delta_plus,plus,w.one,bit]; rfl
          · rw [delta_plus,plus,flat _ (.inr ⟨old,eq⟩),w.rest a old eq]; rfl
      have bad := monochrome within (state.fibers _ h)
      rw [delta_plus,plus,zeroE,cross] at bad
      contradiction
  · rintro a ⟨h,ne⟩
    obtain ⟨k,u⟩ := state.bridges a h
    by_cases off : delta d k e = false
    · exact ⟨k,u.one,fun j z => z.elim (u.dead _) (fun eq => eq.symm ▸ off),
        fun j z dif => u.rest j z.1 dif⟩
    · have bit : delta d k e = true := by simpa using off
      refine ⟨plus k c,?_,?_,?_⟩
      · rw [delta_plus,plus,u.one,w.rest a h ne]; rfl
      · rintro j (old|rfl)
        · rw [delta_plus,plus,u.dead _ old,w.dead _ old]; rfl
        · rw [delta_plus,plus,bit,cross]; rfl
      · rintro j ⟨v,x⟩ diff
        rw [delta_plus,plus,u.rest _ v diff,w.rest _ v x]; rfl

theorem internal (state : Good d L F X B f) (m : e ∈ L) (within : inside d f e) :
    ∃ C, Good d L F (insert X e) C f ∧
      (∀ a, C a → B a) ∧ Budget (fun a => B a ∧ ¬C a) 1 := by
  by_cases test : ∃ g, null d X g ∧ delta d g e = true
  · obtain ⟨g,ok,diff⟩ := test
    obtain ⟨b,c,paid,w,cross⟩ := removable state within g ok diff
    refine ⟨remove B b,internal_swap state m within paid w cross,
      fun _ t => t.1,[b],by simp,?_⟩
    rintro a ⟨h,miss⟩
    exact List.mem_singleton.mpr (Classical.byContradiction fun ne => miss ⟨h,ne⟩)
  have off (c) (h : null d X c) : delta d c e = false := by
    have no : ¬delta d c e = true := fun z => test ⟨c,h,z⟩
    simpa using no
  refine ⟨B,⟨?_,?_,?_,?_,?_⟩,fun _ p => p,[],Nat.zero_le _,fun _ k => False.elim (k.2 k.1)⟩
  · rintro a (old|rfl)
    · exact state.dead a old
    · exact m
  · intro a h
    obtain ⟨k,p,t⟩ := state.horiz a h
    refine ⟨k,p,?_⟩
    rintro (died|rfl)
    · exact t died
    · obtain ⟨c,u⟩ := state.bridges a h
      have z := u.one
      rw [off c u.dead] at z
      contradiction
  · rintro a ((h|rfl)|h)
    · exact state.same a (.inl h)
    · exact within
    · exact state.same a (.inr h)
  · intro k n
    exact state.fibers k (fun _ h => n _ (h.imp_left Or.inl))
  · intro a h
    obtain ⟨c,u⟩ := state.bridges a h
    exact ⟨c,u.one,fun _ h => h.elim (u.dead _) (fun eq => eq.symm ▸ off _ u.dead),u.rest⟩

end Reach.Free
