module

public import Two.Stream

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I : Type} {D : Context I} {l r : I → Int} {s : I → Keys}

abbrev numbers (I : Type) : I → Int → Cell := fun _ => num

/-- States of a sorted enumeration. Only the threshold and the accumulated
output are passed to the next iteration. -/
structure Cursor (s : I → Keys) (l r : I → Int) where
  i : I
  past : List Int
  todo : List Int
  t : Int
  eq : (s i).list = past ++ todo
  low : l i ≤ t
  high : t ≤ r i + 1
  done : ∀ x ∈ past, x < t
  pending : ∀ x ∈ todo, t ≤ x

structure Span (s : Keys) (l r : Int) : Prop where
  fine : l ≤ r+1
  inside : ∀ x ∈ s, l ≤ x ∧ x ≤ r

theorem Cursor.next (c : Cursor s l r) (hs : ∀ i, Span (s i) (l i) (r i)) :
    (s c.i).next c.t (r c.i) = c.todo.headD (r c.i + 1) := by
  apply Keys.next_iff
  have e : ∀ x, x ∈ s c.i ↔ x ∈ c.past ∨ x ∈ c.todo := by
    intro x; rw [← Keys.mem_list,c.eq,List.mem_append]
  have a := (s c.i).sorted
  rw [c.eq] at a
  have b := a.sublist (List.sublist_append_right c.past c.todo)
  have d := c.done
  have p := c.pending
  cases g : c.todo with
  | nil =>
    refine ⟨.inl rfl,?_⟩
    intro x hx t _
    have := (e x).mp hx
    rw [g] at this
    have := d x (this.resolve_right List.not_mem_nil)
    omega
  | cons z zs =>
    rw [g] at b e p
    have hz := (e z).mpr (.inr (by simp))
    refine ⟨.inr ⟨hz,p _ (by simp),(hs _).inside _ hz |>.2⟩,?_⟩
    intro x hx xt _
    rcases (e x).mp hx with v|v
    · have := d x v
      omega
    change z ≤ x
    rcases List.mem_cons.mp v with he|he
    · omega
    exact Int.le_of_lt ((List.pairwise_cons.mp b).1 x he)

def enumLoop (D : Context I) (hs : ∀ i, Span (s i) (l i) (r i)) :
    Loop D (Cursor s l r) where
  root c := c.i
  initial i := ⟨i,[],(s i).list,l i,rfl,Int.le_refl _,(hs i).fine,by simp,
    fun x hx => ((hs i).inside x hx).1⟩
  same _ := rfl
  state c := pair (num c.t) (serial num c.past.reverse)
  potential c := c.todo.length + 1
  bill _ := 1

def enumOut (D : Context I) (c : Cursor s l r) : Cell :=
  let x := (s c.i).next c.t (r c.i)
  if x ≤ r c.i then
    more (D.input c.i) (pair (num (x+1)) (pair (num x) (serial num c.past.reverse)))
  else stop (serial num c.past.reverse)

theorem enum_step (D : Context I) (hs : ∀ i, Span (s i) (l i) (r i))
    (c : Cursor s l r) : (enumLoop D hs).Step c (enumOut D c)
      (serial num (s c.i).list.reverse) := by
  have step := c.next hs
  have eq := c.eq
  have p := c.pending
  have a := (s c.i).sorted
  unfold enumOut
  rw [step]
  cases g : c.todo with
  | nil =>
    rw [g] at eq
    left
    simp [eq,enumLoop,g]
    omega
  | cons z zs =>
    rw [g] at eq p
    rw [eq] at a
    have t := a.sublist (List.sublist_append_right _ (z::zs))
    have mem : z ∈ s c.i := by rw [← Keys.mem_list,eq]; simp
    have m := (hs _).inside z mem
    have u := p z (by simp)
    have d : ∀ x ∈ c.past ++ [z], x < z+1 := by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · have := c.done x h
        omega
      · have := List.mem_singleton.mp h
        omega
    right
    refine ⟨⟨c.i,c.past++[z],zs,z+1,by simpa using eq,by omega,by omega,d,
      fun x hx => by have := (List.pairwise_cons.mp t).1 x hx; omega⟩,rfl,?_,?_⟩
    · simp [enumLoop,m.2]
    · simp [enumLoop,g]; omega

def enumerate (hl : Word δ D l) (hr : Word δ D r) (hs : ∀ i, Span (s i) (l i) (r i))
    (seek : ∀ {J : Type} {E : Context J} {g : J → I}, Access E D g →
      ∀ {x : J → Int}, Word δ E x → (∀ j, l (g j) ≤ x j ∧ x j ≤ r (g j)+1) →
        Word δ E (fun j => (s (g j)).next (x j) (r (g j)))) :
    Stream δ D (fun i => (s i).size+1) (fun i => (s i).list) (numbers I) := by
  let L := enumLoop D hs
  have w : Stream δ D (fun i => (s i).size+1) (fun i => (s i).list.reverse) (numbers I) := by
    refine ⟨L.run (out:=enumOut D) ?_ (fun _ => Nat.le_refl _) ?_ (enum_step D hs),?_⟩
    · exact (hl.read.both (Fast.nil D)).weaken (fun _ => by omega)
    · have e := Access.loop L
      have stateRead : Fast δ L.ctx (fun c => pair (num c.t) (serial num c.past.reverse)) :=
        L.stateFast
      have hi := hr.atCtx e
      have t : Word δ L.ctx (fun c => c.t) := ⟨stateRead.left,
        (hl.small.atCtx e).inside (hi.add (Word.int _ 1)).small Cursor.low Cursor.high⟩
      have x := seek e t (fun c => ⟨c.low,c.high⟩)
      apply Fast.freeze x.read
      intro E k z
      have y : Word δ E (fun c => (s c.i).next c.t (r c.i)) :=
        ⟨z.raiseTo _ (Nat.zero_le _),x.small.atCtx k⟩
      have tail := stateRead.right.atCtx k
      have next := (y.add (Word.int E 1)).read.both (y.read.both tail)
      exact (y.le (hi.atCtx k)).ite
        ((Word.int E 1).read.both ((L.base.atCtx k).both next)) tail.stop
    · exact .le fun i => by simp [Keys.size]
  simpa using w.reverse

def Stored.scan {v : I → Int → Cell} (h : Stored δ D s v)
    (hl : Word δ D l) (hr : Word δ D r) (hs : ∀ i, Span (s i) (l i) (r i)) :
    Stream δ D (fun i => (s i).size+1) (fun i => (s i).list) (numbers I) :=
  enumerate hl hr hs (fun e _ x _ => (h.atCtx e).next x (hr.atCtx e))

end Two.Machine
