module

public import Interval.PhysFrames

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def popping (w : Params) (t : Tree τ) (i : Job τ.T) (h : Heap τ) :
    Nat → Ptr τ → StackOp τ
  | 0,_ => .only h ⟨.nil,1⟩
  | k+1,p =>
    match peekF h p with
    | none => .only h ⟨.nil,1⟩
    | some b =>
      let find := ownerSearch h i t b.patch.bag
      let tail := if find.value then Op.same h ⟨b.next,0⟩ else popping w t i h k b.next
      let z := revising w none i t tail.mem b.patch (current tail.mem tail.value.out)
      let m := save z.mem b.rank z.value.out.1 tail.value.out
      ⟨m.mem,⟨m.value,1+z.value.heap+tail.value.heap⟩,call (find.code ⋄ tail.code ⋄ z.code)⟩

variable {B n k : Nat} {t : Tree τ} {h : Heap τ} {p : Ptr τ} {s : Frames τ}

theorem popping_ok (w : Params) (i : Job τ.T) (ok : Clean B h) (lim : n ≤ B)
    (le : leaves t ≤ B) (root : NamesF h p s) (boards : Boards n t s) (f : level p < k) :
    Stacked B n t h (popping w t i h k p) (Eval.popping w t i s) := by
  induction s generalizing p k with
  | nil =>
    cases k
    · exact ⟨ok.id _,.nilF,trivial,rfl,rfl⟩
    · simp only [popping,Eval.popping,peek_nil root]
      exact ⟨ok.id _,.nilF,trivial,rfl,rfl⟩
  | cons b bs ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨y,e,rank,fit,head,r,len⟩ := unpack ok root f
      let found := (Eval.ownerSearch i t b.patch.bag).value
      have tail : Stacked B n t h
          (if found then Op.same h ⟨y.next,0⟩ else popping w t i h k y.next)
          (if found then now ⟨bs,0⟩ else Eval.popping w t i bs) := by
        split
        · exact ⟨ok.id _,r,boards.2,rfl,rfl⟩
        · exact ih r boards.2 len
      unfold found at tail
      have v := revising_ok w none i tail.grow.clean lim le (head.lift tail.grow)
        boards.1 (current_ok tail.root) tail.bound.current
      obtain ⟨u,z⟩ := save_ok v.grow.clean lim fit v.root v.bound (v.grow.lift tail.root)
      simp only [popping,Eval.popping,e,rank,ownerSearch_eq head.bag]
      exact ⟨((tail.grow.add v.grow).add u).le (by dsimp only; omega),z,⟨v.bound,tail.bound⟩,
        by simp only [tail.heap,v.heap],by simp only [tail.code,v.code]⟩

theorem popping_length (w : Params) (i : Job τ.T) (t : Tree τ) (s : Frames τ) :
    (Eval.popping w t i s).value.out.length = s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    simp only [Eval.popping,List.length_cons]
    split
    · rfl
    · rw [ih]

theorem reframing_length (w : Params) (a : Path) (t : Tree τ) (s : Frames τ) :
    (Eval.reframing w a t s).value.out.length = s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih => simp only [Eval.reframing,List.length_cons,ih]

end Phys
end Interval.Live
