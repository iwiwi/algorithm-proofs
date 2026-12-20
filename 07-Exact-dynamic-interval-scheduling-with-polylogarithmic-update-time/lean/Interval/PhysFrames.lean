module

public import Interval.PhysStackRead

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def reframing (w : Params) (a : Path) (t : Tree τ) (h : Heap τ) :
    Nat → Ptr τ → StackOp τ
  | 0,_ => .only h ⟨.nil,1⟩
  | i+1,p =>
    match peekF h p with
    | none => .only h ⟨.nil,1⟩
    | some b =>
      let r := reframing w a t h i b.next
      let z := moving w none a t r.mem b.patch (current r.mem r.value.out)
      let m := save z.mem b.rank z.value.out r.value.out
      ⟨m.mem,⟨m.value,1+z.value.heap+r.value.heap⟩,call (r.code ⋄ z.code)⟩

def evacuating (t : Tree τ) (g h : Heap τ) : Nat → Ptr τ → StackOp τ
  | 0,_ => .only h ⟨.nil,1⟩
  | i+1,p =>
    match peekF g p with
    | none => .only h ⟨.nil,1⟩
    | some b =>
      let a := evacuating t g h i b.next
      let v := sweeping g t a.mem b.patch (current a.mem a.value.out)
      let m := save v.mem b.rank v.value.out a.value.out
      ⟨m.mem,⟨m.value,1+v.value.heap+a.value.heap⟩,call (a.code ⋄ v.code)⟩

variable {B n i k : Nat} {t t' : Tree τ} {h g : Heap τ} {p : Ptr τ} {s : Frames τ} {a : Path}

theorem reframing_ok (w : Params) (ok : Clean B h) (lim : n ≤ B) (le : leaves t' ≤ B)
    (more : leaves t ≤ leaves t') (route : Changes t t' a k)
    (root : NamesF h p s) (boards : Boards n t s) (f : level p < i) :
    Stacked B n t' h (reframing w a t' h i p) (Eval.reframing w a t' s) := by
  induction s generalizing p i with
  | nil =>
    cases i
    · exact ⟨ok.id _,.nilF,trivial,rfl,rfl⟩
    · simp only [reframing,Eval.reframing,peek_nil root]
      exact ⟨ok.id _,.nilF,trivial,rfl,rfl⟩
  | cons b bs ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨y,e,rank,fit,head,r,len⟩ := unpack ok root f
      have a' := ih r boards.2 len
      have v := moving_ok w none a'.grow.clean lim le more route (head.lift a'.grow)
        boards.1 (current_ok a'.root) a'.bound.current
      obtain ⟨u,z⟩ := save_ok v.grow.clean lim fit v.root v.bound (v.grow.lift a'.root)
      simp only [reframing,Eval.reframing,e,rank]
      exact ⟨((a'.grow.add v.grow).add u).le (by dsimp only; omega),z,⟨v.bound,a'.bound⟩,
        by simp only [a'.heap,v.heap],by simp only [a'.code,v.code]⟩

theorem evacuating_ok (old : Clean B g) (ok : Clean B h) (lim : n ≤ B) (le : leaves t ≤ B)
    (root : NamesF g p s) (boards : Boards n t s) (f : level p < i) :
    Stacked B n t h (evacuating t g h i p) (Eval.evacuating t s) := by
  induction s generalizing p i with
  | nil =>
    cases i
    · exact ⟨ok.id _,.nilF,trivial,rfl,rfl⟩
    · simp only [evacuating,Eval.evacuating,peek_nil root]
      exact ⟨ok.id _,.nilF,trivial,rfl,rfl⟩
  | cons b bs ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨y,e,rank,fit,head,r,len⟩ := unpack old root f
      have a' := ih r boards.2 len
      have v := sweeping_ok old.order a'.grow.clean lim le head boards.1
        (current_ok a'.root) a'.bound.current
      obtain ⟨u,z⟩ := save_ok v.grow.clean lim fit v.root v.bound (v.grow.lift a'.root)
      simp only [evacuating,Eval.evacuating,e,rank]
      exact ⟨((a'.grow.add v.grow).add u).le (by dsimp only; omega),z,⟨v.bound,a'.bound⟩,
        by simp only [a'.heap,v.heap],by simp only [a'.code,v.code]⟩

end Phys
end Interval.Live
