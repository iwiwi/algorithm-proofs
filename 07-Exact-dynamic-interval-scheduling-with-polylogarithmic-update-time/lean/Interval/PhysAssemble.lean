module

public import Interval.PhysPanel

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

structure Sources (τ : Domain) where
  old : Two τ
  base : Ptr τ

structure SourcesRep (h : Heap τ) (p : Sources τ) (s : Input τ) : Prop where
  old : TwoRep h p.old s.old
  base : NamesR h p.base s.base

structure Sliced (B d : Nat) (h : Heap τ) (z : Op τ (Sources τ)) (e : Proc (Input τ)) : Prop where
  grow : Grows B h z.mem (3*e.code.time)
  root : SourcesRep z.mem z.value e.value
  bounded : Width.Source d e.value
  code : z.code = e.code

variable {B d n : Nat} {h g : Heap τ} {p : Sources τ} {s : Input τ}

theorem SourcesRep.lift (a : SourcesRep h p s) (e : Grows B h g n) :
    SourcesRep g p s := ⟨a.old.lift e,e.lift a.base⟩

def slicing (cut : Heap τ → Point τ → Nat → Ptr τ → Op τ (Ptr τ))
    (h : Heap τ) (k : Point τ) (p : Sources τ) : Op τ (Sources τ) :=
  let a := cut h k h.length p.old.full
  let b := cut a.mem k a.mem.length p.old.mask
  let c := cut b.mem k b.mem.length p.base
  ⟨c.mem,⟨⟨b.value,a.value⟩,c.value⟩,call (a.code ⋄ b.code ⋄ c.code)⟩

theorem slicing_ok {cut : Heap τ → Point τ → Nat → Ptr τ → Op τ (Ptr τ)}
    {clip : Point τ → Rope τ → Proc (Rope τ)}
    (rule : ∀ {h : Heap τ} {p : Ptr τ} {t : Rope τ} {n : Nat},
      Clean B h → d ≤ B → ∀ k, NamesR h p t → Width.Page d t → level p ≤ n →
      Drawn B d h (cut h k n p) (clip k t))
    (ok : Clean B h) (le : d ≤ B) (k : Point τ) (a : SourcesRep h p s)
    (x : Width.Source d s) :
    Sliced B d h (slicing cut h k p) (Eval.slicing clip k s) := by
  have l := rule ok le k a.old.full x.old.full (enough a.old.full)
  have r := rule l.grow.clean le k (l.grow.lift a.old.mask) x.old.mask
    (enough (l.grow.lift a.old.mask))
  have b := (l.grow.add r.grow).lift a.base
  have y := rule r.grow.clean le k b x.base (enough b)
  simp only [slicing,Eval.slicing]
  exact ⟨((l.grow.add r.grow).add y.grow).le (by simp only [call_time,Trace.time]; omega),
    ⟨⟨y.grow.lift r.root,(r.grow.add y.grow).lift l.root⟩,y.root⟩,
    ⟨⟨r.page,l.page⟩,y.page⟩,by rw [l.code,r.code,y.code]⟩

def taking (p : Sources τ) : Action τ → Two τ
  | .keep => p.old
  | .clear => ⟨.flat none,p.base⟩
  | .paint v => ⟨.flat (some v),.flat (some v)⟩

theorem taking_ok (a : SourcesRep h p s) (act : Action τ) :
    TwoRep h (taking p act) (takePage s act) := by
  cases act with
  | keep => exact a.old
  | clear => exact ⟨.flat _,a.base⟩
  | paint => exact ⟨.flat _,.flat _⟩

def assembling (h : Heap τ) : Plan τ → Sources τ → Op τ (Two τ)
  | .page act,p => .only h (taking p act)
  | .node k l r,p =>
    let a := slicing cutL h k p
    let b := slicing cutR a.mem k p
    let left := assembling b.mem l a.value
    let right := assembling left.mem r b.value
    let z := fusing right.mem k left.value right.value
    mark z (call (a.code ⋄ b.code ⋄ left.code ⋄ right.code ⋄ z.code))

theorem assembling_ok {m : Plan τ} (ok : Clean B h) (le : d ≤ B)
    (a : SourcesRep h p s) (x : Width.Source d s) (prog : Program d m) :
    Panel B d h (assembling h m p) (Eval.assembling m s) := by
  induction prog generalizing h p s with
  | page act => exact ⟨ok.id _,taking_ok a _,x.take act,rfl⟩
  | @split k l r key _ _ il ir =>
    have u := slicing_ok (cut:=cutL) (clip:=Eval.cutL) cutL_ok ok le k a x
    have v := slicing_ok (cut:=cutR) (clip:=Eval.cutR) cutR_ok u.grow.clean le k (a.lift u.grow) x
    have i := il v.grow.clean (u.root.lift v.grow) u.bounded
    have j := ir i.grow.clean (v.root.lift i.grow) v.bounded
    have z := fusing_ok j.grow.clean le key (i.root.lift j.grow) j.root i.page j.page
    simp only [assembling,Eval.assembling]
    exact ⟨((((u.grow.add v.grow).add i.grow).add j.grow).add z.grow).le
      (by simp only [call_time,Trace.time]; omega),z.root,z.page,
      by simp only [mark,u.code,v.code,i.code,j.code,z.code]⟩

end Phys
end Interval.Live
