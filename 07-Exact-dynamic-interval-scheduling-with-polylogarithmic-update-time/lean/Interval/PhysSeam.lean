module

public import Interval.PhysCuts

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

def firstTag (h : Heap τ) : Nat → Ptr τ → Proc (Tag τ)
  | 0,p => output (edge h p)
  | n+1,p =>
    match peek h p with
    | .run v => output v
    | .node _ _ _ _ a _ => descend (firstTag h n a)

def edgePoint (h : Heap τ) (right : Bool) : Nat → Ptr τ → Proc (Option (Point τ))
  | 0,_ => .pure none
  | n+1,p =>
    match peek h p with
    | .run _ => .pure none
    | .node _ _ _ k a b =>
      let z := if right then edgePoint h right n b else edgePoint h right n a
      ⟨some (z.value.getD k),call z.code⟩

variable {B d n : Nat} {h : Heap τ} {p q : Ptr τ} {l r t : Rope τ} {k : Point τ}

theorem firstTag_eq (ord : RAM.Ordered h) (a : NamesR h p t) (f : level p ≤ n) :
    firstTag h n p = Eval.firstTag t := by
  induction n generalizing p t with
  | zero =>
    cases a with
    | flat => rfl
    | rope => simp [level] at f
  | succ n ih =>
    cases a with
    | flat => rfl
    | rope e x _ => simp only [firstTag,peek,e,Eval.firstTag,ih x (kids ord e f).1]

theorem edgePoint_eq (ord : RAM.Ordered h) (a : NamesR h p t) (f : level p ≤ n)
    (right : Bool) : edgePoint h right n p = Eval.edgePoint right t := by
  induction n generalizing p t with
  | zero =>
    cases a with
    | flat => rfl
    | rope => simp [level] at f
  | succ n ih =>
    cases a with
    | flat => rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := kids ord e f
      simp only [edgePoint,peek,e,Eval.edgePoint,ih x i,ih y j]

def merging (h : Heap τ) (k : Point τ) (p q : Ptr τ) : Op τ (Ptr τ) :=
  let s := firstTag h h.length q
  if sameTag (edge h p) s.value then
    let y := edgePoint h false h.length q
    match y.value with
    | none => ⟨h,p,call (s.code ⋄ y.code)⟩
    | some z =>
      let t := cutR h z h.length q
      let r := joining t.mem z p t.value
      mark r (call (s.code ⋄ y.code ⋄ t.code ⋄ r.code))
  else
    let r := joining h k p q
    mark r (call (s.code ⋄ r.code))

theorem merging_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (a : NamesR h p l) (b : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Drawn B d h (merging h k p q) (Eval.merging k l r) := by
  simp only [merging,Eval.merging,edge_eq a,firstTag_eq ok.order b (enough b),
    edgePoint_eq ok.order b (enough b)]
  split
  · cases e : (Eval.edgePoint false r).value with
    | none => exact ⟨ok.id _,a,s,rfl⟩
    | some z =>
      have zk := t.border false z ((Eval.edgePoint_ok false r).eq.symm.trans e)
      have cut := cutR_ok ok le z b t (enough b)
      have u := joining_ok cut.grow.clean le zk (cut.grow.lift a) cut.root s cut.page
      exact ⟨(cut.grow.add u.grow).le (by simp only [call_time,Trace.time]; omega),
        u.root,u.page,by simp only [mark,cut.code,u.code]⟩
  · have u := joining_ok ok le key a b s t
    exact ⟨u.grow.le (by simp only [call_time,Trace.time]; omega),
      u.root,u.page,by simp only [mark,u.code]⟩

end Phys
end Interval.Live
