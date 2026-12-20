module

public import Interval.PhysJoin

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

variable {B d n : Nat} {h : Heap τ} {p : Ptr τ} {t : Rope τ}

theorem kids {i n : Nat} {k : Header τ} {s : Links τ} (good : RAM.Ordered h)
    (e : h[i]? = some ⟨k,s⟩) (a : level (.addr (τ:=τ) i) ≤ n+1) :
    level s.a ≤ n ∧ level s.b ≤ n :=
  ⟨down (good i _ e).1 a,down (good i _ e).2.1 a⟩

def cutL (h : Heap τ) (y : Point τ) : Nat → Ptr τ → Op τ (Ptr τ)
  | 0,p => .only h p
  | n+1,x =>
    match peek h x with
    | .run _ => .only h x
    | .node _ _ _ k p q =>
      if y.lt k then
        let x := cutL h y n p
        mark x (call x.code)
      else if k.lt y then
        let x := cutL h y n q
        let z := joining x.mem k p x.value
        mark z (call (x.code ⋄ z.code))
      else .only h p

theorem cutL_ok (ok : Clean B h) (le : d ≤ B) (y : Point τ)
    (a : NamesR h p t) (s : Width.Page d t) (fuel : level p ≤ n) :
    Drawn B d h (cutL h y n p) (Eval.cutL y t) := by
  induction n generalizing p t with
  | zero =>
    cases a with
    | flat => exact ⟨ok.id _,.flat _,s,rfl⟩
    | rope => simp [level] at fuel
  | succ n ih =>
    cases a with
    | flat => exact ⟨ok.id _,.flat _,s,rfl⟩
    | rope e ll rr =>
      obtain ⟨i,j⟩ := kids ok.order e fuel
      cases s with
      | node _ _ key l r =>
        simp only [cutL,peek,e,Eval.cutL]
        split
        · have a := ih ll l i
          exact ⟨a.grow.le (by simp only [call_time]; omega),a.root,a.page,
            by simp only [mark,a.code]⟩
        split
        · have x := ih rr r j
          have z := joining_ok x.grow.clean le key (x.grow.lift ll) x.root l x.page
          exact ⟨(x.grow.add z.grow).le (by simp only [call_time,Trace.time]; omega),
            z.root,z.page,by simp only [mark,x.code,z.code]⟩
        · exact ⟨ok.id _,ll,l,rfl⟩

def cutR (h : Heap τ) (y : Point τ) : Nat → Ptr τ → Op τ (Ptr τ)
  | 0,p => .only h p
  | n+1,x =>
    match peek h x with
    | .run _ => .only h x
    | .node _ _ _ k p q =>
      if k.lt y then
        let x := cutR h y n q
        mark x (call x.code)
      else if y.lt k then
        let x := cutR h y n p
        let z := joining x.mem k x.value q
        mark z (call (x.code ⋄ z.code))
      else .only h q

theorem cutR_ok (ok : Clean B h) (le : d ≤ B) (y : Point τ)
    (a : NamesR h p t) (s : Width.Page d t) (fuel : level p ≤ n) :
    Drawn B d h (cutR h y n p) (Eval.cutR y t) := by
  induction n generalizing p t with
  | zero =>
    cases a with
    | flat => exact ⟨ok.id _,.flat _,s,rfl⟩
    | rope => simp [level] at fuel
  | succ n ih =>
    cases a with
    | flat => exact ⟨ok.id _,.flat _,s,rfl⟩
    | rope e ll rr =>
      obtain ⟨i,j⟩ := kids ok.order e fuel
      cases s with
      | node _ _ key l r =>
        simp only [cutR,peek,e,Eval.cutR]
        split
        · have a := ih rr r j
          exact ⟨a.grow.le (by simp only [call_time]; omega),a.root,a.page,
            by simp only [mark,a.code]⟩
        split
        · have x := ih ll l i
          have z := joining_ok x.grow.clean le key x.root (x.grow.lift rr) x.page r
          exact ⟨(x.grow.add z.grow).le (by simp only [call_time,Trace.time]; omega),
            z.root,z.page,by simp only [mark,x.code,z.code]⟩
        · exact ⟨ok.id _,rr,r,rfl⟩

end Phys
end Interval.Live
