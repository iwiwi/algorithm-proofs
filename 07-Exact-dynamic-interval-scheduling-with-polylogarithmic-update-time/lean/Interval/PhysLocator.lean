module

public import Interval.PhysSearch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

inductive BranchD (τ : Domain) where
  | blank
  | job (limit finish : Point τ)
  | node (limit fence : Point τ) (l r : Ptr τ)

def peekD (h : Heap τ) : Ptr τ → BranchD τ
  | .hit x y => .job x y
  | .addr i =>
    match h[i]? with
    | some ⟨.locator x y,s⟩ => .node x y s.a s.b
    | _ => .blank
  | _ => .blank

def limit (h : Heap τ) (p : Ptr τ) : Point τ :=
  match peekD h p with
  | .blank => .bot
  | .job x _ | .node x .. => x

variable {h : Heap τ} {p : Ptr τ} {s : Locator τ} {n : Nat}

theorem limit_eq (a : NamesD h p s) : limit h p = s.limit := by
  cases a with
  | nilL | hit => rfl
  | locator e _ _ => simp only [limit,peekD,e]; rfl

def locate (h : Heap τ) (x : Point τ) : Nat → Ptr τ → Proc (Option (Point τ))
  | 0,_ => output none
  | n+1,p =>
    match peekD h p with
    | .blank => output none
    | .job y t => output (if x.lt y then some t else none)
    | .node _ _ l r =>
      if x.lt (limit h l) then descend (locate h x n l) else descend (locate h x n r)

theorem locate_eq (ord : RAM.Ordered h) (a : NamesD h p s) (f : level p < n)
    (x : Point τ) : locate h x n p = Eval.locate x s := by
  induction n generalizing p s with
  | zero => omega
  | succ n ih =>
    cases a with
    | nilL | hit => rfl
    | locator e l r =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [locate,peekD,e,Eval.locate,limit_eq l,ih l i,ih r j]

def earlier (h : Heap τ) (y : Point τ) : Nat → Ptr τ → Point τ → Proc (Point τ)
  | 0,_,acc => output acc
  | n+1,p,acc =>
    match peekD h p with
    | .blank => output (later acc .bot)
    | .job x t => output (later acc (if t.lt y then x else .bot))
    | .node _ k l r =>
      if k.lt y then descend (earlier h y n r (later acc (limit h l)))
      else descend (earlier h y n l acc)

theorem earlier_eq (ord : RAM.Ordered h) (a : NamesD h p s) (f : level p < n)
    (y acc : Point τ) : earlier h y n p acc = Eval.earlier y s acc := by
  induction n generalizing p s acc with
  | zero => omega
  | succ n ih =>
    cases a with
    | nilL | hit => rfl
    | locator e l r =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [earlier,peekD,e,Eval.earlier,limit_eq l,ih l i _,ih r j _]

def high (h : Heap τ) (s : Ptr τ) : Proc Bool :=
  let a := locate h .bot (h.length+1) s
  match a.value with
  | none => ⟨false,a.code⟩
  | some r =>
    let b := locate h r (h.length+1) s
    ⟨b.value.isSome,a.code ⋄ b.code⟩

theorem high_eq (ord : RAM.Ordered h) (a : NamesD h p s) : high h p = Eval.high s := by
  simp only [high,Eval.high,locate_eq ord a (ample a) _]
  cases (Eval.locate .bot s).value <;> rfl

end Phys
end Interval.Live
