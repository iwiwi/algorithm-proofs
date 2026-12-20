module

public import Interval.PhysAssemble

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open Direct.Rope
variable {τ : Domain}

namespace Phys

variable {n : Nat} {h : Heap τ} {p : Ptr τ} {t : Rope τ}

theorem ample {obj : Object τ} (r : Names h p obj) : level p < h.length+1 :=
  Nat.lt_succ_of_le (enough r)

theorem strict {p : Ptr τ} {i n : Nat} (a : p.prior i) (f : level (.addr (τ:=τ) i) < n+1) :
    level p < n := by
  have := prior_level a
  simp only [level] at f
  omega

theorem descend_pair {i n : Nat} {c : Cell τ} (ord : RAM.Ordered h)
    (e : h[i]? = some c) (f : level (.addr (τ:=τ) i) < n+1) :
    level c.refs.a < n ∧ level c.refs.b < n :=
  ⟨strict (ord _ _ e).1 f,strict (ord _ _ e).2.1 f⟩

def point (h : Heap τ) (x : Point τ) : Nat → Ptr τ → Proc (Tag τ)
  | 0,p => output (edge h p)
  | n+1,p =>
    match peek h p with
    | .run v => output v
    | .node _ _ _ k l r =>
      if x.lt k then descend (point h x n l) else descend (point h x n r)

theorem point_eq (ord : RAM.Ordered h) (a' : NamesR h p t) (f : level p < n)
    (x : Point τ) : point h x n p = Eval.point x t := by
  induction n generalizing p t with
  | zero => omega
  | succ n ih =>
    cases a' with
    | flat v => rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [point,peek,e,Eval.point,ih x i,ih y j]

def inverse (h : Heap τ) (k : Nat) (z : Point τ) : Nat → Ptr τ → Point τ → Proc (Point τ)
  | 0,_,a => output (if k = 0 ∧ a.lt z then z else a)
  | n+1,p,a =>
    match peek h p with
    | .run none => output (if k = 0 ∧ a.lt z then z else a)
    | .run (some _) => output a
    | .node _ _ _ y l r =>
      if past k z ((edge h l).getD ⟨0,y.prev⟩) then descend (inverse h k z n l a)
      else descend (inverse h k z n r y)

theorem inverse_eq (ord : RAM.Ordered h) (a' : NamesR h p t) (f : level p < n)
    (k : Nat) (z : Point τ) (a : Point τ) : inverse h k z n p a = Eval.inverse k z t a := by
  induction n generalizing p t a with
  | zero => omega
  | succ n ih =>
    cases a' with
    | flat v => cases v <;> rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [inverse,peek,e,Eval.inverse,ih x i _,ih y j _,edge_eq x]

def suffix (h : Heap τ) (x : Point τ) : Nat → Ptr τ → Tag τ → Proc (Tag τ)
  | 0,p,acc => output (pick (edge h p) acc)
  | n+1,p,acc =>
    match peek h p with
    | .run v => output (pick v acc)
    | .node _ _ _ k l r =>
      if x.lt k then descend (suffix h x n l (pick (sample h r) acc))
      else descend (suffix h x n r acc)

theorem suffix_eq (ord : RAM.Ordered h) (a' : NamesR h p t) (f : level p < n)
    (x : Point τ) (acc : Tag τ) : suffix h x n p acc = Eval.suffix x t acc := by
  induction n generalizing p t acc with
  | zero => omega
  | succ n ih =>
    cases a' with
    | flat v => rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [suffix,peek,e,Eval.suffix,ih x i _,ih y j _,sample_eq y]

def prefixPart (h : Heap τ) (x : Point τ) : Nat → Ptr τ → Tag τ → Proc (Tag τ)
  | 0,p,acc => output (pick acc (edge h p))
  | n+1,p,acc =>
    match peek h p with
    | .run v => output (pick acc v)
    | .node _ _ _ k l r =>
      if x.lt k then descend (prefixPart h x n l acc)
      else descend (prefixPart h x n r (pick acc (sample h l)))

theorem prefixPart_eq (ord : RAM.Ordered h) (a' : NamesR h p t) (f : level p < n)
    (x : Point τ) (acc : Tag τ) : prefixPart h x n p acc = Eval.prefixPart x t acc := by
  induction n generalizing p t acc with
  | zero => omega
  | succ n ih =>
    cases a' with
    | flat v => rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [prefixPart,peek,e,Eval.prefixPart,ih x i _,ih y j _,sample_eq x]

def span (h : Heap τ) (x y : Point τ) : Nat → Ptr τ → Proc (Tag τ)
  | 0,p => output (edge h p)
  | n+1,p =>
    match peek h p with
    | .run v => output v
    | .node _ _ _ k l r =>
      if y.lt k then descend (span h x y n l)
      else if x.lt k then
        let a := suffix h x n l none
        let b := prefixPart h y n r none
        ⟨pick a.value b.value,.visit ⋄ a.code ⋄ b.code⟩
      else descend (span h x y n r)

theorem span_eq (ord : RAM.Ordered h) (a' : NamesR h p t) (f : level p < n)
    (x y : Point τ) : span h x y n p = Eval.span x y t := by
  induction n generalizing p t with
  | zero => omega
  | succ n ih =>
    cases a' with
    | flat v => rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [span,peek,e,Eval.span,ih x i,ih y j,suffix_eq ord x i _,prefixPart_eq ord y j _]

def sending (h : Heap τ) (a : Point τ) : Nat → Ptr τ → Commands τ → Proc (Batch τ)
  | 0,_,tail => .pure ⟨tail,0,1⟩
  | n+1,p,tail =>
    match peek h p with
    | .run v => ⟨⟨(a,say v)::tail,1,1⟩,.hold 1 leaf⟩
    | .node _ _ _ k l r =>
      let right := sending h k n r tail
      let left := sending h a n l right.value.actions
      ⟨⟨left.value.actions,left.value.leaves+right.value.leaves,1+left.value.time+right.value.time⟩,
        call (right.code ⋄ .hold right.value.leaves left.code)⟩

theorem sending_eq (ord : RAM.Ordered h) (a' : NamesR h p t) (f : level p < n)
    (a : Point τ) (tail : Commands τ) : sending h a n p tail = Eval.sending a t tail := by
  induction n generalizing p t a tail with
  | zero => omega
  | succ n ih =>
    cases a' with
    | flat v => rfl
    | rope e x y =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [sending,peek,e,Eval.sending,ih y j _ _,ih x i _ _]


end Phys
end Interval.Live
