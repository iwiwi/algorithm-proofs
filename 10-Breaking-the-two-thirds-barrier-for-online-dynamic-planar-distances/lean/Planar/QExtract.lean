module
public import Planar.QMatch

@[expose] public section

namespace Planar.QFast
open Planar.QCircuit Planar.QSettle Planar.Credit

variable {V E U : Type} [DecidableEq V] {b : Book V} {x : Hub} {r : Labels V}
    {s v w : V} {a c H M k : Nat} {P : Problem V E} {δ : V → Nat}

structure Report (V : Type) where
  settled : List (V × Nat)
  work : Nat

def writeback : List (V × Nat) → Labels V → Labels V
  | [],r => r
  | (v,a)::xs,r => writeback xs (Book.alter r v (some a))

def extract (b : Book V) (dir : V → List Key) : Nat → Hub → Report V
  | 0,_ => ⟨[],0⟩
  | k+1,x =>
    let c := Book.queryCost x
    match b.top x with
    | none => ⟨[],c⟩
    | some (v,a) =>
      let jobs := dir v
      let y := extract b dir k (b.batch a jobs x)
      ⟨(v,a)::y.settled,c + (1 + b.batchCost a jobs x) + y.work⟩

def Book.solve (b : Book V) (k : Nat) :=
  let dir := b.index
  extract b dir k b.initial

def Report.result (R : Report V) := writeback R.settled (fun _ => none)

def notices (b : Book V) (R : Report V) :=
  total (fun v => (b.index v).length) (R.settled.map Prod.fst)

structure Complete (P : Problem V E) (δ : V → Nat) (r : Labels V) : Prop where
  sound : Sound P δ r
  answers : ∀ w, P.active w → r w = some (δ w)

structure Final (P : Problem V E) (δ : V → Nat) (b : Book V) (r : Labels V)
    (H k : Nat) (R : Report V) : Prop where
  valid : Complete P δ (writeback R.settled r)
  fresh : ∀ v ∈ R.settled.map Prod.fst, r v = none
  unique : (R.settled.map Prod.fst).Nodup
  bound : R.settled.length ≤ k
  efforts : R.work ≤ k*(H+3) + Book.rate H * notices b R

variable (I : Index U M) (f : U → V)

theorem settle (t : Starts P s δ) (h : Sound P δ r) (g : QSettle.Best P r (v,a)) :
    Sound P δ (Book.alter r v (some a)) := by
  obtain ⟨_,_,o,l⟩ := t.access h g.1.1
  have eq : δ v = a := Nat.le_antisymm (t.bound h g.1) (Nat.le_trans (g.2 _ _ o) l)
  intro x d z
  unfold Book.alter at z
  split at z
  · rename_i e;subst x
    exact ⟨g.1.1.1,eq.trans (Option.some.inj z)⟩
  · exact h _ _ z

theorem decrease (g : QSettle.Best P r (v,a)) (all : ∀ x, P.active x → ∃ i, f i = x) :
    size I f P (Book.alter r v (some a)) < size I f P r := by
  obtain ⟨i,eq⟩ := all v g.1.1.1
  apply I.strict (u:=i)
  · rintro j ⟨q,y⟩
    unfold Book.alter at y
    split at y
    · contradiction
    · exact ⟨q,y⟩
  · rw [eq]
    simp [pending,Book.alter]
  · rw [eq];exact g.1.1

theorem final_empty (ok : Complete P δ r) (b : Book V) (u : c ≤ k*(H+3)) :
    Final P δ b r H k ⟨[],c⟩ :=
  ⟨ok,by simp,by simp,Nat.zero_le _,Nat.le_trans u (Nat.le_add_right ..)⟩

theorem finish (t : Starts P s δ) (m : Matches P b) (q : b.valid H) (w : b.count.log2+1 ≤ H)
    (all : ∀ x, P.active x → ∃ i, f i = x)
    (p : b.Ok x) (g : b.Agrees x r) (h : Sound P δ r) (cap : size I f P r ≤ k) :
    Final P δ b r H k (extract b b.index k x) := by
  induction k generalizing x r with
  | zero =>
    refine final_empty ⟨h,?_⟩ b (Nat.zero_le _)
    intro v u
    cases a : r v with
    | none =>
      have := t.progress I f h all (x:=v) ⟨u,a⟩
      omega
    | some y => exact congrArg some (h _ _ a).2.symm
  | succ k ih =>
    have look := p.look w
    rw [extract]
    dsimp only
    cases a : b.top x with
    | none =>
      exact final_empty ⟨h,m.done p g h a t⟩ b (by rw [Nat.succ_mul];omega)
    | some z =>
      obtain ⟨v,c⟩ := z
      have best := m.best p g h a
      have e : r v = none := best.1.1.2
      have fresh := g.fresh e
      have once := b.indexed_once v
      have next := ih (p.batch q c fresh once) (g.signal (v:=v) c)
        (settle t h best) (by have := decrease I f best all;omega)
      have bill := p.charged q w c fresh once
      let R := extract b b.index k (b.batch c (b.index v) x)
      have ne : v ∉ R.settled.map Prod.fst := by
        intro bad
        have no := next.fresh v bad
        simp [Book.alter] at no
      dsimp only
      refine ⟨next.valid,?_,List.nodup_cons.mpr ⟨ne,next.unique⟩,Nat.succ_le_succ next.bound,?_⟩
      · intro z mem
        rcases List.mem_cons.mp mem with rfl|y
        · exact e
        · have neq : z ≠ v := fun eq => ne (eq ▸ y)
          simpa [Book.alter,neq] using next.fresh z y
      · have cost := next.efforts
        simp only [notices,List.map_cons,total] at cost ⊢
        rw [Nat.succ_mul,Nat.mul_add (Book.rate H)]
        omega

def Book.fee (b : Book V) (H k : Nat) :=
  b.budget H + (k*(H+3)+Book.rate H*b.volume)

theorem run (t : Starts P s δ) (m : Matches P b) (q : b.valid H) (w : b.count.log2+1 ≤ H)
    (all : ∀ x, P.active x → ∃ i, f i = x)
    (cap : I.count (fun u => P.active (f u)) ≤ k) :
    Complete P δ (b.solve k).result ∧
      b.initCost + (b.solve k).work ≤ b.fee H k ∧
      (b.solve k).settled.length ≤ k := by
  have p := finish I f (r:=fun _ => none) t m q w all (Book.start q)
    (fun k _ => b.initial_seen k) (by intro _ _ bad;contradiction)
    (k:=k) (Nat.le_trans (I.count_le (fun _ f => f.1)) cap)
  have e := Book.notify_once (b:=b) _ p.unique
  exact ⟨p.valid,Nat.add_le_add (Book.prepare q w) (Nat.le_trans p.efforts
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _)),p.bound⟩

end Planar.QFast
