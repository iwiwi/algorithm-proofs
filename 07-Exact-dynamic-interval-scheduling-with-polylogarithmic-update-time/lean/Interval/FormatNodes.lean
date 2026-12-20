module

public import Interval.FormatFrame

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

variable {α : Type}

/-- At most four words per field, including a cached length and tag.
Sixteen more words per record allow a variant, a parent link, a
free-list link and local bookkeeping. -/
def Fits (c : Codec τ α) := 4*c.size+16 ≤ 4096

theorem room {c : Codec τ α} (h : Fits c) (x : α) :
    4*(c.put x).length+16 ≤ 4096 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (c.fits x)) _) h

def external (c : Codec τ α) (x : α) := buffers (c.put x)

def handles : Codec τ (List Nat) :=
  atom .handles (fun _ _ h => Field.handles.inj h)

def data : Codec τ (List (Online.Span τ)) :=
  atom .initial (fun _ _ h => Field.initial.inj h)

def span : Codec τ (Online.Span τ) :=
  (pair key key).via (fun x => (x.l,x.r))
    (by intro x y; cases x; cases y; simp)

def pool : Codec τ Online.PoolState :=
  (pair count handles).via (fun x => (x.top,x.free))
    (by intro x y; cases x; cases y; simp)

def server : Codec τ (Online.Server τ) :=
  (pair pool state).via (fun x => (x.pool,x.core))
    (by intro x y; cases x; cases y; simp)

def reply : Codec τ (Online.Reply τ) :=
  (pair server (pair (maybe count (fun _ => rfl)) (pair count (pair count count)))).via
    (fun x => (x.server,x.handle,x.answer,x.work,x.peak))
    (by intro x y; cases x; cases y; simp)

theorem public_buffers (r : Online.Reply τ) :
    external reply r = r.server.pool.free.length := by
  rw [external,Codec.exactRent]
  change 0+r.server.pool.free.length+0+0 = _
  simp

def spatialFields : Tree τ → Option (Nat × Token τ × Tree τ × Tree τ)
  | .empty => .none
  | .node n x l r => some (n,x,l,r)

def spatial : Codec τ (Tree τ) :=
  (maybe (pair count (pair token (pair tree tree))) (fun _ => rfl)).via spatialFields
    (by intro x y; cases x <;> cases y <;> simp [spatialFields])

def trieFields : Slots τ → Sum (Option (Option (J τ))) (Slots τ × Slots τ)
  | .nil => .inl .none
  | .item v => .inl (some v)
  | .fork l r => .inr (l,r)

def trie : Codec τ (Slots τ) :=
  (either (maybe item (fun _ => rfl)) (pair dict dict)).via trieFields
    (by intro x y; cases x <;> cases y <;> simp [trieFields])

def planFields : Plan τ → Sum (Live.Action τ) (Point τ × Plan τ × Plan τ)
  | .page c => .inl c
  | .node k l r => .inr (k,l,r)

def branch : Codec τ (Plan τ) :=
  (either command (pair point (pair plan plan))).via planFields
    (by intro x y; cases x <;> cases y <;> simp [planFields])

theorem branch_bill (p : Plan τ) : external branch p+1 = planCells p := by
  rw [external,Codec.exactRent]
  cases p with
  | page => rfl
  | node k l r =>
    change 0+(planCells l+planCells r)+1 = _
    rw [Nat.zero_add,planCells]

/-- The host nodes have no extra scratch buffers. Their child
references are charged by the host allocation proof. -/
def hostCost : Field τ → Nat
  | .spatial t => vertices t
  | .slots s => nodes s
  | _ => 0

def children (c : Codec τ α) (x : α) := ((c.put x).map hostCost).sum

theorem spatial_count (t : Tree τ) :
    children spatial t + Host.present t = vertices t := by
  cases t with
  | empty => rfl
  | node n x l r =>
    change 0+(0+(0+(0+(0+(vertices l + (vertices r + 0))))))+1 = vertices l+1+vertices r
    omega

theorem trie_count (s : Slots τ) :
    children trie s + (1-Host.hole s) = nodes s := by
  cases s with
  | nil => rfl
  | item v => cases v <;> rfl
  | fork l r =>
    change 0+(nodes l+(nodes r+0))+1 = 1+nodes l+nodes r
    omega

/-- Encoded list cells, including the next link and all inline fields. -/
def listCost (c : Codec τ α) (link : Codec τ (List α)) : List α → Nat
  | [] => 0
  | x::xs => external (pair c link) (x,xs) + 1

theorem list_bill {c : Codec τ α} {link : Codec τ (List α)}
    (i : ∀ x, c.rent x = 0) (j : ∀ xs, link.rent xs = xs.length) (xs : List α) :
    listCost c link xs = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [listCost,external,Codec.exactRent]
    change c.rent x + link.rent xs + 1 = _
    rw [i,j,Nat.zero_add]
    rfl

def orders : Codec τ (Point τ × Live.Action τ) := pair point command

end Format
end Engine
end Interval.Live
