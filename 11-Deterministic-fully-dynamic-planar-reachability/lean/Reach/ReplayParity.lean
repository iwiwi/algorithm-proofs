module
public import Reach.ReplaySearch

@[expose] public section

/-! On small instances enumerate the same parity constraints directly. Equal links give exactly the same signs, including the tie breaking by first source. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Hub
variable {G H U V : Wiring}

def parity (G H : Wiring) (L : List Nat) := search (graph (wire G H)) (seeds L)

theorem signs (g : link G = link U) (h : link H = link V) (L : List Nat) :
    sign (parity G H L) = sign (run U V L) := by
  funext x
  have r : rule2 G H = rule2 U V := by
    funext a b
    simp only [rule2,rule,g,h]
  have k : ∀ t b, (t,b) ∈ seeds L →
      (Path (Wave.arc (graph (wire G H))) t (address (x,false)) ↔
        Path (Wave.arc (graph (wire U V))) t (address (x,false))) := by
    intro t b w
    obtain ⟨y,_,q⟩ := List.mem_flatMap.mp w
    simp only [seed,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at q
    rcases q with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [connected,connected,r]
  unfold sign parity run
  rw [search_eq]
  exact congrArg (fun a : Option Bool => a.getD false)
    (same_label _ _ _ _ [] k (by simp) (by simp))

def dense (L : List X) (R : List Y) (u : X → Nat) (v : Y → Nat)
    (f : X → Y → Bool) : Wiring :=
  let P := L.flatMap fun a => ((R.filter (f a)).map fun b => (u a,v b))
  (P,P.map (fun z => (z.2,z.2)))

theorem dense_spec (L : List X) (R : List Y) (u : X → Nat) (v : Y → Nat)
    (f : X → Y → Bool) :
    link (dense L R u v f) x y ↔
      ∃ a ∈ L, ∃ b ∈ R, u a = x ∧ v b = y ∧ f a b = true := by
  simp only [link,dense,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨k,⟨a,p,b,⟨q,w⟩,m,h⟩,z,_,i,j⟩
    exact ⟨a,p,b,q,m,h.trans (j.symm.trans i),w⟩
  rintro ⟨a,p,b,q,rfl,rfl,w⟩
  exact ⟨_,⟨a,p,b,⟨q,w⟩,rfl,rfl⟩,(u a,v b),⟨a,p,b,⟨q,w⟩,rfl⟩,rfl,rfl⟩

open LR

def lower (R : List Row) (L : List Leaf) :=
  dense R L focus node (fun a b => @decide (force a b) (by unfold force holds; infer_instance))
def ties (R : List Row) (L : List Leaf) :=
  dense R L hub node (fun a b => @decide (tie a b) (by unfold tie holds; infer_instance))
def conflicts (R : List Row) :=
  dense R R focus focus (fun a b => @decide (conflict a b) (by unfold conflict rival; infer_instance))
def labels (R : List Row) (L : List Leaf) :=
  parity (plus (lower R L) (ties R L)) (conflicts R) (starts R)

theorem labels_eq (R : List Row) (L : List Leaf) :
    sign (labels R L) = sign (resolve R L) := by
  apply signs
  · funext x y
    apply propext
    rw [link_plus,equal_link]
    simp only [lower,ties,dense_spec,decide_eq_true_eq]
  funext x y
  apply propext
  rw [opposite_link]
  simp only [conflicts,dense_spec,decide_eq_true_eq]

end Reach.Replay
