module
public import Reach.ReplayMeaning

@[expose] public section

/-! Static replay directory and its connection to the repair plans at each level. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Rails Alg Bracket
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b d : Nat}
  {B C P : List Nat} {f g : Flux.Signal Nat} {Z : Overlay}

abbrev Form := Rails.Plan × Bay.Pair
abbrev Book := Tree (Tree Form)

def forms (S : Foil.Sheet) (N M : Tree Nat) (leaf : Bool) :=
  keyed (nodes S N) fun i =>
    let R := groupOf S N i
    (inventory N M leaf R,Bay.borders (slice N R))

def book (S : Foil.Sheet) (T : Foil.Tags) (d : Nat) : Book :=
  keyed (List.range d) fun k => forms S (here S T k) (prev S T k) (decide (k = 0))

theorem loaded (l : k < d) (m : present S T k i) :
    (((book S T d).get k).getD .tip).get i =
      some (Rails.record S T k i,Bay.borders (page S T k i)) := by
  unfold book
  rw [key_read (List.mem_range.mpr l),Option.getD_some,forms,key_read m]
  simp only [inventory_eq]
  rfl

def forge (c : Contours.Frame Nat) (w : Plan) (f : Flux.Signal Nat) (A : List Nat)
    (q : Nat → Relay.Entry) : Relay.Entry :=
  let l := Weld.input f (task w (fun x => (q x).1))
  let D := shrink (paint c l)
  if A.isEmpty then (D,Promote.blank)
  else
    let E := Relay.network (Weld.issued f w.2.1) ((w.2.2.map Prod.fst).map q)
    (D,compact (supplement E A c))

theorem forge_eq (S T f B k i) (q : Nat → Relay.Entry) :
    forge (Bay.view (page S T k i)) (Rails.record S T k i) f (homes S T k i B) q =
      combine S T f B k i q := by
  simp only [forge,paint_eq,refs,supplement_eq,Promote.supplement,combine]
  split <;> rfl

def perform (S T f B) (D : Book) (Z : Overlay) (k i : Nat) :=
  match ((D.get k).getD .tip).get i with
  | none => Relay.null
  | some z => forge (Tape.frame (Bay.take z.2)) z.1 f (homes S T k i B)
      (Rails.read .tip Z (k-1))

theorem perform_eq (u : k < d) (m : present S T k i)
    (p : ∀ x ∈ children S T k i,
      Rails.read .tip Z (k-1) x = entry S T f B (k-1) x) :
    perform S T f B (book S T d) Z k i = entry S T f B k i := by
  rw [perform,loaded u m]
  change forge (Bay.view _) _ _ _ _ = _
  rw [forge_eq,entry_eq]
  exact combine_congr rfl rfl p

end Reach.Replay
