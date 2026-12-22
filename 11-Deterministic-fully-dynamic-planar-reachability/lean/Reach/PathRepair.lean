module
public import Reach.TileRecord

@[expose] public section

/-! Uniqueness of the bottom-up repairs from a bounded collection of old records. This also gives the answer at the root. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def wanted (L : List (Key n)) (o : Op n) (i : Address) :=
  affected L o i ∨ ∃ j b, affected L o j ∧ i = j++[b]

def sameRoutes (L K : List (Key n)) (o : Op n) :=
  ∀ e ∈ route o, locate L e = locate K e

def observed (L K : List (Key n)) (H : List (Op n)) (o : Op n) :=
  ∀ i, i.length ≤ tall n → wanted L o i → node L H i = node K H i

variable {i : Address}

theorem sameRoutes.affected_iff (q : sameRoutes L K o) : affected L o i ↔ affected K o i := by
  constructor
  · rintro ⟨e,m,h⟩; exact ⟨e,m,q _ m ▸ h⟩
  rintro ⟨e,m,h⟩; exact ⟨e,m,(q _ m).symm ▸ h⟩

theorem repair_eq (s : sequence G L) (t : sequence D K) (a : sameRoutes L K o)
    (w : observed L K H o) {i : Address} (l : i.length ≤ tall n) (m : wanted L o i) :
    node L (o::H) i = node K (o::H) i := by
  have k := w _ l m
  by_cases q : affected L o i
  · by_cases e : i.length=tall n
    · exact leaf_eq e k _
    apply inner_eq k
    intro b
    exact repair_eq s t a w (by simp; omega) (.inr ⟨i,b,q,rfl⟩)
  rw [node_fixed s q l,node_fixed t (fun h => q (a.affected_iff.mpr h)) l,k]
termination_by tall n - i.length
decreasing_by simp; omega

theorem root_path (s : sequence G L) (H : List (Op n)) (o : Op n) :
    Path (after (current G H) o) o.a o.b ↔
    Path (add (node L (o::H) []).2.2 (signature (extra (o::H)) (named (o::H)))) o.a o.b := by
  rw [←current_cons]
  exact top_answer s (named_next.mpr (.inl (.inl rfl))) (named_next.mpr (.inl (.inr rfl)))

theorem same_answer (s : sequence G L) (t : sequence D K) (a : sameRoutes L K o)
    (w : observed L K H o) (q : o.kind = .ask) :
    Path (current G H) o.a o.b ↔ Path (current D H) o.a o.b := by
  have z := root_path s H o
  have u := root_path t H o
  have y := repair_eq s t a w (Nat.zero_le _) (.inl (affected_root L o))
  rw [y,after,q] at z
  rw [after,q] at u
  exact z.trans u.symm

theorem all_read (h : ∀ i, i.length ≤ tall n → node L H i = node K H i)
    {i : Address} (l : i.length ≤ tall n) : (tile L i).body = (tile K i).body := by
  by_cases e : i.length = tall n
  · rw [←node_body (H:=H) e,h _ l,node_body e]
  have q (b) := all_read h (i:=i++[b]) (by simp; omega)
  have a := q false
  have c := q true
  simp only [tile,Tile.descend,Tile.next] at a c
  exact (Tile.halves (tile L i)).symm.trans
    ((show (tile L i).left ++ (tile L i).right = (tile K i).left ++ (tile K i).right from by
      unfold tile; rw [a,c]).trans (Tile.halves _))
termination_by tall n - i.length
decreasing_by simp; omega

theorem recover (h : ∀ i, i.length ≤ tall n → node L H i = node K H i) : L=K :=
  all_read h (i:=[]) (Nat.zero_le _)

end Reach.Snapshot
