module

public import RangeMode.MeetProject

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def codes (p : Shape) (i : Nat) := p.Z*(p.send i).size
def request (p : Shape) (s : Nat) (x : Vec) (i g c : Nat) :=
  pair (p.send i).size (p.image s x i (g*(p.shape i).n)) ((p.send i).code (p.seq s x i g c))

def receive (p : Shape) (i c u j : Nat) :=
  let a := Dense.rank (p.a i) (p.field i c) j
  u/(p.send i).size + ((p.send i).elem (u%(p.send i).size) a - a)

theorem seq_len (p : Shape) (s : Nat) (x : Vec) (i g c : Nat) :
    (p.seq s x i g c).length = (p.send i).a := by
  simp only [seq,List.length_map,List.length_range]; rfl

theorem req_lt {p : Shape} (s : Nat) (x : Vec) {i : Nat} (hi : i < p.depth) (g c : Nat) :
    p.request s x i g c < p.codes i :=
  pair_lt (image_lt s x (Nat.le_of_lt_succ hi) _)
    ((p.send i).code_lt (Nat.le_of_eq (p.seq_len ..)))

theorem receive_eq {p : Shape} (s : Nat) (x : Vec) {i j : Nat}
    (g c : Nat) (hj : j < p.a i) :
    p.receive i c (p.request s x i g c) j = p.image s x i (p.atSlot i g c j) := by
  have hv := (p.send i).code_lt (Nat.le_of_eq (p.seq_len s x i g c))
  obtain ⟨hu,hh⟩ := Dense.rank_eq hj (p.field i c)
  have hl : Dense.rank (p.a i) (p.field i c) j < (p.seq s x i g c).length := by
    rw [p.seq_len]; exact hu
  have h := ordered (p := p) (s := s) (x := x) (i := i)
    (Nat.le_add_right (g*(p.shape i).n) ((p.shape i).elem c j))
  simp only [receive,request,pair_fst hv,pair_snd hv,
    (p.send i).read_at (Nat.le_of_eq (p.seq_len s x i g c)) (p.seq_range s x i g c) hl]
  simp only [seq,List.getElem_map,List.getElem_range,offset,ix,hh,atSlot]
  omega

/-- The second table is independent of the first list, even for
descriptor codes that do not encode increasing positions. -/
def reply (p : Shape) (f : Vec) (i c u : Nat) :=
  encode 2 (p.a i) fun j =>
    if j < (p.shape i).len c then f (p.receive i c u j)%2 else 0

theorem reply_eq (p : Shape) (s : Nat) (x f : Vec) (i g c : Nat) (hc : c < (p.shape i).size) :
    p.reply f i c (p.request s x i g c) = (p.stage i).reply (fun k =>
      f (p.image s x i k)) g c := by
  unfold reply Sift.Pass.reply
  change encode 2 (p.a i) _ = encode 2 (p.a i) _
  congr 1
  funext j
  change (if j < (p.shape i).len c then _ else _) =
    if j < (p.shape i).len c then _ else _
  split
  · rename_i hj
    by_cases h : j < p.a i
    · rw [receive_eq s x g c h]; rfl
    exact False.elim (h (Nat.lt_of_lt_of_le hj ((p.shape i).len_le hc)))
  rfl

end Shape

end RangeMode.Meet
