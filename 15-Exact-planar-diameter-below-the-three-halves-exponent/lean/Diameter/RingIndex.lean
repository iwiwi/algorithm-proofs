module

public import Diameter.RingCodes

@[expose] public section

namespace Diameter.Padding

open Planar.QCircuit CycleRanks

variable {V D F : Type} {s : D → D} {a : D → F} {h n f k m : Nat}
  {A : Layout V D}

namespace Record

abbrev Allowed (C : Chart s a h) (k : Nat) := {z : Space D k // Good C.len (data C z)}

variable (C : Chart s a h)

def grid (h k : Nat) := h*((k+1)*2)

def index (I : Index D h) (k : Nat) : Index (Space D k) (grid h k) :=
  I.times ((Index.fin _).times Index.bool)

def relabel (cap : h ≤ 2^k) (t : Index (Allowed C k) m) : Index (Ring C.len) m :=
  t.change (fun r => ⟨entry C (pack r) cap (valid r),by rw [retrieve];exact valid _⟩)
    (fun z => ring (data C z.val) z.property)
    (by
      intro r
      dsimp only
      have q := retrieve C (pack r) cap (valid r)
      exact Subtype.ext (Coord.eq
        (congrArg Cell.x q)
        ((congrArg depth q).trans (pack_eq r).1)
        ((congrArg run q).trans (pack_eq r).2)))
    (by
      intro z
      apply Subtype.ext
      change entry C (pack (ring _ _)) cap _ = _
      rw [show ∀ (p : Cell F) (e : Good C.len p),
          entry C (pack (ring p e)) cap (valid _) = entry C p cap e by
        intro p e
        have eq := unpack p e
        exact (show ∀ q, q = p → ∀ w, entry C q cap w = entry C p cap e from
          by rintro _ rfl w; rfl) _ eq _]
      exact identify ..)

def build (I : Index D h) (cap : h ≤ 2^k) (room : grid h k ≤ 2^k) :
    Meter (Enumeration (Ring C.len)) :=
  let xs := Enumeration.filtered (index I k) (fun z => decide (Good C.len (data C z)))
    (P:=fun z => Good C.len (data C z)) (fun _ => decide_eq_true_iff) room
  ⟨⟨xs.out.n,relabel C cap xs.out.ix⟩,xs.work+5+30*grid h k⟩

theorem bound (I : Index D h) (cap : h ≤ 2^k) (room : grid h k ≤ 2^k) :
    (build C I cap room).out.n ≤ grid h k :=
  Nat.le_trans (Nat.le_of_eq (Enumeration.filtered_size (index I k)
    (fun z => decide (Good C.len (data C z))) (P:=fun z => Good C.len (data C z))
    (fun _ => decide_eq_true_iff) room)) ((index I k).bound _)

theorem bill (I : Index D h) (cap : h ≤ 2^k) (room : grid h k ≤ 2^k) :
    (build C I cap room).work ≤ Enumeration.fee (grid h k) k + 5 + 30*grid h k :=
  Nat.add_le_add_right (Nat.add_le_add_right (Enumeration.filtered_cost ..) _) _

end Record

namespace Boundary

variable (C : Chart A.next a h)

def equip (I : Index D h) (J : Index (Ring C.len) m) (d : D) :
    Meter (Bands D (Ring C.len) F) :=
  letI : Inhabited (Place C) := ⟨.inl d⟩
  let t := Enumeration.inverse (I.sum J) (move C)
  ⟨bands C t.out,t.work+30*(h+m)+7⟩

theorem equip_spec (S : A.Valid a) (ok : A.Loopless)
    (I : Index D h) (J : Index (Ring C.len) m) (d : D) (cap : h+m ≤ 2^k) :
    let z := equip C I J d
    z.out.Sound A ∧ z.work ≤ Enumeration.fee (h+m) k + 30*(h+m) + 7 := by
  letI : Inhabited (Place C) := ⟨.inl d⟩
  have t := Enumeration.inverse_spec (I.sum J) ((I.sum J).moves (one C)) cap
  exact ⟨sound C S ok t.1,Nat.add_le_add_right (Nat.add_le_add_right t.2 _) _⟩

end Boundary
end Diameter.Padding
