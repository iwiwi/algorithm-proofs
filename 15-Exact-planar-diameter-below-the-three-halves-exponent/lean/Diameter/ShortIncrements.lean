module

public import Diameter.GapBins

@[expose] public section

/-!
# Prices on short gaps and the number of occupied bins
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Planar.Credit Names

variable {X Y F U : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k W M : Nat} {o : Origin G} {r : Gallery u face n}
  {p : u.p.F} {H : X → Nat} (l : Panel r o p k) (c : Cuts l.sites.b m)

theorem smooth {T s : Nat} (S : G.Sphere face n h f) (grade : Graded o W H)
    (faith : o.Exact) (big : Cuts.Aligned l.place T c) (tl : 0 < T) (y : U → r.V p) (i : Fin m) (x : U) :
    Window.Smooth (row c (l.rows y) i) (6*M*T*W) (c.gaps i l.place M s).out.short x := by
  let gaps := (c.gaps i l.place M s).out.short
  let g := c.distance i l.place
  have len : total g gaps ≤ T := by
    have z := Cuts.long_span c i l.place (c.lastIndex i) (by have := c.endIndex i;omega)
    have v := Cuts.nearby big tl (c.col_mem i 0) (c.col_mem i (c.lastIndex i))
    have h : total g (List.range (c.lastIndex i)) ≤ T := by
      unfold Cuts.atRank at z
      unfold g
      omega
    apply Nat.le_trans _ h
    have thin (xs : List Nat) (p : Nat → Bool) : total g (xs.filter p) ≤ total g xs := by
      induction xs with
      | nil => simp [total]
      | cons a xs ih =>
        rw [List.filter_cons,total]
        split
        · rw [total];omega
        omega
    exact thin _ _
  have bound := Nat.mul_le_mul_left (6*M*W) len
  rw [Nat.mul_right_comm (6*M) W T,←total_scale] at bound
  apply Nat.le_trans _ bound
  apply total_le
  intro j hj
  obtain ⟨b,d⟩ := (Cuts.short_mem _).mp hj
  have b₁ := c.endIndex i
  have le : (c.col i j).val ≤ (c.col i (j+1)).val := by
    rw [Cuts.col_num _ _ (by omega),Cuts.col_num _ _ (by omega)]
    omega
  have e := l.place.mono le
  obtain ⟨⟨_,u₀,h₀⟩,⟨_,u₁,h₁⟩⟩ := (l.sameGap S grade faith (c.col i j) (c.col i (j+1))
    (w:=g j) (Nat.le_refl _) (by omega)).1
  let z t := l.shortest (l.sites.ix.val (c.col i t)) (y x)
  have a := (z j).2 _ (u₀.append (z (j+1)).1)
  have b := (z (j+1)).2 _ (u₁.append (z j).1)
  have grow := Nat.mul_le_mul_right W (Nat.mul_le_mul_right (g j) (Nat.mul_le_mul_left 6 d))
  rw [Nat.mul_right_comm (6*M) W (g j)]
  change 6*g j*g j*W ≤ 6*M*g j*W at grow
  unfold Window.delta row rows dist
  omega

end Diameter.Opening.Panel

namespace Diameter.Window

open Planar.QCircuit Planar.Credit Names Meter

/-- Summing two monotone bin numbers preserves order and bounds their
range by a sum. Along a chain no positive step can be canceled. -/
def binCount (C J H F : Nat) := 2*C/J + 2*H/F + 1

variable {X : Type}

def codes (s : Sheet X) (C J H F : Nat) (short near : List Nat) : Meter (Array Nat) :=
  tabulate s.count fun i =>
    ⟨bin s.rep C J short i + bin s.rep H F near i,18+16*short.length+16*near.length⟩

def seat (s : Sheet X) (C J H F : Nat) (a : Array Nat) (x : X) :
    Fin (binCount C J H F) :=
  Fan.point (Nat.succ_pos _) (read a (s.code x).tag).out

variable {v : X → Nat → Int} {s : Sheet X} {m C J H F : Nat}
  {short near : List Nat}

theorem codes_work (s : Sheet X) (C J H F : Nat) (short near : List Nat) :
    (codes s C J H F short near).work ≤ 1+(18+16*short.length+16*near.length+3)*s.count :=
  tabulate_work (fun _ _ => Nat.le_refl _)

theorem bin_eq (l : s.Right m v) (C J : Nat)
    (endp : ∀ i ∈ short, i+1 < m) (x : X) :
    bin s.rep C J short (s.code x).tag = bin v C J short x := by
  have eq : mass s.rep C short (s.code x).tag = mass v C short x := by
    apply total_congr
    intro i h
    have u := endp i h
    have g : delta s.rep (s.code x).tag i = delta v x i := by
      rw [delta,delta,Sheet.rep,Sheet.rep,l.eq _ _ u,l.eq _ _ (by omega)]
      unfold Names.delta;omega
    rw [g]
  rw [bin,bin,eq]

theorem seat_eq (l : s.Right m v) (C J H F : Nat)
    (endp : ∀ i ∈ short, i+1 < m) (sub : near ⊆ short) (x : X) :
    (seat s C J H F (codes s C J H F short near).out x).val =
      bin v C J short x + bin v H F near x := by
  have bound : bin v C J short x + bin v H F near x < binCount C J H F :=
    Nat.lt_succ_of_le (Nat.add_le_add (bin_le ..) (bin_le ..))
  rw [seat,codes,tabulate_read (l.mem x)]
  dsimp only
  rw [bin_eq l _ _ endp,bin_eq l _ _ (fun i h => endp i (sub h))]
  exact Fan.point_ok _ _ bound

end Diameter.Window
