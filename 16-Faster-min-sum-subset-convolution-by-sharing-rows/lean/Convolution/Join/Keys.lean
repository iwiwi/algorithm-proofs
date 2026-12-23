module

public import Convolution.Join.Buckets

@[expose] public section
set_option autoImplicit false

/-!
One right entry per right suffix, reused for all its left mates. The
ticket fields are a prefix slot, the right suffix, the orientation flag
and the complementary residue.
-/

namespace MSSC.Probe

def sides (j : Probe) (D : Mask) : Sides :=
  (cross (shortlist D j.i j.j) (chosen j.d j.k j.l),cross (allRight D) (cube j.d))

def leftHash (j : Probe) (p u : Pair) :=
  res j.modulus (j.Z (p.2 ++ cup u.1 u.2) - j.e - j.X (p.1++u.1))

def rightHash (j : Probe) (p : Pair) (v : Mask) :=
  res j.modulus (j.Y (p.2++v))

def request (j : Probe) (D : Mask) (a : Request) : Ticket :=
  (slotL D a.1,a.2.2,true,j.leftHash a.1 a.2)
def offer (j : Probe) (D : Mask) (b : Offer) : Ticket :=
  (slotR D b.1,b.2,broad j.j b.1,j.rightHash b.1 b.2)

def reports (j : Probe) (D : Mask) := joined (j.sides D) (j.request D) (j.offer D)

def passes (j : Probe) (D : Mask) (u a : Pair) :=
  j.matchesAt [] a (flip D a) (cup u.1 u.2) u

instance (j : Probe) (D : Mask) (u a : Pair) :
    Decidable (j.passes D u a) := by unfold passes; infer_instance

def hits (j : Probe) (D : Mask) (u : Pair) :=
  mass (rows D.length) (fun a => if keepLeft j.i j.j (imageL D a) && broad j.j a then hit (j.passes D u a) else 0)
def matchesCost (j : Probe) (D : Mask) := mass (chosen j.d j.k j.l) (j.hits D)

def linked (D : Mask) (p u : Pair) : Link := ((imageL D p,u),imageR D p,u.2)

theorem separated (j : Probe) (D : Mask) (p u : Pair) :
    j.rightHash (imageR D p) u.2 = j.leftHash (imageL D p) u ↔ j.passes D u p := by
  rw [rightHash,leftHash,res_eq j.pos,passes,matchesAt,score]
  have hz (v : Mask) : phase [] v = 0 := rfl
  simp only [imageL,imageR,receiverUnion,flip_snd,hz,Int.add_zero,Int.sub_zero]
  rw [show ∀ (x y z e : Int), y-(z-e-x)=x+y-z+e by intros; omega]

variable {j : Probe} {D : Mask} {u : Pair}

theorem suffix_lookup (hu : u ∈ chosen j.d j.k j.l) (D : Mask) (f : Link → Int) (a b : Pair) :
    total (cube j.d) (fun v => if j.offer D (b,v) = j.request D (a,u) then
        f ((a,u),b,v) else 0) =
      if slotL D a = slotR D b then
        (if broad j.j b ∧ j.rightHash b u.2 = j.leftHash a u then f ((a,u),b,u.2) else 0) else 0 := by
  have hv := mem_cube.mpr (row_lengths (parts_row (chosen_parts hu))).2
  rw [total_single (nodup_cube j.d) hv]
  · by_cases h : slotL D a = slotR D b
    · simp [offer,request,h]
    · simp [offer,request,h,Ne.symm h]
  · intro v _ ne
    simp [offer,request,ne]

theorem prefix_lookup (hu : u ∈ chosen j.d j.k j.l) (D : Mask) (f : Link → Int) :
    total (shortlist D j.i j.j) (fun a => total (allRight D) fun b =>
      total (cube j.d) fun v => if j.offer D (b,v) = j.request D (a,u) then
        f ((a,u),b,v) else 0) =
    total (rows D.length) (fun p =>
      if keepLeft j.i j.j (imageL D p) && broad j.j p then
        (if j.passes D u p then f (linked D p u) else 0) else 0) := by
  simp only [suffix_lookup hu,shortlist,total_filter]
  let g (a b : Pair) := if keepLeft j.i j.j a then
      (if broad j.j b ∧ j.rightHash b u.2 = j.leftHash a u then f ((a,u),b,u.2) else 0) else 0
  apply Eq.trans _ ((paired_sum D g).trans ?_)
  · apply total_congr
    intro a _
    by_cases he : keepLeft j.i j.j a
    · simp [g,he]
    · simp [g,he]
  · apply total_congr
    intro p _
    by_cases h : broad j.j p <;>
      simp [g,linked,separated,show broad j.j (imageR D p) = broad j.j p from rfl,h]

theorem report_sum (j : Probe) (D : Mask) (f : Link → Int) :
    total (j.reports D) f =
    total (chosen j.d j.k j.l) (fun u => total (rows D.length) (fun p =>
      if keepLeft j.i j.j (imageL D p) && broad j.j p then
        (if j.passes D u p then f (linked D p u) else 0) else 0)) := by
  rw [reports,joined_eq,total_filter,pairs,sides]
  simp only [total_cross,decide_eq_true_eq]
  rw [total_swap]
  exact total_congr fun _ hu => prefix_lookup hu D f

theorem report_count (j : Probe) (D : Mask) :
    (j.reports D).length ≤ j.matchesCost D := by
  suffices he : ((j.reports D).length : Int)*1 ≤ (j.matchesCost D : Int) by omega
  rw [← total_const,report_sum,matchesCost,mass_as_total]
  apply total_le
  intro u _
  rw [hits,mass_as_total]
  apply total_le
  intro p _
  by_cases e : (keepLeft j.i j.j (imageL D p) && broad j.j p) = true <;> by_cases h : j.passes D u p <;> simp [h,e]

theorem hits_le (j : Probe) (D : Mask) (u : Pair) :
    j.hits D u ≤ 3^D.length := by
  apply Nat.le_trans (mass_bound (b := 1) ?_) (by simp)
  intro p _
  split <;> simp [hit] <;> split <;> simp

end MSSC.Probe
