module
public import Planar.SCertify
public import Planar.QRefill

@[expose] public section

namespace Planar.SCPU.Dict
open Cell QCircuit Credit QQuota
open scoped Classical

variable {A : Type} (d : Dict A) (f : A → Nat) (p : A → Prop) (H : Nat) (x : A)

theorem order : d.index.list = d.xs := by
  exact List.ofFn_getElem

noncomputable def bin (k : Nat) := d.index.select (fun x => f x = k)

theorem in_bin : x ∈ d.bin f (f x) := (d.index.mem _ _).mpr rfl

theorem have_bin : ∃ y ∈ d.xs, f y = f x := ⟨x,d.full _,rfl⟩

noncomputable def delegate := Choice.first (fun y => f y = f x) (d.have_bin f x)

theorem rep_eq : f (d.delegate f x) = f x := (Choice.selected _ (d.have_bin f x)).2

theorem common {x y : A} (h : f x = f y) : d.delegate f x = d.delegate f y := by
  unfold delegate
  simp only [h]

noncomputable def samples := d.xs.filter (fun x => decide (d.delegate f x = x))

theorem member : d.delegate f x ∈ d.samples f :=
  List.mem_filter.mpr ⟨d.full _,decide_eq_true (d.common f (d.rep_eq f x))⟩

theorem distinct : (d.samples f).Nodup := d.uniq.filter _

theorem unique : ((d.samples f).map f).Nodup := by
  apply QOrder.nodup_image (d.distinct f)
  intro x a y b h
  exact (of_decide_eq_true (List.mem_filter.mp a).2).symm.trans
    ((d.common f h).trans (of_decide_eq_true (List.mem_filter.mp b).2))

theorem samples_le : (d.samples f).length ≤ d.size := List.length_filter_le ..

noncomputable def load (x : A) := mass d.index f (f x)
theorem bin_length : (d.bin f (f x)).length = d.load f x := d.index.len _
theorem load_le : d.load f x ≤ d.size := by
  rw [←bin_length,bin,Index.select]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq d.index.length)

theorem total_load : total (d.load f) (d.samples f) = d.size := by
  have e := d.index.bins_mass _ (d.unique f) (fun _ => True) f
    (fun y _ => List.mem_map.mpr ⟨d.delegate f y,d.member f y,d.rep_eq f y⟩)
  simp only [total_map,true_and,d.index.everything] at e
  exact e

noncomputable def large := (d.samples f).filter (fun x => @decide (H < d.load f x) (Classical.propDecidable _))

theorem large_iff : x ∈ d.large f H ↔ x ∈ d.samples f ∧ H < d.load f x :=
  by simp [large]

theorem present_large (h : H < d.load f x) : d.delegate f x ∈ d.large f H := by
  apply (d.large_iff ..).mpr
  exact ⟨d.member f x,by rwa [load,d.rep_eq f x]⟩

theorem large_bound : H*(d.large f H).length ≤ d.size := by
  rw [←total_const,large,total_filter,←d.total_load f]
  apply total_le
  intro y _
  split <;> omega

theorem slice (k : Nat) : (d.bin f k).filter (fun y => decide (p y)) =
    d.index.select (fun y => p y ∧ f y = k) := by
  unfold bin Index.select
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp

noncomputable def grouped :=
  gather (fun x => nat (d.key x)) f d.xs

theorem retrieve (k : Nat) : Trie.get (d.grouped f) k =
    seq (fun x => nat (d.key x)) (d.bin f k) := by
  rw [grouped,get_gather,bin,Index.select,d.order]
  apply congrArg _ (List.filter_congr ?_)
  intro y _;exact Bool.eq_iff_iff.mpr (by simp)

theorem top : (Trie.get (d.grouped f) (f x)).head = nat (d.key (d.delegate f x)) := by
  rw [d.retrieve,bin,Index.select,d.order]
  exact Choice.header (fun y => f y = f x) (d.have_bin f x) (fun y => nat (d.key y))

noncomputable def box (x : A) := pair (nat (d.load f x))
  (sparse d.key (fun _ => bit true) ((list d.index f p (f x)).take H))
noncomputable def bins := sparse d.key (d.box f p H) (d.samples f)
noncomputable def division := pair (d.grouped f) (d.bins f p H)

theorem read_bin :
    Trie.get (d.bins f p H) (d.key (d.delegate f x)) = d.box f p H x := by
  rw [bins,sparse.entry d.inj (d.member f x)]
  unfold box load
  rw [d.rep_eq f x]

theorem test_bin :
    Trie.get (d.box f p H x).tail (d.key x) = bit (decide (fill d.index f p H x)) := by
  rw [box,tl,sparse.read d.inj]
  by_cases m : fill d.index f p H x
  · exact (ite_eq_left m).trans (by rw [decide_eq_true m])
  · exact (ite_eq_right m).trans (by rw [decide_eq_false m];rfl)

noncomputable def allot := pair (d.division f p H)
  (seq (fun x => nat (d.key x)) (d.large f H))

end Planar.SCPU.Dict
