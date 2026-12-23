module

public import Diameter.StrongGroups

@[expose] public section

/-!
# Charging both depth first passes
-/

namespace Diameter.Strong

open Planar.QCircuit Planar.Credit

variable {V : Type} {n k : Nat} {I : Index V n} {a : V → List V}
  {s t u : Marks} {xs ys zs : List V} {x y : V} {j : Nat}

variable {b : V → List V}

def sweep (I : Index V n) (b : V → List V) (f : Nat) :
    List V → Marks → Nat → Meter (Marks × Nat)
  | [], s, j => ⟨(s,j),1⟩
  | x::xs, s, j =>
    let v := s.key (I.key x).val
    if v.out.isSome then (sweep I b f xs s j).add (v.work+3)
    else
      let d := forest I b j f [x] s
      (sweep I b f xs d.out.1 (j+1)).add (v.work+d.work+5)

def per (k : Nat) := unitFee k + k+8

theorem Good.tail (h : Good a (x::xs)) (fresh : x ∉ xs) : Good a xs := by
  intro P y f sub t
  exact h P y (.later (fun m => fresh (sub _ m)) f)
    (fun z m => List.mem_cons_of_mem _ (sub _ m)) t

def Full (I : Index V n) (s : Marks) := ∀ x, color I s x ≠ none

theorem sweep_spec (cap : n ≤ 2^k) (e : Transpose a b)
    (l : Labeled I a s j) (good : Good a xs) (nd : xs.Nodup)
    (sub : ∀ y, color I s y = none → y ∈ xs) {f : Nat} (fit : 1 + remaining I b s < f) :
    let r := sweep I b f xs s j
    Labeled I a r.out.1 r.out.2 ∧ Full I r.out.1 ∧
      r.work ≤ 1+per k * xs.length + unitFee k * remaining I b s := by
  induction xs generalizing s j with
  | nil =>
    refine ⟨l,fun z h => ?_,?_⟩
    · exact List.not_mem_nil (sub z h)
    simp [sweep]
  | cons x xs ih =>
    have read := s.key_cost (Nat.lt_of_lt_of_le (I.key x).isLt cap)
    obtain ⟨fr,nd⟩ := List.nodup_cons.mp nd
    have tail := good.tail fr
    have rest (u : Marks) (old : ∀ y, color I u y = none → color I s y = none)
        (fresh : color I u x ≠ none) (y) (q : color I u y = none) : y ∈ xs :=
      (List.mem_cons.mp (sub y (old y q))).resolve_left (fun eq => fresh (eq ▸ q))
    rw [sweep,List.length_cons,Nat.mul_succ]
    dsimp only
    split
    · rename_i p
      have c : color I s x ≠ none := Option.isSome_iff_ne_none.mp p
      obtain ⟨fine,full,fee⟩ := ih l tail nd (rest s (fun _ h => h) c) fit
      refine ⟨fine,full,?_⟩
      rw [Meter.add_work]
      unfold per at *
      omega
    rename_i p
    have c : color I s x = none := by simpa [color] using p
    obtain ⟨trace,drop,w⟩ := forest_spec (I:=I) (a:=b) cap j (f:=f) s [x] fit
    have ok := extend e l c trace good sub
    have cov := rest _ (fun v t => Classical.byContradiction fun h => trace.keep h t)
      (trace.covered (List.mem_singleton_self x))
    obtain ⟨fine,full,fee⟩ := ih ok tail nd cov (by omega)
    refine ⟨fine,full,?_⟩
    rw [Meter.add_work]
    rw [Nat.mul_add,List.length_singleton,Nat.mul_one] at w
    unfold per at *
    omega

def two (I : Index V n) (a b : V → List V) (m : Nat) :=
  let r := forest I a 0 (n+n+m+1) I.list .empty
  (sweep I b (n+m+2) r.out.2 .empty 0).add (r.work+4)

def twoFee (n m k : Nat) :=
  1+unitFee k*(n+n+m)+4+(1+per k*n+unitFee k*(n+m))

theorem blank (I : Index V n) (a : V → List V) :
    remaining I a .empty = total (fun x => (a x).length) I.list + n := by
  simp [remaining,Index.mass,color,Trie.key_empty,show (default : Option Nat) = none from rfl,total_add,total_const,I.length]

theorem two_spec (cap : n ≤ 2^k) (e : Transpose a b) {m : Nat}
    (sa : total (fun x => (a x).length) I.list ≤ m)
    (sb : total (fun x => (b x).length) I.list ≤ m) :
    let r := two I a b m
    Labeled I a r.out.1 r.out.2 ∧ Full I r.out.1 ∧ r.work ≤ twoFee n m k := by
  have h : I.list.length + remaining I a .empty ≤ n+n+m := by rw [blank,I.length];omega
  obtain ⟨r,_,w⟩ := forest_spec cap 0 _ _ (Nat.lt_succ_of_le h)
  have sub (v) (_ : color I .empty v = none) :
      v ∈ (forest I a 0 (n+n+m+1) I.list .empty).out.2 :=
    Classical.byContradiction fun q => r.covered (I.all v) ((r.old q).trans (Trie.key_empty _))
  have ub : remaining I b .empty ≤ n+m := by rw [blank];omega
  obtain ⟨ok,full,c⟩ := sweep_spec cap e (initial I a) r.order r.unique sub
    (f:=n+m+2) (by omega)
  refine ⟨ok,full,Nat.add_le_add (Nat.add_le_add_right ?_ _)
    (Nat.le_trans c (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
      (Nat.mul_le_mul_left _ ub)))⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans w
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))
  · exact Nat.le_trans (r.unique.length_le_of_subset (fun _ _ => I.all _)) (Nat.le_of_eq I.length)

end Diameter.Strong
