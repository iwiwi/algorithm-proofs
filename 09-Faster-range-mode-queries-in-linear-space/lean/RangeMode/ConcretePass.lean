module

public import RangeMode.ConcreteFilter

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def portion (A : List Nat) (d : Nat) (lo : Bool) (ys xs : List Nat) (i : Nat) :=
  ys ++ (xs.take i).filter (part A d lo)

theorem portion_step (A : List Nat) (d : Nat) (lo : Bool) (ys xs : List Nat)
    {i : Nat} (hi : i < xs.length) :
    portion A d lo ys xs (i+1) = grown A d lo (portion A d lo ys xs i) xs[i] := by
  simp only [portion,List.take_succ_eq_append_getElem hi,List.filter_append,grown]
  split <;> simp [*]

theorem pass_spec {A : List Nat} {r m : Tape} {d : Nat} {xs ys : List Nat}
    (h : Raw A m) (o : Order A d xs) (hx : Seg (baseIn A.length) xs m)
    (hn : r 0 = A.length) (hd : r 8 = d)
    (hk : r 9 = ys.length) (hy : Seg (baseOut A.length) ys m) (hl : ys.length ≤ A.length)
    (hp : 0 < A.length) (lo : Bool) :
    let full := ys ++ xs.filter (part A d lo)
    ∃ u v, Keep 9 r u ∧ Keep (baseOut A.length) m v ∧ u 9 = full.length ∧
      Seg (baseOut A.length) full v ∧
      Exec (cap A.length) (pass lo) r m u v (2+5*A.length) := by
  let out := portion A d lo ys xs
  let I := fun i a b =>
    Keep 9 r a ∧ Keep (baseOut A.length) m b ∧ a 10 = i ∧
    a 9 = (out i).length ∧ Seg (baseOut A.length) (out i) b
  have init : I 0 (put r 10 0) m := by
    refine ⟨(Keep.self _ _).edit _ _,Keep.self _ _,by simp [put],?_,?_⟩
    · simp [out,portion,put,hk]
    · simpa [out,portion]
  have step : ∀ i, 0 ≤ i → i < A.length → ∀ a b, I i a b →
      ∃ u v, I (i+1) u v ∧ Exec (cap A.length)
        (filterOne lo ;;ₘ set 10 (R 10 + K 1)) a b u v 4 := by
    intro i _ hi a b ha
    obtain ⟨ka,kb,ea,eb,sb⟩ := ha
    have hi' : i < xs.length := by rw [o.len]; exact hi
    have hb := h.keep kb (by unfold baseOut; omega)
    have hd' := hx.keep kb (by rw [o.len]; unfold baseIn baseOut; omega)
    have ht : (out i).length ≤ 2*A.length := by
      have hf := List.length_filter_le (part A d lo) (xs.take i)
      have ht' := List.length_take_le i xs
      unfold out portion
      rw [List.length_append]
      omega
    obtain ⟨u,v,ku,kv,hu,eu,sv,ep⟩ := filter_spec hb ((ka.eq 0).trans hn)
      ((ka.eq 8).trans hd) ea (hd' i hi') hi (o.bound (List.getElem_mem hi')) eb sb ht lo
    have he : out (i+1) = grown A d lo (out i) xs[i] := portion_step A d lo ys xs hi'
    refine ⟨put u 10 (i+1),v,⟨(ka.chain ku).edit 10 _,kb.chain kv (Nat.le_refl _),
      by simp [put],by rw [he]; exact eu,by rw [he]; exact sv⟩,ep.seq (assign ?_)⟩
    unfold cap; msimp <;> omega
  obtain ⟨u,v,⟨ku,kv,_,hu,sv⟩,ev⟩ := repeatTo (x := R 10) (y := R 0)
    I (Nat.zero_le A.length) (fun _ _ _ a b ha =>
      ⟨⟨trivial,ha.2.2.1⟩,⟨trivial,(ha.1.eq 0).trans hn⟩⟩) step init
  have he : out A.length = ys ++ xs.filter (part A d lo) := by
    unfold out portion
    rw [List.take_of_length_le (Nat.le_of_eq o.len)]
  rw [he] at hu sv
  refine ⟨u,v,ku,kv,hu,sv,(Exec.seq (assign (z := 0) ?_) ev).le (by omega)⟩
  unfold cap; msimp <;> omega

end RangeMode.Concrete
