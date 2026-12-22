module

public import RangeMode.AgEngineBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Sweep
open Dense (rank)

theorem rank_inj {d i j : Nat} {f : Nat → Int} (hi : i<d) (hj : j<d)
    (he : rank d f i=rank d f j) : i=j := by
  have hh := (Dense.rank_eq hi f).2
  rw [he,(Dense.rank_eq hj f).2] at hh
  exact hh.symm

theorem weight_complement (d : Nat) (S : Deep.Mask) :
    Deep.weight d S+Deep.weight d (fun k => !(S k))=d := by
  unfold Deep.weight
  rw [←total_add,show (fun i => bit (S i)+bit (!S i))=(fun _ => 1) from by
    funext i; cases S i <;> rfl,total_const,Nat.mul_one]

def belowCount (d : Nat) (f : Nat → Int) (u : Int) :=
  Deep.weight d (fun i => decide (f i<u))

theorem below_rank {d k : Nat} {f : Nat → Int} {u : Int} (hk : k<d) (hf : f k<u) :
    rank d f k<belowCount d f u := by
  let S := fun i => decide (f i<u)
  let z := rank d f k+1
  have good (i : Nat) (hi : i<d) (h : (!S i)=true) : z≤rank d f i := by
    have hu : ¬f i<u := by simpa [S] using h
    rcases Nat.lt_trichotomy (rank d f i) (rank d f k) with hl|he|ht
    · exact False.elim (hu (Int.lt_of_le_of_lt (Dense.rank_mono hi hk hl) hf))
    · exact False.elim (hu ((rank_inj hi hk he).symm ▸ hf))
    exact ht
  have hm : Deep.weight d (fun i => !(S i))≤d-z := by
    apply Deep.inject_count (fun i => rank d f i-z)
    · intro i hi h
      have := good i hi h; have := (Dense.rank_eq hi f).1; omega
    intro i hi j hj ha hb he
    exact rank_inj hi hj (f:=f) (by have := good i hi ha; have := good j hj hb; omega)
  have := weight_complement d S
  have hz : z≤d := (Dense.rank_eq hk f).1
  change z≤Deep.weight d S; omega

theorem threshold_count {d B : Nat} (hd : 0<d) (hb : 0<B) (f : Nat → Int) (u : Int) :
    threshold d B f u=(belowCount d f u-1)/B := by
  apply Nat.le_antisymm
  · let k := Directory.champion (mark d B f u) d
    have hk : k<d := (Directory.champion_spec hd _).1
    change mark d B f u k≤_
    rw [mark]; split
    · rename_i ht
      have := below_rank hk ht
      exact Nat.div_le_div_right (by omega : rank d f k≤belowCount d f u-1)
    exact Nat.zero_le _
  have hh : belowCount d f u≤(threshold d B f u+1)*B := by
    apply Deep.inject_count (rank d f)
    · intro i hi h
      exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_of_le (Sweep.pass hi (of_decide_eq_true h)))
    exact fun _ hi _ hj _ _ he => rank_inj hi hj he
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  change belowCount d f u-1<(threshold d B f u+1)*B
  have : 0<(threshold d B f u+1)*B := Nat.mul_pos (Nat.succ_pos _) hb
  omega

end RangeMode.AG
