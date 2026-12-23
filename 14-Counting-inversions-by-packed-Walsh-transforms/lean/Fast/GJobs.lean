module

public import Fast.GCall

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def unitTime (n : ℕ) := 3200*(scale n).N + Vec.budget (scale n)
def bill (p : Code) := Shift.extra p * Arith.factorOf p
def charge (n : ℕ) (p : Code) := bill p * unitTime n

theorem covered (n : ℕ) : n+1 ≤ unitTime n := by
  have := Inv.Scale.nlt n
  unfold unitTime
  omega

theorem expansion (p : Code) (n : ℕ) :
    Vec.expanded (scale n) p (unitTime n) ≤ charge n p := by
  rw [charge,bill,Nat.mul_assoc]
  exact Vec.expansion p _ (Nat.le_add_right _ _)

def Bounded (n : ℕ) (x : Tape) := ∀ i, i < n → x i < 2^(scale n).w

def Rank (n : ℕ) (x g : Tape) :=
  Listing n g ∧ ∀ i j, i < j → j < n → (g j < g i ↔ x j < x i)

variable {n r i j : ℕ} {x g : Tape} {v m : Heap}

theorem Bounded.all (h : Bounded n x) : ∀ y ∈ indices n x, y < 2^(scale n).w := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact h i (List.mem_range.mp hi)

theorem restrict_rank {p : Code} {t : ℕ} (hr : Run (scale n).w (scale n).s p (init n)
    (start (indices n x)) m t) (ht : t ≤ unitTime n) :
    ∃ v, Run (width n) (localSize n) (Shift.restricted p)
      (init n) (start (indices n x)) v (charge n p) ∧
      ∀ i, i < n → v 0 i = m 0 i := by
  let a := scale n
  have e : a=scale (indices n x).length := by rw [indices_length]
  obtain ⟨u,hu,su⟩ := Arith.prepare_run e
  rw [indices_length] at hu
  obtain ⟨w,hw,sw⟩ := Arith.simulate (hr.more ht) (Nat.lt_succ_self _) su
  have h1 : Run (Arith.wide a) (Arith.cells a) (Arith.compile p)
      (init n) (start (indices n x)) w (3500*a.N+(Arith.weight p+1)*unitTime n+1) := hu.seq hw
  obtain ⟨z,hz,sz⟩ := Shift.startup_run e
  rw [indices_length] at hz
  obtain ⟨y,hy,sy⟩ := Shift.simulate h1 (Nat.lt_succ_self _) sz
  refine ⟨y,(hz.seq hy).more (expansion p n),?_⟩
  intro i hi
  have hc := key_cell (hi.le.trans (Inv.Scale.nlt n).le)
  have h' : i < Arith.cells a := by unfold Arith.cells; unfold a; omega
  have h := sy.data 0 i h'
  have h0 := sw.data 0 i hc
  simp +decide [Arith.reserve] at h h0
  exact h.trans h0

theorem rank_job (h : Bounded n x) :
    ∃ v, Run (width n) (localSize n) (Shift.restricted ranking)
      (init n) (start (indices n x)) v (charge n ranking) ∧ Rank n x (v 0) := by
  have e : scale n=scale (indices n x).length := by rw [indices_length]
  obtain ⟨m,ys,hm,sm,hl,hp,_,he⟩ := ranking_run e h.all
  rw [indices_length] at hm hl he
  obtain ⟨v,hv,ev⟩ := restrict_rank hm (by unfold unitTime; omega)
  have rng (i : ℕ) (hi : i < n) : v 0 i < n := by
    rw [ev _ hi,sm]
    have hi' : i < ys.length := by omega
    have hy := hp.mem_iff.mp (List.getElem_mem hi')
    simp [start,List.getElem?_eq_getElem hi',← hl,List.mem_range.mp hy]
  have pair (i j : ℕ) (hij : i < j) (hj : j < n) : v 0 i ≠ v 0 j := by
    have nd := hp.nodup_iff.mpr List.nodup_range
    have hj' : j < ys.length := by omega
    have hi' := hij.trans hj'
    rw [ev _ (hij.trans hj),ev _ hj,sm]
    simp only [start,ite_true,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',
      Option.getD_some]
    exact fun he' => hij.ne (nd.eq_of_getElem_eq hi' hj' he')
  refine ⟨v,hv,⟨rng,?_⟩,?_⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (pair i j l hj eq)
    · exact l
    exact False.elim (pair j i l hi eq.symm)
  intro i j hij hj
  rw [ev _ hj,ev _ (hij.trans hj),sm]
  simpa only [start,ite_true,index_get hj,index_get (hij.trans hj)] using he i j hij hj


def above (x : Tape) (j : ℕ) := total j (fun i => if x j < x i then 1 else 0)

theorem above_le (x : Tape) (j : ℕ) : above x j ≤ j :=
  (total_mono (g:=fun _ => 1) (by intros; split <;> omega)).trans (by rw [total_const,mul_one])

theorem vector_job (h : Bounded n x) :
    ∃ v, Run (width n) (localSize n) (Shift.restricted Vec.onWords)
      (init n) (start (indices n x)) v (charge n Vec.onWords) ∧
      ∀ i, i < n → v 9 i = above x i := by
  have e : scale n=scale (indices n x).length := by rw [indices_length]
  obtain ⟨m,hm,rm⟩ := Vec.onWords_run e h.all
  obtain ⟨v,hv,rv⟩ := Vec.restrict e hm rm
  rw [indices_length] at hv
  refine ⟨v,hv.more (expansion _ _),?_⟩
  intro i hi
  have hi' : i < (indices n x).length := by simpa
  rw [rv.entries _ hi',Vec.atScale_one _ _ hi'.le]
  apply total_congr
  intro j hj
  simp [Vec.value,index_get hi,index_get (hj.trans hi)]

end Fast.Geo
