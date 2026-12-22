module

public import RangeMode.AgCleanup

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def prepFactor (C D : Nat) := C+D*(C*16385+2)+1+C*16385+1

theorem prepPrice {C D n t h u k w : Nat} (hn : 0<n) (ht : n≤t)
    (hh : h+1≤16385*n) (hu : u≤C*t)
    (hk : k≤u+D*(lastAddr C h w+2)+1) :
    lastAddr C h w+1≤prepFactor C D*n ∧ k≤prepFactor C D*t := by
  have he : lastAddr C h w≤C*16385*n := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.min_le_left ..) (Nat.mul_le_mul_left _ (by omega))
  have hs := Nat.mul_le_mul_left (C*16385) ht
  have hv := Nat.mul_le_mul_left D
    (show lastAddr C h w+2≤(C*16385+2)*t by rw [Nat.add_mul]; omega)
  rw [←Nat.mul_assoc D] at hv
  simp only [prepFactor,Nat.add_mul,Nat.one_mul]; omega

def Clean (build ask : Program) (C d : Nat) (time : Nat → Nat) (A : List Nat) : Prop :=
  let w := words 20 A.length
  ∃ j p, Finishes build w (startPre A) j p ∧ Valid w p ∧
    Within (C*A.length) build w (startPre A) j ∧ j≤C*time A.length ∧
    ReadyIndex ask A (p.reg 0) p.mem (d*parameter A.length)

theorem ProducesIndex.clear {build ask : Program} {C D d : Nat} {time : Nat → Nat}
    {A : List Nat} {b : Block} (ha : Admissible A)
    (hp : ProducesIndex build ask C d time A)
    (hc : 0<C) (hb : Tidies C D b) (ht : A.length≤time A.length) :
    Clean ((Block.embed build).seq b).program ask (prepFactor C D) d time A := by
  obtain ⟨j,p,hf,hv,hw,hj,hh,hr⟩ := hp
  have hs := valid_pre ha.1 ha.2
  have hu := cap_area hs hh hw
  have hl : 2<2^words 20 A.length := by
    have ht : 128*A.length<2^words 20 A.length := Concrete.cap_fits ha.1
    have := ha.1; omega
  let a : Tail C := ⟨_,_,_,hl,hv.1 0,readyTail hc hh hv hf hu⟩
  have hd := Finishes_embed (a:=a.arena) hf hu (fun _ _ _ hi => False.elim
    (Nat.not_lt_zero _ hi)) rfl
  obtain ⟨r,ha',he⟩ := hb a p.reg rfl hv
  have hg := hd.seq ha'
  obtain ⟨k,hk,hf',hw',_⟩ := hg.finish hs
  obtain ⟨hx,ht'⟩ := prepPrice (D:=D) (w:=words 20 A.length) ha.1 ht hr.1.limit hj hk
  refine ⟨k,_,hf',hg.valid hs,within_mono hw' hx,ht',?_⟩
  change ReadyIndex ask A (r 0) a.clear _
  rw [he]; exact hr

/-- One constructor and one query program. No free reinitialization
between preparation and the first call or between calls. -/
def DataStructure (time : Nat → Nat) : Prop :=
  ∃ (build ask : Program) (C c r : Nat), 0<C ∧ 0<c ∧ 0<r ∧
    ∀ A : List Nat, 0<A.length → (∀ x∈A, x<2^words 20 A.length) →
      let n := A.length
      let w := words 20 n
      let budget := c*parameter n
      ∃ t p, Finishes build w (startPre A) t p ∧ Valid w p ∧
        Within (C*n) build w (startPre A) t ∧ t≤C*time n ∧
        p.reg 0+1≤16385*n ∧ p.mem=retained p (p.reg 0) ∧
        budget^2*(n.log2+1)^4≤r*n*((n.log2+1).log2+1) ∧
        (∀ l z, l<z → z≤n → Answers ask (c+r) A p l z) ∧
        ∀ policy, Lawful n policy → ∀ k, Dialogue ask A (p.reg 0) budget policy k [] p.mem

theorem Uniform.full {time : Nat → Nat} (hp : Uniform time) (ht : ∀ n, 0<n → n≤time n) :
    DataStructure time := by
  obtain ⟨b,q,C,c,hC,hc,hh⟩ := hp
  obtain ⟨a,D,ha⟩ := cleanup hC
  obtain ⟨F,hF⟩ := param_rate
  let r := c^2*F+1
  refine ⟨((Block.embed b).seq a).program,q,prepFactor C D,c,r, Nat.succ_pos _,hc,
    Nat.succ_pos _,?_⟩
  intro A hn hx
  have hs : Admissible A := ⟨hn,hx⟩
  obtain ⟨t,p,hf,hv,hw,hj,hr⟩ := (hh A hs).clear hs hC ha (ht _ hn)
  have hm : p.mem=retained p (p.reg 0) := by
    funext i
    rw [retained]; split
    · rfl
    exact hr.1.pad _ (by omega)
  have hl : Rate r A.length (c*parameter A.length) :=
    rate_sub (Nat.le_refl _) (Nat.le_succ _) (rate_scale c (hF _ hn))
  refine ⟨t,p,hf,hv,hw,hj,hr.1.limit,hm,hl,?_,fun policy hy k => hr.play policy hy k []⟩
  have hi : ReadyIndex q A (p.reg 0) (retained p (p.reg 0)) (c*parameter A.length) := by
    rw [←hm]; exact hr
  exact fun _ _ h₁ h₂ => hi.answers (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    (rate_sub (Nat.le_refl _) (Nat.le_add_left ..) hl) h₁ h₂

/-- Exact online queries at the AG rate, with a uniform but exhaustive
linear-workspace preparation. -/
theorem end_to_end :
    DataStructure (fun n => (2^words 20 n)^(16384*n)*n^4) := by
  refine uniform_search.full ?_
  intro n hn
  exact Nat.le_trans (Nat.le_self_pow (by decide : 4≠0) _)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos (by decide))))

end RangeMode.AG
