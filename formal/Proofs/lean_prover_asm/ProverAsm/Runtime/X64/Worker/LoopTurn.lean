module

public import ProverAsm.Runtime.X64.Worker.Loop
public meta import ProverAsm.Runtime.X64.Worker.LoopWalks
import all Kraken.X64.Semantics

/-!
# One turn of the wait loop

`loop_turn`: from each cut the worker reaches a cut, its call of `drain`, or a stop entry; `drain_back`: from `drain`'s
return it goes on. See `Loop`.
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code jumpTargets)
open ProverAsm.Runtime.Worker.Main (ult64 or_eval mul64)

set_option Elab.async false

sym_walk w51 := run code jumpTargets stops 52 (st 51)
sym_walk w63 := run code jumpTargets stops 64 (st 63)
sym_walk w76 := run code jumpTargets stops 77 (st 76)
sym_walk w103 := run code jumpTargets stops 104 (st 103)
sym_walk w191 := run code jumpTargets stops 192 (st 191)
sym_walk w195 := run code jumpTargets stops 196 (st 195)
sym_walk w207 := run code jumpTargets stops 208 (st 207)

@[expose] public section

/-- **The place of the loop**: the setting, the code at `k`, the frame of the body entered at `m0`, the pool's array of
`nT` workers at `arr`, the worker's number `num` below it, its byte `parked` at `pk`; the runtime's `budget` of stack
for a library
call. -/
structure Ctx [Host] (rt : Runtime) (Pk : PthreadKeys) (H : Hand Nat) (I : OneThread Nat → OneThread Nat → Prop)
    (M0 M : BitVec 64 → Prop) (d1 : DataMem) (m0 : MachineData) (tb pool pk t num arr : BitVec 64) (nT k B : Nat) :
    Prop where
  set : Setting rt Pk H I M0
  sh : LoopShares H pool pk t
  code : NativeRustcX64.Placed code k
  stk : Stk M m0 (128 + B)
  rng : Ranges H M m0 (128 + B) (ws tb) (rs pool t)
  arrW : WordAt d1 (pool + 576#64) 8 arr.toNat
  lenW : WordAt d1 (pool + 576#64 + BitVec.ofNat 64 8) 8 nT
  small : nT < 2 ^ 64
  idx : num.toNat < nT
  lib : rt.budget ≤ B
  parked : pk = arr + num * 24#64 + 16#64

/-- A cut of the loop, or its call of `drain`. -/
def Next [Host] (rt : Runtime) (Pk : PthreadKeys) (H : Hand Nat) (I : OneThread Nat → OneThread Nat → Prop)
    (M0 : BitVec 64 → Prop) (σ1 : RtState) (d1 : DataMem) (M : BitVec 64 → Prop) (m0 : MachineData)
    (tb pool t num arr : BitVec 64) (nT k : Nat) (c : OneThread Nat) : Prop :=
  (∃ j ∈ cuts, LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k j c) ∨
    DrainAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k c

end

public section

section
variable [Kraken.Labels] {pool pk t : BitVec 64}

theorem mem_pool : (pool, 8) ∈ shared pool pk t := by simp [shared]
theorem mem_entry : (pool + 256#64, 8) ∈ shared pool pk t := by simp [shared]
theorem mem_exited : (pool + 384#64, 8) ∈ shared pool pk t := by simp [shared]
theorem mem_parker : (t + 40#64, 4) ∈ shared pool pk t := by simp [shared]
theorem mem_parked : (pk, 1) ∈ shared pool pk t := by simp [shared]

end

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {c c' : OneThread Nat} {m0 : MachineData}
  {B k i nT : Nat} {tb pool pk t num arr : BitVec 64} {Post : OneThread Nat → Prop}

/-- At a cut. -/
theorem to_cut {j : Nat} (hj : j ∈ cuts) (hc : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t (refs j)) c')
    (hpc : c'.st.pc = Host.addrOf (k + j)) (hb : Body m0 tb pool t num arr nT j c'.st.data) (h : j ≠ 201) :
    Runs rt Pk tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c' :=
  .done _ (.inl ⟨j, hj, hc, hpc, hb, fun h' ↦ absurd h' h⟩)

/-- The worker's number is in range: the bounds check does not fail. -/
theorem num_dead (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k B) {ret : BitVec 64} {m : MachineData}
    (hc : (SBool.not (.cmp .ult .W64 (.var 0) (.var 3))).eval (lenv m0 tb pool t num arr nT ret m) = true) : False := by
  have h3 : ((Sym.var 3).eval (lenv m0 tb pool t num arr nT ret m)).toNat = nT := by
    show (BitVec.ofNat 64 nT).toNat = nT
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC.small]
  have h0 : ((Sym.var 0).eval (lenv m0 tb pool t num arr nT ret m)).toNat < nT := hC.idx
  rw [not_eval, ult64, h3, decide_eq_true h0] at hc
  cases hc

/-- `CURRENT` is the worker's `Thread`: its copy of `init_current` is not reached. -/
theorem cur_dead (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k B) {ret : BitVec 64} {m : MachineData}
    (hc : (SBool.or (.cmp .ult .W64 (.ptr 5 0) (.lit 2)) (.cmp .eq .W64 (.ptr 5 0) (.lit 2))).eval
      (lenv m0 tb pool t num arr nT ret m) = true) : False := by
  have h1 := hC.sh.top
  have h5 : ((Sym.ptr 5 0).eval (lenv m0 tb pool t num arr nT ret m)).toNat = t.toNat + 16 := by
    show (t + 16#64 + BitVec.ofInt 64 0).toNat = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact toNat_add_of_lt (i := 16) (by omega)
  have h2 : ((Sym.lit 2).eval (lenv m0 tb pool t num arr nT ret m)).toNat = 2 := rfl
  rw [or_eval, ult64, eq64, h5, h2, decide_eq_false (by omega), decide_eq_false fun h0 ↦ by
    have h0 := congrArg BitVec.toNat h0
    rw [h5, h2] at h0
    omega] at hc
  cases hc

/-- **An atomic load at a cut**, whatever the word holds. -/
theorem load_at (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c) {a : BitVec 64} {n : Nat}
    (ha : (a, n) ∈ shared pool pk t) {b : Reg64} {off : Int} {S' : SState}
    (hl : loadOf code i (init [n] [(b, .ptr 0 off)] [] [] []) = some (S', .ptr 0 0, n)) (hm : S'.mem = [])
    (hreg : reg c.st.data b = a + BitVec.ofInt 64 off)
    (hkeep : holds (init [n] [(b, .ptr 0 off)] [] [] []) S' i = true)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t (refs i)) c' → c'.st.pc = Host.addrOf (k + (i + 1)) →
      Body m0 tb pool t num arr nT i c'.st.data → Runs rt Pk tb H I Any Post c') :
    Turn rt Pk tb H I Any Post c := by
  obtain ⟨hnw, -, -⟩ := hC.sh.wrap ha
  have hmap : Mapped c.st.data.dmem a n := fun j hj ↦
    h.ok.know.mapped _ (hC.sh.atom _ ha _ (inRange_at hnw hj))
  have hwf : (Env.ofMachine c.st.data [(a, n)] (fun _ ↦ 0) 0).WFRo :=
    wfRo_split [(a, n)] [] rfl rfl (fun x hx ↦ by
      rw [List.append_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨hmap, hnw⟩) (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr
  have hm0 : Match (Env.ofMachine c.st.data [(a, n)] (fun _ ↦ 0) 0) (init [n] [(b, .ptr 0 off)] [] [] []) c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hreg, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial
  obtain ⟨hat, hst⟩ := load_step hC.code hl hwf hm0 h.pc
  rw [show ((Sym.ptr 0 0).eval (Env.ofMachine c.st.data [(a, n)] (fun _ ↦ 0) 0), n) = (a, n) from
    Prod.ext (BitVec.add_zero _) rfl] at hat
  refine atom_at hC.set hC.sh hC.stk hC.rng h ha (vars := fun _ ↦ 0) (outs := [(S', true)]) (cond := fun _ ↦ True) hm0
    hat (step1_mono hst fun s hs ↦ ⟨⟨_, List.mem_singleton_self _, hs.1, trivial⟩, hs.2⟩)
    (by rw [List.all_cons, List.all_nil, Bool.and_true]; exact hkeep)
    (r := refs i) (fun o ho _ s hm' hso hk ↦ ?_) fun o ho _ s c' _ hc' hpc _ _ hb ↦ cont c' hc' hpc hb
  obtain rfl := List.mem_singleton.mp ho
  have hall : ∀ q, s.data.dmem.get? q = c.st.data.dmem.get? q := fun q ↦
    hm'.sameOutside_ro hwf q fun ⟨w, hw', _⟩ ↦ by rw [show S'.mem = [] from hm] at hw'; cases hw'
  exact ⟨⟨h.ok.know.le, h.ok.know.count.of_agree fun _ _ ↦ hall _, fun q hq ↦ hk q (h.ok.know.mapped q hq)⟩,
    hC.sh.guar_put ha hso (fun _ ↦ hall) (fun _ v hw ↦ .inl (hw.of_agree fun _ _ ↦ hall _))
      (fun _ v hw ↦ .inl (hw.of_agree fun _ _ ↦ hall _)) fun _ ↦ hall⟩

/-- The pool's address in R14, from `a = pool + d`. -/
theorem r14_eq (h : Body m0 tb pool t num arr nT i c.st.data) : reg c.st.data .r14 = pool := by
  refine (h.regs (.r14, .ptr 4 (-576)) (by simp [kept])).trans ?_
  show pool + 576#64 + BitVec.ofInt 64 (-576) = pool
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- A leaf's registers at the compare-and-swap of `entry`: RCX is RAX plus one, and RAX's top bit is clear. -/
theorem join_leaf {env : Env} {S : SState} {s : MachineState} (ha : After M s c') (hm : Match env S s.data)
    (h1 : S.reg .rcx = some (.bin .add .W64 (.reg .rax) (.lit 1))) (h2 : S.reg .rax = some (.reg .rax))
    (h3 : (SBool.msb .W64 (.bin .and .W64 (.reg .rax) (.reg .rax))).eval env = false) :
    reg c'.st.data .rcx = reg c'.st.data .rax + 1#64 ∧ (reg c'.st.data .rax).msb = false := by
  rw [ha.reg hm h1, ha.reg hm h2, add64]
  refine ⟨rfl, ?_⟩
  have h4 : (SBool.msb .W64 (.bin .and .W64 (.reg .rax) (.reg .rax))).eval env =
      (low .W64 ((Sym.bin .and .W64 (.reg .rax) (.reg .rax)).eval env)).msb := by simp only [SBool.eval]
  rw [h4, and64, low_W64] at h3
  exact h3

/-- The turns whose access is a load of the generation, or of `entry` or the parker, and those that swap or count:
one lemma for each cut follows. -/
theorem turn_gen (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c)
    (hi : i = 51 ∨ i = 63 ∨ i = 76 ∨ i = 103 ∨ i = 191 ∨ i = 207) :
    Turn rt Pk tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  have h14 : reg c.st.data .r14 = pool + BitVec.ofInt 64 0 := (r14_eq h.body).trans (BitVec.add_zero _).symm
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine load_at hC h mem_pool (b := .r14) (off := 0) (S' := (init [8] [(.r14, .ptr 0 0)] [] [] []).setReg .r12
      (some (.load 0 0 8))) (by decide +kernel) rfl h14 (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
    refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w51 (by decide +kernel)
      fun lf hlf s c2 hh h2 ha he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact to_cut (j := 195) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact to_cut (j := 63) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · refine load_at hC h mem_pool (b := .r14) (off := 0) (S' := (init [8] [(.r14, .ptr 0 0)] [] [] []).setReg .r12
      (some (.load 0 0 8))) (by decide +kernel) rfl h14 (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
    refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w63 (by decide +kernel)
      fun lf hlf s c2 hh h2 ha he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl
    · exact to_cut (j := 195) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact to_cut (j := 63) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact (num_dead hC hh.2.1.1).elim
    · exact to_cut (j := 75) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · refine load_at hC h mem_pool (b := .r14) (off := 0) (S' := (init [8] [(.r14, .ptr 0 0)] [] [] []).setReg .rax
      (some (.load 0 0 8))) (by decide +kernel) rfl h14 (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
    refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w76 (by decide +kernel)
      fun lf hlf s c2 hh h2 ha he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl
    · exact (num_dead hC hh.2.1.1).elim
    · exact to_cut (j := 102) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact (cur_dead hC hh.2.1.1).elim
    · exact to_cut (j := 83) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · refine load_at hC h mem_pool (b := .r14) (off := 0) (S' := (init [8] [(.r14, .ptr 0 0)] [] [] []).setReg .r12
      (some (.load 0 0 8))) (by decide +kernel) rfl h14 (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
    refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w103 (by decide +kernel)
      fun lf hlf s c2 hh h2 ha he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl
    · exact to_cut (j := 63) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact (num_dead hC hh.2.1.1).elim
    · exact to_cut (j := 75) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact to_cut (j := 195) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · refine load_at hC h mem_pool (b := .r14) (off := 0) (S' := (init [8] [(.r14, .ptr 0 0)] [] [] []).setReg .r12
      (some (.load 0 0 8))) (by decide +kernel) rfl h14 (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
    refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w191 (by decide +kernel)
      fun lf hlf s c2 hh h2 ha he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact to_cut (j := 63) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact to_cut (j := 195) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · refine load_at hC h mem_pool (b := .r14) (off := 0) (S' := (init [8] [(.r14, .ptr 0 0)] [] [] []).setReg .r12
      (some (.load 0 0 8))) (by decide +kernel) rfl h14 (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
    refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w207 (by decide +kernel)
      fun lf hlf s c2 hh h2 ha he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact to_cut (j := 63) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
    · exact to_cut (j := 195) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)

/-- The load of `entry`: a worker joins only while its top bit is clear. -/
theorem turn_entry (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 195 c) :
    Turn rt Pk tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  refine load_at hC h mem_entry (b := .r14) (off := -256) (S' := (init [8] [(.r14, .ptr 0 (-256))] [] [] []).setReg .rax
    (some (.load 0 0 8))) (by decide +kernel) rfl ((r14_eq h.body).trans ?_) (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
  · exact (BitVec.add_zero _).symm.trans ((BitVec.add_zero _).symm.trans (add_off (by decide)))
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 0) h1 hpc hb w195 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact to_cut (j := 191) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · exact .done _ (.inl ⟨201, by decide, h2, ha.pc.trans hh.2.2, he _ _ (by decide +kernel), fun _ ↦
      join_leaf ha hh.1 rfl rfl hh.2.1.1⟩)

end

end

end ProverAsm.Runtime.Worker.Loop
