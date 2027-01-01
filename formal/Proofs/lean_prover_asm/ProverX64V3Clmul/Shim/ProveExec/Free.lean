module

import ProverX64V3Clmul.Runtime.DfRun
public import ProverX64V3Clmul.Shim.ProveExec.Exec
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
public import ProverX64V3Clmul.Shim.Drop.Env

/-!
# The end that the error exits of `cpu::prove_execution` share (`25` or `28` to the return)

The code gives the runtime back what the execution and the lanes own, in this order (`RunMem.all`): the lanes' buffer,
the memory's pages, their `Vec`'s buffer, the unconstrained reads' buffer if there are no reads (with reads, the
result has their `Vec`), and the trace's blocks (`drop_glue::<Trace>`, by its walk `Drop.Trace.walk_spec`). Then it
returns.

The proof is a drop's run (`Shim.Drop.Run`) whose entry `m0` is not the function's own: `m0` is the state at `25` or
`28` with the function's RSP and callee-saved registers from before the pushes, which the frame holds. So the same proof
serves both error exits, whatever each wrote before. `HI` is the run's invariant.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_len addr_eq Runs Same tz cz tz_eval cz_eval tF tObj ra cpOf ncOf
  runAll runRows rowRun chunk ownedS ownedS_ne RowsOk facts1 code1 bytes_of_wordAt kept_of_same mem_upTo runRows_pfx)

@[expose] public section

/-! ## The run in memory -/

/-- **What the code reads of the moved execution and of the lanes' `Vec`** to drop them: the memory's pages and their
`Vec`, the `Vec` of the unconstrained reads, the lanes' buffer and capacity. -/
structure RunMem where
  pages : Nat → BitVec 64
  np : Nat
  pagesBuf : BitVec 64
  pagesCap : Nat
  urBuf : BitVec 64
  urCap : Nat
  urLen : Nat
  lanesBuf : BitVec 64
  lanesCap : Nat

namespace RunMem

variable (a : RunMem)

/-- The execution at `ea` and the lanes' `Vec` at `v` hold these words in `d`. -/
structure At (d : DataMem) (ea v : BitVec 64) : Prop where
  pagesCap : wordOf d ea 8 = a.pagesCap
  pagesBuf : wordOf d (off ea 8) 8 = a.pagesBuf.toNat
  np : wordOf d (off ea 16) 8 = a.np
  page : ∀ i < a.np, wordOf d (off a.pagesBuf (8 * i)) 8 = (a.pages i).toNat
  le : a.np ≤ a.pagesCap
  urCap : wordOf d (off ea 32) 8 = a.urCap
  urBuf : wordOf d (off ea 40) 8 = a.urBuf.toNat
  urLen : wordOf d (off ea 48) 8 = a.urLen
  lanesCap : wordOf d v 8 = a.lanesCap
  lanesBuf : wordOf d (off v 8) 8 = a.lanesBuf.toNat

/-- The lanes' buffer. -/
def lane : List Blk := if a.lanesCap = 0 then [] else [(a.lanesBuf, 200 * a.lanesCap)]

/-- Page `i`: `2^16` cells of 32 bytes. -/
def pg (i : Nat) : List Blk := [(a.pages i, 32 * 2 ^ 16)]

/-- The pages' `Vec`'s buffer. -/
def buf : List Blk := if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]

/-- The unconstrained reads' buffer. -/
def ur : List Blk := if a.urCap = 0 then [] else [(a.urBuf, 4 * a.urCap)]

/-- The unconstrained reads' buffer, if there are no reads: with reads, the result has it. -/
def urFreed : List Blk := if a.urLen = 0 then a.ur else []

/-- **The blocks that the code frees**, in order; the trace's are at `off ea 56`, of `B`'s size at their addresses. -/
def all (B : BitVec 64 → Nat) (d : DataMem) (ea : BitVec 64) : List Blk :=
  a.lane ++ ups a.pg a.np ++ a.buf ++ a.urFreed ++ runAll B d (off ea 56)

end RunMem

/-- The two objects that the code reads: the execution and the lanes' `Vec`. -/
abbrev objsOf (ea v : BitVec 64) : List Blk := [(ea, 296), (v, 24)]

/-- The environment of a block that reads the execution. -/
abbrev oEnv [Kraken.Labels] (m0 m : MachineData) (ea ret : BitVec 64) : Env :=
  FE hF m0 m [(ea, 296), (gotAddr "free", 8)] ret

/-- The environment of a block that reads the lanes' `Vec`. -/
abbrev vEnv [Kraken.Labels] (m0 m : MachineData) (v ret : BitVec 64) : Env :=
  FE hF m0 m [(v, 24), (gotAddr "free", 8)] ret

end

/-! ## Values -/

public section

theorem cond_ne [Kraken.Labels] {env : Env} {x y : Nat} (hx : env.regs .r14 = BitVec.ofNat 64 x)
    (hy : env.regs .r12 = BitVec.ofNat 64 y) (hx' : x < 2 ^ 64) (hy' : y < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.reg .r14) (.reg .r12))).eval env = decide (x ≠ y) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hx, hy]
  by_cases h : x = y
  · simp [h]
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this)
    simp [h, this]

theorem cond_r15 [Kraken.Labels] {env : Env} {x : Nat} (hx : env.regs .r15 = BitVec.ofNat 64 x) (hx' : x < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0))).eval env = decide (x ≠ 0) := by
  simp only [SBool.eval, Sym.eval, and_self_eq0, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']
  by_cases h : x = 0 <;> simp [h]

theorem page_addr (b : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 b (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) =
      b + BitVec.ofNat 64 (8 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_comm 8 i, BitVec.ofNat_mul]

theorem index_succ (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- The address that a word holds. -/
theorem ofNat_word {d : DataMem} {p x : BitVec 64} (h : wordOf d p 8 = x.toNat) :
    BitVec.ofNat 64 (wordOf d p 8) = x := by
  rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The trace's blocks in two memories -/

/-- **The trace's words and its blocks' are the same** in two memories that agree on the trace's 208 bytes and on its
rows' chunks' headers. -/
theorem trace_congr {B : BitVec 64 → Nat} {d d' : DataMem} {T : BitVec 64}
    (hT : ∀ o, o + 8 ≤ 208 → wordOf d' (off T o) 8 = wordOf d (off T o) 8)
    (hc : ∀ j < 6, ∀ i < ncOf d (ra T j), ∀ o, o + 8 ≤ 24 →
      wordOf d' (off (off (cpOf d (ra T j)) (24 * i)) o) 8 = wordOf d (off (off (cpOf d (ra T j)) (24 * i)) o) 8) :
    runAll B d' T = runAll B d T ∧ (RowsOk B d T → RowsOk B d' T) := by
  have hoff : ∀ x y : Nat, off (off T x) y = off T (x + y) := fun x y ↦ add_add_ofNat _ _ _
  have hcp : ∀ j < 6, cpOf d' (ra T j) = cpOf d (ra T j) := fun j hj ↦ by
    unfold cpOf ra; rw [hoff, hT _ (by omega)]
  have hnc : ∀ j < 6, ncOf d' (ra T j) = ncOf d (ra T j) := fun j hj ↦ by
    unfold ncOf ra; rw [hoff, hT _ (by omega)]
  have hcap : ∀ j < 6, wordOf d' (ra T j) 8 = wordOf d (ra T j) 8 := fun j hj ↦ hT _ (by omega)
  have hown : ∀ {p : BitVec 64}, wordOf d' p 8 = wordOf d p 8 → wordOf d' (off p 8) 8 = wordOf d (off p 8) 8 →
      ownedS B d' p = ownedS B d p := fun h1 h2 ↦ by unfold ownedS; rw [h1, h2]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · unfold runAll runRows
    rw [Trace.upTo_congr (g := fun j ↦ rowRun B d (ra T j)) fun j hj ↦ ?_,
      hown (hT 192 (by omega)) (by rw [hoff]; exact hT 200 (by omega))]
    show rowRun B d' (ra T j) = rowRun B d (ra T j)
    unfold rowRun
    rw [hnc j hj, Trace.upTo_congr (g := chunk B d (ra T j)) fun i hi ↦ ?_, hown (hcap j hj) (hcp' j hj)]
    show ownedS B d' (off (cpOf d' (ra T j)) (24 * i)) = _
    rw [hcp j hj]
    refine hown ?_ (hc j hj i hi 8 (by omega))
    have := hc j hj i hi 0 (by omega)
    rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · rw [hnc j hj, hcap j hj]; exact h1 j hj
  · rw [hnc j hj, hcp j hj]; exact h2 j hj
where
  hcp' : ∀ j < 6, wordOf d' (off (ra T j) 8) 8 = wordOf d (off (ra T j) 8) 8 := fun j hj ↦ by
    rw [ra, off, off, add_add_ofNat]; exact hT _ (by omega)

/-- A row's chunks' buffer is a block that the trace's drop frees, and it holds the chunks' headers. -/
theorem headers_mem {B : BitVec 64 → Nat} {d : DataMem} {T : BitVec 64} (hok : RowsOk B d T) {j : Nat} (hj : j < 6)
    (hpos : 0 < ncOf d (ra T j)) :
    (cpOf d (ra T j), B (cpOf d (ra T j))) ∈ runAll B d T ∧ 24 * ncOf d (ra T j) ≤ B (cpOf d (ra T j)) := by
  have hle := (hok.1 j hj).1
  have h0 : wordOf d (ra T j) 8 ≠ 0 := by omega
  have h := runRows_pfx (B := B) (d := d) (T := T) hj
  rw [rowRun, ownedS_ne (B := B) h0] at h
  exact ⟨h.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)), hok.2 j hj hpos⟩

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : RunMem} {ea v : BitVec 64}
  {B : BitVec 64 → Nat} {m0 mp : MachineData}

/-- **What the run needs**: the execution and the lanes' `Vec` as `a` says; the trace's rows as its drop reads them
(`RowsOk`); in the frame, the execution's address and that of its unconstrained reads. -/
structure HeadRun (a : RunMem) (B : BitVec 64 → Nat) (ea v : BitVec 64) (m0 mp : MachineData) : Prop where
  at_ : a.At m0.dmem ea v
  rows : RowsOk B m0.dmem (off ea 56)
  slotE : ∀ j < 8, mp.dmem.get? (stackBelow m0 (hF.P + 8) + BitVec.ofNat 64 (200 + j)) = some (Sym.byteOf ea j)
  slotU : ∀ j < 8, mp.dmem.get? (stackBelow m0 (hF.P + 8) + BitVec.ofNat 64 (152 + j)) =
    some (Sym.byteOf (off ea 32) j)

/-- **The run's invariant**: the blocks `d` given back (`Tail`), the frame's locals as at the start of the run, the
number of unconstrained reads in R15. -/
structure HI (rt : Runtime) (S : Nat) (σ : RtState) (a : RunMem) (B : BitVec 64 → Nat) (ea : BitVec 64)
    (m0 mp : MachineData) (d : List Blk) (st : MachineState) : Prop where
  tail : Tail hF rt S σ (a.all B m0.dmem ea) m0 mp d st
  loc : ∀ q, Loc hF m0 q → st.data.dmem.get? q = mp.dmem.get? q
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 a.urLen

section
variable (V : Pre hF rt S σ (objsOf ea v) (a.all B m0.dmem ea) m0) (P : Pushed hF rt S σ m0 mp)
  (H : HeadRun a B ea v m0 mp) {d : List Blk} {st : MachineState}

omit [Host] in
theorem mem_ea : (ea, 296) ∈ objsOf ea v := List.mem_cons_self

omit [Host] in
theorem mem_v : (v, 24) ∈ objsOf ea v := List.mem_cons_of_mem _ (List.mem_singleton_self _)

include V in
/-- A byte of the frame's locals. -/
theorem loc_mem {o : Nat} (h8 : 8 ≤ o) (h : o < 2896) :
    Loc hF m0 (stackBelow m0 (hF.P + 8) + BitVec.ofNat 64 o) := by
  have hT := V.T; have htop := V.top; have hb := V.base
  unfold Loc
  have hP : hF.P = 2936 := rfl
  have hL : hF.L = 2888 := rfl
  rw [hP] at hT hb ⊢
  rw [hL, inRange_num (toNat_sub_of_le (by omega)) (by omega), toNat_add_of_lt (by rw [hb]; omega), hb]
  omega

include V P in
theorem HI.got (I : HI rt S σ a B ea m0 mp d st) {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) = some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  (I.tail.get_got V P hi).trans (bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1 i hi)

include V P in
/-- The environment of a block that reads the execution is well formed. -/
theorem HI.o_wf (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) : (oEnv m0 st.data ea ret).WF :=
  wf2 ⟨V.frm_mapped (I.tail.kept P), V.frm_noWrap⟩ (V.area_obj (I.tail.kept P) mem_ea within_self (Nat.succ_pos _))
    (V.area_got (I.tail.kept P)) (V.apart_og mem_ea within_self (Nat.succ_pos _))

include V P in
/-- The environment of a block that reads the lanes' `Vec` is well formed. -/
theorem HI.v_wf (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) : (vEnv m0 st.data v ret).WF :=
  wf2 ⟨V.frm_mapped (I.tail.kept P), V.frm_noWrap⟩ (V.area_obj (I.tail.kept P) mem_v within_self (Nat.succ_pos _))
    (V.area_got (I.tail.kept P)) (V.apart_og mem_v within_self (Nat.succ_pos _))

include V P in
/-- The environment of a block that reads no region but the frame is well formed. -/
theorem HI.n_wf (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) : (FE hF m0 st.data [] ret).WF :=
  wf0 ⟨V.frm_mapped (I.tail.kept P), V.frm_noWrap⟩

include V P H in
theorem HI.match_o (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) {r : List (Reg64 × Sym)}
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (oEnv m0 st.data ea ret)) r) :
    Match (oEnv m0 st.data ea ret) (oS r) st.data := by
  have hm := match_ofMachine (m := st.data) (regions := [frm hF m0, (ea, 296), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [2952, 296, 8]) (known := (.rsp, .ptr 0 8) :: r) (labels := [])
    (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨I.tail.rsp.trans frm8.symm, hr⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  have h1 := hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
    rw [Nat.zero_add]; exact I.got V P hi
  have h2 := h1.withKnownBytes (r := 0) (off := 200) (n := 8) (v := .ptr 1 0) fun i hi ↦ by
    refine ((I.loc _ (loc_mem V (by omega) (by omega))).trans (H.slotE i hi)).trans ?_
    show _ = some (Sym.byteOf (ea + 0#64) i)
    rw [BitVec.add_zero]
  exact h2.withKnownBytes (r := 0) (off := 152) (n := 8) (v := .ptr 1 32) fun i hi ↦
    (I.loc _ (loc_mem V (by omega) (by omega))).trans (H.slotU i hi)

include V P in
theorem HI.match_v (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) (hcx : st.data.regs.get64 .rcx = v) :
    Match (vEnv m0 st.data v ret) vS st.data := by
  have hm := match_ofMachine (m := st.data) (regions := [frm hF m0, (v, 24), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [2952, 24, 8]) (known := [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)])
    (labels := []) (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨I.tail.rsp.trans frm8.symm, hcx.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  exact hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
    rw [Nat.zero_add]; exact I.got V P hi

theorem HI.match_n (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) : Match (FE hF m0 st.data [] ret) nS st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨I.tail.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial

theorem HI.match_f (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64)
    (h13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec) :
    Match (FE hF m0 st.data [] ret) fS st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨I.tail.rsp.trans frm8.symm, h13, trivial⟩ trivial trivial trivial

include V P in
/-- A word of the execution, as at the start of the run. -/
theorem HI.load_o (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) {o : Nat} (ho : o + 8 ≤ 296) :
    (oEnv m0 st.data ea ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (off ea o) 8) := by
  rw [load_rest (r := 0) rfl, I.tail.wordOf_obj V P mem_ea (within_add (V.obj _ mem_ea).2.1 ho (by decide))]

include V P in
/-- A word of the lanes' `Vec`, as at the start of the run. -/
theorem HI.load_v (I : HI rt S σ a B ea m0 mp d st) (ret : BitVec 64) {o : Nat} (ho : o + 8 ≤ 24) :
    (vEnv m0 st.data v ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (off v o) 8) := by
  rw [load_rest (r := 0) rfl, I.tail.wordOf_obj V P mem_v (within_add (V.obj _ mem_v).2.1 ho (by decide))]

/-! ### The two kinds of steps -/

/-- **A block without writes that is no call**: the invariant after it, the registers `rs` kept. -/
theorem HI.run (hp : Placed (pe.take 69) k) (I : HI rt S σ a B ea m0 mp d st) {env : Env} {S0 S' : SState}
    {n0 n : Nat} {x : Exit} {rs : List Reg64} {R : MachineState → Prop} (hx : exec (sl pe n0 n) S0 = some (S', x))
    (hn : n0 + n ≤ 69) (hn' : 0 < n) (hnc : ∀ l, x ≠ .call l) (hwf : env.WF) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (hmem : S'.mem = []) (hs : Same rs S0 S') (h1 : .rsp ∈ rs) (h2 : .r15 ∈ rs)
    (hpc : st.pc = Host.addrOf (k + n0))
    (cont : ∀ st', HI rt S σ a B ea m0 mp d st' → Match env S' st'.data →
      (∀ r ∈ rs, st'.data.regs.get64 r = st.data.regs.get64 r) → PcOk env x (Host.addrOf (k + (n0 + n))) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hl := pe_len
  refine hm.df_then (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env x (Host.addrOf (k + n0 + (sl pe n0 n).length)) st') (head_in hp (by omega) hn') hx hwf
    (fun l h ↦ absurd h (hnc l)) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf ↦ ?_
  have hd' : st'.data.dmem = st.data.dmem := (hm'.dmem_eq hwf hmem).trans hd.symm
  have kp : ∀ r ∈ rs, st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm' hs hr
  rw [sl_len (by omega), Nat.add_assoc] at hpc'
  exact cont st' ⟨I.tail.keep (kp _ h1) hd' hdf, fun q hq ↦ by rw [hd']; exact I.loc q hq, (kp _ h2).trans I.r15⟩
    hm' kp hpc'

include V P in
/-- **A call of `free` on the next block**: the invariant after it, the callee-saved registers kept. -/
theorem HI.free (hp : Placed (pe.take 69) k) (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    (I : HI rt S σ a B ea m0 mp d st) {rest : List Blk} {S0 S' : SState} {n0 n : Nat} {b : Blk} {dv : Sym}
    {R : MachineState → Prop} (hx : exec (sl pe n0 n) S0 = some (S', .call "free")) (hn : n0 + n ≤ 69)
    (hn' : 0 < n) (hret : RetOnly S0 S') (hrdi : S'.reg .rdi = some dv)
    (hwf : ∀ ret, (FE hF m0 st.data rest ret).WF) (hm : ∀ ret, Match (FE hF m0 st.data rest ret) S0 st.data)
    (hdv : ∀ ret, dv.eval (FE hF m0 st.data rest ret) = b.1) (hpc : st.pc = Host.addrOf (k + n0))
    (hpb : d ++ [b] <+: a.all B m0.dmem ea)
    (cont : ∀ st', HI rt S σ a B ea m0 mp (d ++ [b]) st' → st'.pc = Host.addrOf (k + (n0 + n)) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hl := pe_len
  refine I.tail.call V P hSf hfree (head_in hp (by omega) hn') hx (hwf _) rfl (hm _) rfl rfl hret.1 hret.2.1
    hret.2.2 hrdi (hdv _) hpc (r := []) hpb fun st' T' hpc' hsv hloc ↦ cont st'
      ⟨T', fun q hq ↦ (hloc q hq).trans (I.loc q hq), (hsv .r15 rfl).trans I.r15⟩ ?_ hsv
  rw [hpc', sl_len (by omega), Nat.add_assoc]

/-! ### The blocks' order -/

omit [Host] in
theorem pfx_pages {i : Nat} (hi : i ≤ a.np) : a.lane ++ ups a.pg i <+: a.all B m0.dmem ea := by
  unfold RunMem.all
  simp only [List.append_assoc]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [← List.append_assoc]
  exact ((ups_prefix _ hi).trans (List.prefix_append _ _)).trans (by rw [List.append_assoc])

omit [Host] in
theorem pfx_buf : a.lane ++ ups a.pg a.np ++ a.buf <+: a.all B m0.dmem ea := by
  unfold RunMem.all
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

omit [Host] in
theorem pfx_ur : a.lane ++ ups a.pg a.np ++ a.buf ++ a.urFreed <+: a.all B m0.dmem ea := List.prefix_append _ _

/-! ### The steps -/

include V P H in
/-- `25`: the lanes' buffer. -/
theorem lane_step (hp : Placed (pe.take 69) k) (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    (I : HI rt S σ a B ea m0 mp [] st) (hcx : st.data.regs.get64 .rcx = v) (h14 : st.data.regs.get64 .r14 = ea)
    (hc : a.lanesCap ≠ 0) (hpc : st.pc = Host.addrOf (k + 25)) {R : MachineState → Prop}
    (cont : ∀ st', HI rt S σ a B ea m0 mp a.lane st' → st'.data.regs.get64 .r14 = ea →
      st'.pc = Host.addrOf (k + 28) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨S', x, hx, rfl, hret, hrdi⟩ := xLane
  have hl : a.lane = [(a.lanesBuf, 200 * a.lanesCap)] := ite_eq_right hc
  have hpb := pfx_pages (B := B) (m0 := m0) (ea := ea) (Nat.zero_le a.np)
  rw [ups_zero, List.append_nil, hl] at hpb
  refine I.free V P hp hSf hfree (b := (a.lanesBuf, 200 * a.lanesCap)) hx (by decide) (by decide) hret hrdi
    (I.v_wf V P) (fun ret ↦ I.match_v V P ret hcx) (fun ret ↦ ?_) hpc hpb fun st' I' hpc' hsv ↦
      cont st' (by rw [hl]; exact I') ((hsv .r14 rfl).trans h14) hpc'
  show (vEnv m0 st.data v ret).load 1 8 8 = _
  rw [I.load_v V P ret (by decide)]
  exact ofNat_word H.at_.lanesBuf

include V P H in
/-- **The pages' loop** (`36`), at page `i`. -/
theorem page_loop (hp : Placed (pe.take 69) k) (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf) {R : MachineState → Prop}
    (cont : ∀ st', HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np) st' → st'.data.regs.get64 .rbx = a.pagesBuf →
      st'.pc = Host.addrOf (k + 42) → Eventually (step1 Host.exe) R st') :
    ∀ n i st, a.np - i = n → i < a.np → HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg i) st →
      st.data.regs.get64 .rbx = a.pagesBuf → st.data.regs.get64 .r12 = BitVec.ofNat 64 i →
      st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec → st.data.regs.get64 .r14 = BitVec.ofNat 64 a.np →
      st.pc = Host.addrOf (k + 36) → Eventually (step1 Host.exe) R st := by
  have hnp : a.np < 2 ^ 64 := by rw [← H.at_.np]; exact LibcWitness.wordOf_lt _ _
  have hle := H.at_.le
  intro n
  induction n with
  | zero => intro i st hn hi; omega
  | succ n ih =>
  intro i st hn hi I hbx h12 h13 h14 hpc
  have hcap : a.pagesCap ≠ 0 := by omega
  -- the pages' buffer: a block not given back
  have hbuf : a.buf = [(a.pagesBuf, 8 * a.pagesCap)] := ite_eq_right hcap
  have hpb := pfx_buf (B := B) (m0 := m0) (ea := ea) (a := a)
  have hmem : (a.pagesBuf, 8 * a.pagesCap) ∈ a.all B m0.dmem ea :=
    hpb.subset (List.mem_append_right _ (by rw [hbuf]; exact List.mem_singleton_self _))
  have hnot : (a.pagesBuf, 8 * a.pagesCap) ∉ a.lane ++ ups a.pg i := fun h ↦
    notin_of_pfx hpb V.nodup (by rw [hbuf]; exact List.mem_singleton_self _)
      (((List.prefix_append_right_inj _).mpr (ups_prefix a.pg (show i ≤ a.np by omega))).subset h)
  have hW : Within (off a.pagesBuf (8 * i)) 8 a.pagesBuf (8 * a.pagesCap) :=
    within_add (V.blk hmem).2.2 (by omega) (by decide)
  have hwf : ∀ ret, (FE hF m0 st.data [(off a.pagesBuf (8 * i), 8)] ret).WF := fun ret ↦
    wf1 ⟨V.frm_mapped (I.tail.kept P), V.frm_noWrap⟩ (V.area_blk (I.tail.kept P) hmem hnot hW (Nat.succ_pos 7))
  have hm : Match (FE hF m0 st.data [(off a.pagesBuf (8 * i), 8)] 0) gS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨I.tail.rsp.trans frm8.symm, h13, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
          (BitVec.ofNat 64 8)) = off a.pagesBuf (8 * i) + 0#64
        rw [hbx, h12, page_addr, BitVec.add_zero, off], trivial⟩
  have hload : (FE hF m0 st.data [(off a.pagesBuf (8 * i), 8)] 0).load 1 0 8 = a.pages i := by
    rw [load_rest (r := 0) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      I.tail.wordOf_blk V P hmem hnot hW]
    exact ofNat_word (H.at_.page i hi)
  -- `36`: the page's address
  obtain ⟨S1, x1, hx1, rfl, hmem1, hs1, hdi1, h121⟩ := xPage
  refine I.run hp hx1 (by decide) (by decide) (fun _ h ↦ by cases h) (hwf 0) hm rfl hmem1 hs1 (by simp) (by simp)
    hpc fun st1 I1 hm1 kp1 hpc1 ↦ ?_
  have hdi : st1.data.regs.get64 .rdi = a.pages i := (hm1.regs _ _ hdi1).trans hload
  have h12' : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (i + 1) := by
    rw [hm1.regs _ _ h121]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
    rw [h12, index_succ]
  -- `39`: its `free`
  obtain ⟨S2, x2, hx2, rfl, hret2, hdi2⟩ := xFree
  have hpi := pfx_pages (B := B) (m0 := m0) (ea := ea) (a := a) (show i + 1 ≤ a.np by omega)
  rw [ups_succ, ← List.append_assoc] at hpi
  refine I1.free V P hp hSf hfree (rest := []) (b := (a.pages i, 32 * 2 ^ 16)) hx2 (by decide)
      (by decide) hret2 hdi2
    (I1.n_wf V P) (fun ret ↦ I1.match_f ret ((kp1 .r13 (by simp)).trans h13)) (fun _ ↦ hdi) hpc1 hpi
    fun st2 I2 hpc2 hsv ↦ ?_
  have I2' : HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg (i + 1)) st2 := by
    rw [ups_succ, ← List.append_assoc]; exact I2
  have g12 := (hsv .r12 rfl).trans h12'
  have g14 := (hsv .r14 rfl).trans ((kp1 .r14 (by simp)).trans h14)
  have gbx := (hsv .rbx rfl).trans ((kp1 .rbx (by simp)).trans hbx)
  have g13 := (hsv .r13 rfl).trans ((kp1 .r13 (by simp)).trans h13)
  -- `40`: the test
  obtain ⟨S3, x3, hx3, rfl, hmem3, hs3⟩ := xNext
  refine I2'.run hp hx3 (by decide) (by decide) (fun _ h ↦ by cases h) (I2'.n_wf V P 0) (I2'.match_n 0) rfl hmem3
    hs3 (by simp) (by simp) hpc2 fun st3 I3 _ kp3 hpc3 ↦ ?_
  have k3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14], st3.data.regs.get64 r = st2.data.regs.get64 r := fun r hr ↦
    kp3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  simp only [PcOk] at hpc3
  rw [cond_ne (x := a.np) (y := i + 1) g14 g12 hnp (by omega)] at hpc3
  by_cases he : a.np = i + 1
  · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact cont st3 (he ▸ I3) ((k3 .rbx (by simp)).trans gbx) hpc3
  · simp only [ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte] at hpc3
    exact ih (i + 1) st3 (by omega) (by omega) I3 ((k3 .rbx (by simp)).trans gbx) ((k3 .r12 (by simp)).trans g12)
      ((k3 .r13 (by simp)).trans g13) ((k3 .r14 (by simp)).trans g14) (hpc3.trans (head_label hp (by decide) pe_labels.2.2.2.1))

include V P H in
/-- `28` to `42`: the memory's pages. -/
theorem pages_step (hp : Placed (pe.take 69) k) (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    (I : HI rt S σ a B ea m0 mp a.lane st) (h14 : st.data.regs.get64 .r14 = ea) (hpc : st.pc = Host.addrOf (k + 28))
    {R : MachineState → Prop}
    (cont : ∀ st', HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np) st' → st'.data.regs.get64 .rbx = a.pagesBuf →
      st'.pc = Host.addrOf (k + 42) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hnp : a.np < 2 ^ 64 := by rw [← H.at_.np]; exact LibcWitness.wordOf_lt _ _
  obtain ⟨S1, x1, hx1, rfl, hmem1, hs1, hbx1, h141⟩ := xPages
  have hm := I.match_o V P H 0 (r := [(.r14, .ptr 1 0)]) ⟨h14.trans (BitVec.add_zero _).symm, trivial⟩
  have hl16 : (oEnv m0 st.data ea 0).load 1 16 8 = BitVec.ofNat 64 a.np := by
    rw [I.load_o V P 0 (by decide), H.at_.np]
  refine I.run hp hx1 (by decide) (by decide) (fun _ h ↦ by cases h) (I.o_wf V P 0) hm rfl hmem1 hs1 (by simp)
    (by simp) hpc fun st1 I1 hm1 kp1 hpc1 ↦ ?_
  have hbx : st1.data.regs.get64 .rbx = a.pagesBuf := by
    rw [hm1.regs _ _ hbx1]
    show (oEnv m0 st.data ea 0).load 1 8 8 = _
    rw [I.load_o V P 0 (by decide)]
    exact ofNat_word H.at_.pagesBuf
  have h14' : st1.data.regs.get64 .r14 = BitVec.ofNat 64 a.np := (hm1.regs _ _ h141).trans hl16
  simp only [PcOk] at hpc1
  rw [tz_eval hl16 hnp] at hpc1
  by_cases h0 : a.np = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    refine cont st1 ?_ hbx (hpc1.trans (head_label hp (by decide) pe_labels.2.2.2.2.1))
    rw [h0, ups_zero, List.append_nil]
    exact I1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `33`: the index and `free`'s address
  obtain ⟨S2, x2, hx2, rfl, hmem2, hs2, h122, h132⟩ := xLoop
  refine I1.run hp hx2 (by decide) (by decide) (fun _ h ↦ by cases h) (I1.o_wf V P 0)
    (I1.match_o V P H 0 (r := []) trivial) rfl hmem2 hs2 (by simp) (by simp) hpc1 fun st2 I2 hm2 kp2 hpc2 ↦ ?_
  exact page_loop V P H hp hSf hfree cont _ 0 st2 rfl (by omega) (by rw [ups_zero, List.append_nil]; exact I2)
    ((kp2 .rbx (by simp)).trans hbx) (hm2.regs _ _ h122) (hm2.regs _ _ h132) ((kp2 .r14 (by simp)).trans h14') hpc2

include V P H in
/-- `42` to `48`: the pages' `Vec`. -/
theorem buf_step (hp : Placed (pe.take 69) k) (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    (I : HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np) st) (hbx : st.data.regs.get64 .rbx = a.pagesBuf)
    (hpc : st.pc = Host.addrOf (k + 42)) {R : MachineState → Prop}
    (cont : ∀ st', HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np ++ a.buf) st' → st'.data.regs.get64 .r14 = ea →
      st'.pc = Host.addrOf (k + 48) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hcap : a.pagesCap < 2 ^ 64 := by rw [← H.at_.pagesCap]; exact LibcWitness.wordOf_lt _ _
  obtain ⟨S1, x1, hx1, rfl, hmem1, hs1, h141⟩ := xBuf
  have hl0 : (oEnv m0 st.data ea 0).load 1 0 8 = BitVec.ofNat 64 a.pagesCap := by
    rw [I.load_o V P 0 (by decide), off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, H.at_.pagesCap]
  refine I.run hp hx1 (by decide) (by decide) (fun _ h ↦ by cases h) (I.o_wf V P 0)
    (I.match_o V P H 0 (r := []) trivial) rfl hmem1 hs1 (by simp) (by simp) hpc fun st1 I1 hm1 kp1 hpc1 ↦ ?_
  have h14 : st1.data.regs.get64 .r14 = ea := (hm1.regs _ _ h141).trans (BitVec.add_zero _)
  simp only [PcOk] at hpc1
  rw [cz_eval hl0 hcap] at hpc1
  by_cases h0 : a.pagesCap = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    refine cont st1 ?_ h14 (hpc1.trans (head_label hp (by decide) pe_labels.2.2.2.2.2.1))
    rw [show a.buf = [] from ite_eq_left h0, List.append_nil]
    exact I1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hbuf : a.buf = [(a.pagesBuf, 8 * a.pagesCap)] := ite_eq_right h0
  obtain ⟨S2, x2, hx2, rfl, hret2, hdi2⟩ := xBufFree
  have hpb := pfx_buf (B := B) (m0 := m0) (ea := ea) (a := a)
  rw [hbuf] at hpb
  exact I1.free V P hp hSf hfree (b := (a.pagesBuf, 8 * a.pagesCap)) hx2 (by decide) (by decide) hret2 hdi2
    (I1.o_wf V P) (fun ret ↦ I1.match_o V P H ret (r := []) trivial) (fun _ ↦ (kp1 .rbx (by simp)).trans hbx) hpc1 hpb
    fun st2 I2 hpc2 hsv ↦ cont st2 (by rw [hbuf]; exact I2) ((hsv .r14 rfl).trans h14) hpc2

include V P H in
/-- `48` to `56`: the unconstrained reads' `Vec`, if there are no reads. -/
theorem reads_step (hp : Placed (pe.take 69) k) (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf)
    (I : HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np ++ a.buf) st) (h14 : st.data.regs.get64 .r14 = ea)
    (hpc : st.pc = Host.addrOf (k + 48)) {R : MachineState → Prop}
    (cont : ∀ st', HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np ++ a.buf ++ a.urFreed) st' →
      st'.data.regs.get64 .r14 = ea → st'.pc = Host.addrOf (k + 56) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlen : a.urLen < 2 ^ 64 := by rw [← H.at_.urLen]; exact LibcWitness.wordOf_lt _ _
  have hcap : a.urCap < 2 ^ 64 := by rw [← H.at_.urCap]; exact LibcWitness.wordOf_lt _ _
  have l11 := head_label hp (by decide) pe_labels.2.2.2.2.2.2.1
  obtain ⟨S1, x1, hx1, rfl, hmem1, hs1⟩ := xReads
  refine I.run hp hx1 (by decide) (by decide) (fun _ h ↦ by cases h) (I.n_wf V P 0) (I.match_n 0) rfl hmem1 hs1
    (by simp) (by simp) hpc fun st1 I1 _ kp1 hpc1 ↦ ?_
  have h141 := (kp1 .r14 (by simp)).trans h14
  simp only [PcOk] at hpc1
  rw [cond_r15 I.r15 hlen] at hpc1
  by_cases hu : a.urLen = 0
  swap
  · simp only [ne_eq, hu, not_false_eq_true, decide_true, ↓reduceIte] at hpc1
    refine cont st1 ?_ h141 (hpc1.trans l11)
    rw [show a.urFreed = [] from ite_eq_right hu, List.append_nil]
    exact I1
  simp only [hu, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hfr : a.urFreed = a.ur := ite_eq_left hu
  obtain ⟨S2, x2, hx2, rfl, hmem2, hs2⟩ := xReadsCap
  have hl32 : (oEnv m0 st1.data ea 0).load 1 32 8 = BitVec.ofNat 64 a.urCap := by
    rw [I1.load_o V P 0 (by decide), H.at_.urCap]
  refine I1.run hp hx2 (by decide) (by decide) (fun _ h ↦ by cases h) (I1.o_wf V P 0)
    (I1.match_o V P H 0 (r := [(.r14, .ptr 1 0)]) ⟨h141.trans (BitVec.add_zero _).symm, trivial⟩) rfl hmem2 hs2
    (by simp) (by simp) hpc1 fun st2 I2 _ kp2 hpc2 ↦ ?_
  have h142 := (kp2 .r14 (by simp)).trans h141
  simp only [PcOk] at hpc2
  rw [cz_eval hl32 hcap] at hpc2
  by_cases h0 : a.urCap = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc2
    refine cont st2 ?_ h142 (hpc2.trans l11)
    rw [hfr, show a.ur = [] from ite_eq_left h0, List.append_nil]
    exact I2
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  have hur : a.urFreed = [(a.urBuf, 4 * a.urCap)] := hfr.trans (ite_eq_right h0)
  obtain ⟨S3, x3, hx3, rfl, hret3, hdi3⟩ := xReadsFree
  have hpb := pfx_ur (B := B) (m0 := m0) (ea := ea) (a := a)
  rw [hur] at hpb
  refine I2.free V P hp hSf hfree (b := (a.urBuf, 4 * a.urCap)) hx3 (by decide) (by decide) hret3 hdi3
    (I2.o_wf V P) (fun ret ↦ I2.match_o V P H ret (r := [(.r14, .ptr 1 0)])
      ⟨h142.trans (BitVec.add_zero _).symm, trivial⟩) (fun ret ↦ ?_) hpc2 hpb
    fun st3 I3 hpc3 hsv ↦ cont st3 (by rw [hur]; exact I3) ((hsv .r14 rfl).trans h142) hpc3
  show (oEnv m0 st2.data ea ret).load 1 40 8 = _
  rw [I2.load_o V P ret (by decide)]
  exact ofNat_word H.at_.urBuf

end

end

end ProverX64V3Clmul.Shim.ProveExec
