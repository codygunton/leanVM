module

public import ProverX64V3Clmul.Pool.FinishCall.ExecPub
public import ProverX64V3Clmul.Pool.FinishCall.Head
public import ProverX64V3Clmul.Runtime.Join

/-!
# The fixups' job's publication in `segments::run`: the head and the lock (x86-64)

From the publication (`L583`, directive `3728`), `run`'s frame at `R` (RSP), the task count `n` in
RBX (`ExecPub` runs the walks):

- `pub_head`: fewer than two tasks or threads, the inline path (`L606`, `3839`); else `POOL`'s test
  (`3735`). Memory and registers as before.
- `pub_lock`: from `3735`, with the pool between two dispatches (`PHyp`, `PPool`), the lock taken, the
  job's words and the counters written, the epoch's increment, the lock's address in the frame at
  `80`: to the wake loop (`L616`, `4191`), RBP the pool, RBX `24 T` (`LockOut`).

`Wake` runs the wake loop, `Drain` the call of `drain` and the inline path.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace (eval_load ult_apply eq_apply add_apply add_ofNat_apply shl_apply mul_apply
  add_ofNat_zero add_ofInt_zero ofNat_toNat' writesIn get?_of_unwritten apart_of_not_inRange apart_symm)

@[expose] public section

/-! ## The frame -/

/-- `run`'s frame at `R` (RSP): its 2456 bytes from the return slot at `R - 8` and the calls' stack
of `S` bytes below the slot. -/
def stk (R : BitVec 64) (S : Nat) : BitVec 64 → Prop :=
  InRange (R - BitVec.ofNat 64 (S + 8)) (S + 2456)

/-- The frame's place: the calls' stack and the return slot below `R`, the frame not wrapping. -/
structure FrameFit (S : Nat) (R : BitVec 64) : Prop where
  lo : S + 8 ≤ R.toNat
  hi : R.toNat + 2448 ≤ 2 ^ 64

theorem FrameFit.fb {S : Nat} {R : BitVec 64} (h : FrameFit S R) : (R - 8#64).toNat = R.toNat - 8 := by
  have := h.lo
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem FrameFit.stkBase {S : Nat} {R : BitVec 64} (h : FrameFit S R) :
    (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := by
  have h1 := h.lo
  have h2 := h.hi
  have h3 := R.isLt
  have h4 : (S + 8) % 2 ^ 64 = S + 8 := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

theorem FrameFit.noWrap {S : Nat} {R : BitVec 64} (h : FrameFit S R) : NoWrap (R - 8#64) 2456 := by
  have h1 := h.fb
  have h2 := h.hi
  have h3 := h.lo
  unfold NoWrap
  omega

/-- Frame offset `o` is `R + o`, for `o` within the frame. -/
theorem FrameFit.off_toNat {S : Nat} {R : BitVec 64} (h : FrameFit S R) {o : Nat} (ho : o < 2448) :
    (R + BitVec.ofNat 64 o).toNat = R.toNat + o :=
  toNat_add_ofNat _ _ (by have := h.hi; omega)

/-- The frame's bytes are the stack's. -/
theorem FrameFit.stk_of_frame {S : Nat} {R : BitVec 64} (h : FrameFit S R) {q : BitVec 64}
    (hq : InRange (R - 8#64) 2456 q) : stk R S q := by
  have h1 := h.fb
  have h2 := h.stkBase
  have hh := h.hi
  have hl := h.lo
  have := q.isLt
  unfold stk InRange at *
  rw [BitVec.toNat_sub, h2]
  rw [BitVec.toNat_sub, h1] at hq
  omega

theorem FrameFit.frame_stk {S : Nat} {R : BitVec 64} (h : FrameFit S R) {i : Nat} (hi : i < 2456) :
    stk R S (R - 8#64 + BitVec.ofNat 64 i) :=
  h.stk_of_frame (inRange_add (by omega) hi)

/-- A run of bytes none of which is the stack's is apart from the frame. -/
theorem FrameFit.apart {S : Nat} {R : BitVec 64} (h : FrameFit S R) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hb : ∀ i < n, ¬ stk R S (b + BitVec.ofNat 64 i)) : Apart (R - 8#64) 2456 b n :=
  apart_of_not_inRange (by decide) hn fun i hi hin ↦ hb i hi (h.stk_of_frame hin)

/-- A byte of the frame's region at region offset `x` is in the frame window at `lo` exactly when
`lo + 8 ≤ x < lo + 8 + n`. -/
theorem FrameFit.win_iff {S : Nat} {R q : BitVec 64} (h : FrameFit S R) {lo n : Nat}
    (hl : lo + n ≤ 2448) (hn : 0 < n) (hq : InRange (R - 8#64) 2456 q) :
    InRange (R + BitVec.ofNat 64 lo) n q ↔
      lo + 8 ≤ (q - (R - 8#64)).toNat ∧ (q - (R - 8#64)).toNat < lo + 8 + n := by
  have h1 := h.fb
  have hh := h.hi
  have hl' := h.lo
  have hq' := hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff h.noWrap] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.off_toNat (by omega)]; omega), h.off_toNat (by omega)]
  unfold InRange at hq
  rw [BitVec.toNat_sub, h1] at hq ⊢
  have := q.isLt
  constructor <;> intro h' <;> omega

/-- RSP, the frame's region's offset `8`. -/
theorem rsp8 (R : BitVec 64) : R - 8#64 + BitVec.ofInt 64 8 = R := by
  rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- The frame's word at `o`, as a region-0 word at `o + 8`. -/
theorem frame_addr (R : BitVec 64) (o : Nat) : R - 8#64 + BitVec.ofNat 64 (o + 8) = R + BitVec.ofNat 64 o :=
  fr_add R o

/-- A frame window's bytes are the stack's. -/
theorem FrameFit.win_stk {S : Nat} {R q : BitVec 64} (h : FrameFit S R) {lo n : Nat}
    (hl : lo + n ≤ 2448) (hn : 0 < n) (hq : InRange (R + BitVec.ofNat 64 lo) n q) : stk R S q := by
  refine h.stk_of_frame ?_
  have hh := h.hi
  have h1 := h.fb
  have hl' := h.lo
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.off_toNat (by omega)]; omega), h.off_toNat (by omega)] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff h.noWrap, h1]
  omega

/-! ## The walks' leftovers -/

/-- **No write covers byte `i` of region `r`** where every write to `r` misses it. -/
theorem findWrite_none {r i : Nat} : ∀ {mem : List Write},
    (∀ w ∈ mem, w.r = r → i < w.off ∨ w.off + w.n ≤ i) → findWrite r i mem = none
  | [], _ => rfl
  | w :: ws, h => by
    unfold findWrite
    split
    · rename_i hc
      have := h w (.head _) hc.1
      omega
    · exact findWrite_none fun w' hw' ↦ h w' (.tail _ hw')

/-- **Memory after a walk whose frame writes are in a window**: a byte off the window at `lo` (of
`n` bytes) and off the other regions written (`rs`) is as before. -/
theorem frame_keep [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    (hwf : env.WFRo) {S : Nat} {R : BitVec 64} (hF : FrameFit S R)
    (hb0 : env.regions[0]? = some (R - 8#64, 2456)) {rs : List Nat} (hwi : writesIn (0 :: rs) S' = true)
    {lo n : Nat} (hl : lo + n ≤ 2448) (hn : 0 < n) (hwin : ∀ w ∈ S'.mem, w.r = 0 → lo + 8 ≤ w.off ∧ w.off + w.n ≤ lo + 8 + n)
    {q : BitVec 64} (hq : ¬ InRange (R + BitVec.ofNat 64 lo) n q)
    (hqr : ∀ r ∈ rs, ∀ b sz, env.regions[r]? = some (b, sz) → ¬ InRange b sz q) :
    m.dmem.get? q = env.mem0.get? q :=
  frame_same hm hwf hb0 hwi (P := fun i ↦ lo + 8 ≤ i ∧ i < lo + 8 + n)
    (fun i _ hP ↦ findWrite_none fun w hw hr ↦ by have := hwin w hw hr; omega)
    (fun hin hP ↦ hq ((hF.win_iff hl hn hin).mpr hP)) hqr

theorem and64_self_apply (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem eq32_ofNat_apply {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, NativeRustcX64.Sym.low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h
    rw [h]

/-! ## The publication's context -/

section
variable [Kraken.Labels]

/-- A job's vtable's address. -/
abbrev vtA (vt : Label) : BitVec 64 := (Kraken.label! vt).toBitVec

/-- The fixups' job's vtable. -/
abbrev fixVtA : BitVec 64 := vtA fixVt

/-- **What the publication takes**, at the job's memory `d` (`L583`), the runtime at `σ`, `T`
threads: the frame's place (the calls' stack `S` below it, `R` 16-byte aligned), the futex wake's
stack `Sw` and `drain`'s `Sd` within it; the stack data memory the runtime does not own, its GOT
slots apart; the runtime's state; `TOPOLOGY`; the thread's `WORKER_ID` at `cell`, `w0 < T`; the
statics, `IN_TASK` and the cell apart from the stack; the `call` slot of the vtable `vtl` holding the
trampoline `tr`, apart from the stack and `IN_TASK`. -/
structure PHyp (vtl tr : Label) (rt : Runtime) (S Sw Sd : Nat) (R it cell : BitVec 64) (T w0 : Nat) (σ : RtState)
    (d : DataMem) : Prop where
  frame : FrameFit S R
  align : R.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  lowOk : ∀ q, stk R S q → (d.get? q).isSome ∧ ¬ σ.own q
  got : GotApart (R - BitVec.ofNat 64 (S + 8)) (S + 2456)
  rt : RtAt rt σ d
  topo : TopologyAt T d
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  tlt : T < 2 ^ 64
  cellW : WordAt d cell 8 w0
  w0 : w0 < T
  statLow : ∀ q, Statics q → ¬ stk R S q
  cellLow : ∀ i < 8, ¬ stk R S (cell + BitVec.ofNat 64 i)
  itLow : ¬ stk R S it
  vt : WordAt d (vtA vtl + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! tr).toBitVec.toNat
  vtNw : NoWrap (vtA vtl) (vtableCall + 8)
  vtOff : ∀ i < 8, ¬ stk R S (vtA vtl + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    ¬ InRange it 1 (vtA vtl + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- The pool at `p` (workers at `wp`) for a dispatch with `T ≥ 2` threads: between two dispatches
(`PoolPre`), apart from the stack and the slot of the vtable `vt`. -/
structure PPool (vt : Label) (S : Nat) (R it cell p wp : BitVec 64) (T : Nat) (σ : RtState) (d : DataMem) :
    Prop where
  pre : PoolPre p wp T it cell σ d
  lowPool : ∀ q, PoolMem p wp T d q → ¬ stk R S q
  vtPool : ∀ i < 8, ¬ PoolMem p wp T d (vtA vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- The job's words in the pool at `p`: the environment `data`, the vtable `vt`, `n` tasks, the
counter `0`. -/
def JobWords (vt : Label) (p data : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 (vtA vt).toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n ∧ WordAt d (p + BitVec.ofNat 64 poolCounter) 8 0

/-- What the lock leaves, from memory `d`: RSP `R`, the direction flag clear, RBP the pool, RBX
`24 T`, R13 the lock's "was panicking" flag `0`; memory kept and changed only in the frame's word at
`lo` (the lock's address, now there) and the pool, there only at the publication's offsets
(`PubOff`), where the job's words are, `entry` and `exited` `0` and the lock taken; the workers'
array's address. -/
structure LockOut (lo : Nat) (vt : Label) (R p wp : BitVec 64) (T n : Nat) (d : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = R
  df : m.df = false
  rbp : reg m .rbp = p
  rbx : reg m .rbx = BitVec.ofNat 64 (24 * T)
  kept : Kept d m.dmem
  same : SameOutside d m.dmem (fun q ↦ InRange (R + BitVec.ofNat 64 lo) 8 q ∨ InRange p poolBytes q)
  job : JobWords vt p (R + 704#64) n m.dmem
  lockAddr : WordAt m.dmem (R + BitVec.ofNat 64 lo) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat
  workers : WordAt m.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  r13 : reg m .r13 = 0#64
  entry : WordAt m.dmem (p + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt m.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt m.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  poolKeep : ∀ i < poolBytes, ¬ PubOff i →
    m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

end

/-! ## The task count -/

section
variable [Kraken.Labels]

/-- The value `n` of the task count's symbolic value `x` in a walk of `run` from `m` (RBX for the
fixups, the frame's word at `80` for the count pass). -/
def NVal (x : Sym) (R : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  ∀ rs ro, x.eval (renv R m rs ro) = BitVec.ofNat 64 n

end

/-! ## The job's head -/

section
variable [Host]

/-- **The job's head** (`L583`): fewer than two tasks or threads, to the inline path (`L606`);
else to `POOL`'s test (`3735`). Memory, RSP, the direction flag and `pubKeep` as before. -/
theorem pub_head {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {S : Nat} {R : BitVec 64} {n T : Nat}
    (hF : FrameFit S R) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3728))
    (hrsp : reg st.data .rsp = R) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (htopo : TopologyAt T st.data.dmem)
    (hTnw : NoWrap (addrOf topologyLabel) topoBytes)
    (hTap : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes) (hT64 : T < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ ((st'.pc = Host.addrOf (k + 3735) ∧ 2 ≤ n ∧ 2 ≤ T) ∨
      (st'.pc = Host.addrOf (k + 3839) ∧ (n < 2 ∨ T < 2))) ∧ st'.data.dmem = st.data.dmem ∧
      reg st'.data .rsp = R ∧ st'.data.df = st.data.df ∧
      ∀ r ∈ pubKeep, reg st'.data r = reg st.data r) st := by
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts htopo
  let env : Env := { Env.ofMachine st.data [(R - 8#64, 2456), (addrOf topologyLabel, topoBytes)]
    with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨TopologyAt.mapped htopo, hTnw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases h1; cases h2
    exact hTap
  have hm0 : Match env pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hLp : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 1 8 8 = BitVec.ofNat 64 eff := eval_load heff
  have c_n : cN2.eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .rbx) (BitVec.ofNat 64 2) = _
    rw [hrbx, ult_apply hn (by decide)]
  have c_T : cT1.eval env = decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  obtain ⟨hs0, hm0', hk0, hs1, hm1, hk1⟩ := pA_S
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.reg .rsp = some (.ptr 0 8) →
      S'.mem = [] → keepsAll S' pubKeep = true →
      d.dmem = st.data.dmem ∧ reg d .rsp = R ∧ d.df = st.data.df ∧ ∀ r ∈ pubKeep, reg d r = reg st.data r :=
    fun hm hs hmem hk ↦ ⟨hm.dmem_eq_ro hwf hmem, (hm.regs .rsp _ hs).trans (rsp8 R), hm.df,
      fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr⟩
  refine walk_then hp pA_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ ⟨.inr ⟨hpc', .inl (of_decide_eq_true hc1)⟩, post hm' hs0 hm0' hk0⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    exact .done _ ⟨.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega)⟩, post hm' hs1 hm1 hk1⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    exact .done _ ⟨.inl ⟨hpc', by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega⟩, post hm' hs1 hm1 hk1⟩

/-! ## The dispatch lock and the job's words -/

/-- **The dispatch lock and the job's words** (`L.start`): under `PHyp` and `PPool`, with two
threads at least, the task count `n` the value of `L.nS`, the lock taken, the job published, to the
wake loop (`L.wake`). -/
theorem pub_lock {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (L : LockCode) {vt tr vt' : Label}
    {rt : Runtime} {S Sw Sd : Nat}
    {R it cell p wp : BitVec 64} {T w0 : Nat} {σ : RtState} {d : DataMem}
    (hc : PHyp vt tr rt S Sw Sd R it cell T w0 σ d) (hpp : PPool vt' S R it cell p wp T σ d) (hT2 : 2 ≤ T)
    {n : Nat} (hn : n < 2 ^ 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + L.start)) (hrsp : reg st.data .rsp = R)
    (hdf : st.data.df = false) (hd : st.data.dmem = d) (hnS : NVal L.nS R n st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.wake) ∧
      LockOut L.lo L.vt R p wp T n d st'.data) st := by
  have hF := hc.frame
  have hpa := hpp.pre.pool
  subst hd
  set d := st.data.dmem with hd
  have hP : ∀ i < poolBytes, PoolMem p wp T d (p + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨hT2, .inl (inRange_add (by decide) hi)⟩
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_add (by decide) hi))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_add (by decide) hi))
  let env : Env := renv R st.data [(addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (p, poolBytes)] [1, 2]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ (hc.lowOk _ (hF.frame_stk hi)).1, hF.noWrap⟩,
      ⟨PoolAt.staticMapped hpa, hc.poolNw⟩,
      ⟨fun i hi ↦ hpa.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi, hc.panicNw⟩,
      ⟨(PoolAt.bytes hpa).1, (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (R - 8#64) 2456 (addrOf poolLabel) poolStaticBytes :=
      hF.apart (by decide) fun i hi ↦ hc.statLow _ (hPS i hi)
    have h02 : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8 :=
      hF.apart (by decide) fun i hi ↦ hc.statLow _ (hGS i hi)
    have h03 : Apart (R - 8#64) 2456 p poolBytes :=
      hF.apart (by decide) fun i hi ↦ hpp.lowPool _ (hP i hi)
    have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.not_statics ⟨hT2, .inl hin⟩ (hPS i hi)
    have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.not_statics ⟨hT2, .inl hin⟩ (hGS i hi)
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = p := by
    rw [eval_load (v := p.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 p.toNat
      rw [add_ofNat_zero]
      exact (PoolAt.static hpa).1), ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    · show env.load 1 0 8 = p + BitVec.ofInt 64 0
      rw [hLp, add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.static hpa).2
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [add_ofNat_zero]
      exact PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (PoolAt.poison hpa)
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 T := eval_load (PoolAt.workers hpa).2
  have h24 : 24 * T < 2 ^ 64 :=
    mul24_lt (by have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have c_pool : cPool.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : cLock.eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_gpc : cGpc.eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : cPoison.eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  have c_w0 : cW0.eval env = decide (T = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
      (BitVec.ofNat 64 0) = _
    rw [hLlen, and64_self_apply, eq_apply hc.tlt (by decide)]
  have e24 : wBytes.eval env = BitVec.ofNat 64 (24 * T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.mul_apply, add_ofNat_apply]
    congr 1
    omega
  have c_many : cMany.eval env = !decide (T = 1) := by
    show (!CmpOp.apply .eq .W64 (wBytes.eval env) (BitVec.ofNat 64 24)) = _
    rw [e24, eq_apply h24 (by decide)]
    simp only [Bool.not_inj_iff, decide_eq_decide]
    omega
  obtain ⟨hs4, hbp4, hbx4, h134⟩ := L.regs
  obtain ⟨w256, w384, w128, w536, w512, w520, w528, wlo⟩ := L.wrote
  have hlo := L.lo_lt
  refine walk_then hp L.eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pool] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_gpc] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_w0] at hc1
    have := of_decide_eq_true hc1; omega
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    have hb0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
    have hb3 : env.regions[3]? = some (p, poolBytes) := rfl
    have hsame : ∀ q, ¬ InRange (R + BitVec.ofNat 64 L.lo) 8 q → ¬ InRange p poolBytes q →
        d'.dmem.get? q = d.get? q :=
      fun q h1 h2 ↦ frame_keep hm' hwf hF hb0 (rs := [3]) L.writes (lo := L.lo) hlo (by decide) L.win h1
        (fun r hr b sz hb hin ↦ by
          rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact h2 hin)
    have hpw : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v L.s4.mem = true →
        WordAt d'.dmem (p + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
      ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have hla : WordAt d'.dmem (R - 8#64 + BitVec.ofNat 64 (L.lo + 8)) 8
        (Sym.eval env (.bin .add .W64 (.load 1 0 8) (.lit 536))).toNat :=
      ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm'.bytesAt_write hb0 (by omega) (wroteAt_get wlo))
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hs4).trans (rsp8 R), hm'.df.trans hdf,
      (hm'.regs .rbp _ hbp4).trans hLp, (hm'.regs .rbx _ hbx4).trans e24,
      fun q hq ↦ hm'.kept_ro hwf q hq,
      fun q hq ↦ hsame q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
      hm'.regs .r13 _ h134, hpw (o := 256) (v := .lit 0) (by decide) w256,
      hpw (o := 384) (v := .lit 0) (by decide) w384,
      ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb3 (off := 536) (n := 4) (by decide)
        (wroteAt_get (v := .lit 1) w536) rfl (by decide) (by decide),
      fun i hi hP ↦ ?_⟩
    · have := hpw (o := 512) (v := .ptr 0 712) (by decide) w512
      rwa [show (Sym.ptr 0 712).eval env = R + 704#64 by
        show R - 8#64 + BitVec.ofInt 64 712 = R + 704#64
        rw [show BitVec.ofInt 64 712 = BitVec.ofNat 64 (704 + 8) from rfl, frame_addr]] at this
    · exact hpw (o := 520) (v := .label L.vt) (by decide) w520
    · have := hpw (o := 528) (v := L.nS) (by decide) w528
      rwa [show L.nS.eval env = BitVec.ofNat 64 n from hnS _ _, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn] at this
    · exact hpw (o := 128) (v := .lit 0) (by decide) w128
    · have e : R - 8#64 + BitVec.ofNat 64 (L.lo + 8) = R + BitVec.ofNat 64 L.lo := frame_addr R L.lo
      rw [e] at hla
      rwa [show Sym.eval env (.bin .add .W64 (.load 1 0 8) (.lit 536)) =
          p + BitVec.ofNat 64 poolDispatchLock by
        show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
        rw [hLp, ProverX64V3Clmul.Trace.add_apply, poolDispatchLock]] at hla
    · exact wordAt_untouched hm' hb3 (o := poolWorkers) (by decide) L.workers
        (PoolAt.workers hpa).1
    · -- The pool's other bytes: the job's writes are at the publication's offsets.
      have := hm'.mem 3 p poolBytes hb3 i hi
      unfold memByte at this
      rw [findWrite_none fun w hw hr ↦ by have := L.pool w hw hr; unfold PubOff at hP; omega] at this
      exact this
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_many] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

end

end ProverX64V3Clmul.Pool.FinishCall
