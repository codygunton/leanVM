module

public import ProverAsm.Runtime.X64.Drain.Walks
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.LibcWitness.Pool
public import Elf.X64.Sym.Cfg.Div
public import NativeRustcProverX64.Transcript.Proof.SampleInv
import all ProverAsm.Runtime.X64.Drain.Walks

/-!
# The runs of the pinned `parallel::drain` between its calls

Each theorem is a run of `drain`'s pinned code from a state to the next call of the trampoline, the epilogue or the
return, for one thread:

- `head_run`: from the entry, with no task left to the epilogue, else to the first quotient (`Quot`);
- `first_run`, `next_run`: from a quotient to the call of the trampoline on the range from `v` to some `w` with
  `v < w ≤ n` (`Calls`), the counter then at `w`;
- `back_run`: from the return of the trampoline to the next quotient, or to the epilogue;
- `leave_run`: the epilogue.

The size of a range is `min (rest / (4 T)) 4096`, and `1` if fewer than `4 T` tasks are left. The proofs use only that
it is at least `1` and at most the rest. So the counter ends at the task count and does not wrap around.
-/

namespace ProverAsm.Runtime.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_write)

@[expose] public section

/-- **`drain`'s own 88 bytes of stack** (the frame, a call's return address below it, and the return address above it)
and the `Pool`, from the entry `x`: they do not wrap around and are apart. -/
structure Geo (x : MachineData) : Prop where
  low : 80 ≤ (rspOf x).toNat
  top : (rspOf x).toNat + 8 ≤ 2 ^ 64
  pool : NoWrap (reg x .rdi) poolBytes
  apart : Apart (rspOf x - 80#64) 88 (reg x .rdi) poolBytes

/-- The frame and the `Pool` are data memory in `d`. -/
def Frm (x : MachineData) (d : DataMem) : Prop := Mapped d (rspOf x - 80#64) 88 ∧ Mapped d (reg x .rdi) poolBytes

/-- **What the epilogue reads**: the frame holds the entry's callee-saved registers, and the return address is there. -/
structure Saves (x : MachineData) (d : DataMem) : Prop where
  rbx : WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 32) 8 (reg x .rbx).toNat
  r12 : WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 40) 8 (reg x .r12).toNat
  r13 : WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 48) 8 (reg x .r13).toNat
  r14 : WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 56) 8 (reg x .r14).toNat
  r15 : WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 64) 8 (reg x .r15).toNat
  rbp : WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 72) 8 (reg x .rbp).toNat
  ret : ∀ i < 8, d.get? (rspOf x + BitVec.ofNat 64 i) = x.dmem.get? (rspOf x + BitVec.ofNat 64 i)

/-- The bytes that `drain`'s code writes after its prologue: a call's return address and the counter. -/
def Own (x : MachineData) (q : BitVec 64) : Prop :=
  InRange (rspOf x - 80#64) 8 q ∨ InRange (reg x .rdi + BitVec.ofNat 64 poolCounter) 8 q

/-- **Between two calls**, in the state `u`: `drain`'s registers, its frame, and the counter at `v`. -/
structure At (x : MachineData) (job : Job) (T v : Nat) (u : MachineData) : Prop where
  rsp : rspOf u = rspOf x - 72#64
  rbx : reg u .rbx = reg x .rdi
  r12 : (reg u .r12).toNat = 4 * T
  r14 : reg u .r14 = job.data
  r15 : (reg u .r15).toNat = job.tasks
  df : u.df = false
  ctr : WordAt u.dmem (reg x .rdi + BitVec.ofNat 64 poolCounter) 8 v
  saves : Saves x u.dmem

/-- **At a quotient**: `v < n` tasks are taken, RCX is the rest, and RAX is at most the rest, and not `0` if the rest is
at least `4 T`. -/
structure Quot (job : Job) (T v : Nat) (u : MachineData) : Prop where
  lt : v < job.tasks
  rcx : (reg u .rcx).toNat = job.tasks - v
  rax : (reg u .rax).toNat ≤ job.tasks - v
  pos : 4 * T ≤ job.tasks - v → 1 ≤ (reg u .rax).toNat

/-- **At the epilogue.** -/
structure Out (x u : MachineData) : Prop where
  rsp : rspOf u = rspOf x - 72#64
  df : u.df = false
  saves : Saves x u.dmem

/-- **At the call of the trampoline** on the tasks from `v` to `w`, which returns to directive `r`; `At` without the
stack pointer holds, and the counter is `w`. -/
structure Calls [Host] (k : Nat) (x : MachineData) (job : Job) (T v w r : Nat) (st : MachineState) : Prop where
  pc : st.pc = job.entry
  ret : retOf st.data = Host.addrOf (k + r)
  rsp : rspOf st.data = rspOf x - 80#64
  rdi : reg st.data .rdi = job.data
  rsi : (reg st.data .rsi).toNat = v
  rdx : (reg st.data .rdx).toNat = w
  rbx : reg st.data .rbx = reg x .rdi
  r12 : (reg st.data .r12).toNat = 4 * T
  r13 : reg st.data .r13 = job.entry.toBitVec
  r14 : reg st.data .r14 = job.data
  r15 : (reg st.data .r15).toNat = job.tasks
  df : st.data.df = false
  ctr : WordAt st.data.dmem (reg x .rdi + BitVec.ofNat 64 poolCounter) 8 w
  saves : Saves x st.data.dmem
  lt : v < w
  le : w ≤ job.tasks

/-- The memory `d'` is `d` but for `drain`'s own writes. -/
def Wrote (x : MachineData) (d d' : DataMem) : Prop := SameOutside d d' (Own x) ∧ Kept d d'

end

public section

/-! ## Operations at 64 bits -/

theorem ult64 (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

theorem eq64 (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rfl

theorem ofNat_toNat64 (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by simp

theorem add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by simp [BinOp.apply]

theorem sub64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by simp [BinOp.apply]

theorem and64 (a b : BitVec 64) : BinOp.apply .and .W64 a b = a &&& b := by simp [BinOp.apply]

theorem or64 (a b : BitVec 64) : BinOp.apply .or .W64 a b = a ||| b := by simp [BinOp.apply]

theorem shl2 (a : BitVec 64) : BinOp.apply .shl .W64 a (BitVec.ofNat 64 2) = a <<< 2 := by
  simp [BinOp.apply, shiftCount, shiftMask, low]

theorem shr32 (a : BitVec 64) : BinOp.apply .shr .W64 a (BitVec.ofNat 64 32) = a >>> 32 := by
  simp [BinOp.apply, shiftCount, shiftMask, low]

/-- Two values whose `or` has a zero high half are below `2 ^ 32`. -/
theorem small_of_or {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at h1
  have h2 : (a.toNat ||| b.toNat) < 2 ^ 32 := by
    have := Nat.div_add_mod (a.toNat ||| b.toNat) (2 ^ 32)
    have := Nat.mod_lt (a.toNat ||| b.toNat) (show 0 < 2 ^ 32 by decide)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h2, Nat.lt_of_le_of_lt Nat.right_le_or h2⟩

/-! ## The division -/

section
variable [Host] {k : Nat}

/-- **A division by R12**: RAX is the quotient, and no register but RAX and RDX changes. -/
theorem div_run (hp : NativeRustcX64.Placed ParallelDrain.code k) {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat}
    (hj : ParallelDrain.code[j]? = some (divDir w .r12)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + j))
    (hdx : reg st.data .rdx = 0) (hb : low w (reg st.data .r12) ≠ 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (j + 1)) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data .r12) ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → reg st'.data g = reg st.data g) st := by
  obtain ⟨m, pc⟩ := st
  dsimp only at hpc hdx hb ⊢
  subst hpc
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then udivW w (reg m .rax) (reg m .r12) else umodW w (reg m .rax) (reg m .r12)
  have hm : Match (Env.ofMachine m [] vars) (init []) m := match_ofMachine trivial trivial trivial trivial trivial
  have hd : low w (m.regs.get64 .rdx) = 0 := by
    rw [show m.regs.get64 .rdx = 0 from hdx]
    rcases hw with rfl | rfl <;> rfl
  refine (step_div hw (Cfg.placed_infix hp hj) hm hd hb (i := 0) (j := 1) rfl rfl).mono fun st' ⟨h1, h2⟩ ↦
    ⟨h1, h2.dmem_eq (Env.wf_of trivial List.Pairwise.nil) rfl, h2.df, h2.regs .rax _ rfl, fun g h3 h4 ↦ ?_⟩
  exact h2.regs g (.reg g) (by cases g <;> first | rfl | exact absurd rfl h3 | exact absurd rfl h4)

omit [Host] in
/-- **The quotient**, from the two divisions. -/
theorem quot_of {job : Job} {T v : Nat} (hlt : v < job.tasks) (hT : 0 < 4 * T) {w : Width} {rcx rax r12 : BitVec 64}
    (h1 : rcx.toNat = job.tasks - v)
    (h3 : (low w rax).toNat = job.tasks - v) (h4 : (low w r12).toNat = 4 * T) {u : MachineData}
    (h5 : reg u .rcx = rcx) (h6 : reg u .rax = udivW w rax r12) : Quot job T v u := by
  have hn : job.tasks - v < 2 ^ 64 := by rw [← h1]; exact rcx.isLt
  have hq : (reg u .rax).toNat = (job.tasks - v) / (4 * T) := by
    rw [h6, udivW, h3, h4, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)
  exact ⟨hlt, by rw [h5, h1], by rw [hq]; exact Nat.div_le_self _ _, fun h ↦ by
    rw [hq]; exact (Nat.one_le_div_iff hT).mpr h⟩

end

/-! ## The environments of the walks -/

section
variable {x : MachineData} {d d' : DataMem}

theorem Geo.base (g : Geo x) : (rspOf x - 80#64).toNat = (rspOf x).toNat - 80 := toNat_sub_of_le _ _ g.low

theorem Geo.nw (g : Geo x) : NoWrap (rspOf x - 80#64) 88 := by
  have := g.base
  have := g.low
  have := g.top
  unfold NoWrap
  omega

/-- The writes of a walk after the prologue are `drain`'s own. -/
theorem own_of_written (g : Geo x) {env : Env} {S : SState} (h0 : env.regions[0]? = some (rspOf x - 80#64, 88))
    (h1 : env.regions[1]? = some (reg x .rdi, poolBytes)) (hS : writes 8 S = true) {q : BitVec 64}
    (hq : Written env S q) : Own x q := by
  obtain ⟨w, hw, b, sz, hb, hlo, hhi⟩ := hq
  have hw' := List.all_eq_true.mp hS w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  have hnw := g.nw
  have hpw := g.pool
  unfold NoWrap at hnw hpw
  unfold poolBytes at hpw
  rcases hw' with ⟨hr, hle⟩ | ⟨⟨hr, ho⟩, hn⟩
  · rw [hr, h0] at hb
    cases hb
    left
    rw [inRange_iff (by omega)]
    omega
  · rw [hr, h1] at hb
    cases hb
    right
    have e : (reg x .rdi + BitVec.ofNat 64 poolCounter).toNat = (reg x .rdi).toNat + 128 := by
      unfold poolCounter; bv_omega
    rw [inRange_iff (by omega)]
    omega

/-- The frame above the call's return address is off `drain`'s own writes. -/
theorem Geo.not_own (g : Geo x) {i : Nat} (h8 : 8 ≤ i) (hi : i < 88) :
    ¬ Own x (rspOf x - 80#64 + BitVec.ofNat 64 i) := by
  have hb := g.base
  have hnw := g.nw
  have hpw := g.pool
  have ha := g.apart
  have hl := g.low
  unfold NoWrap at hnw hpw
  unfold Apart at ha
  unfold poolBytes at hpw ha
  have e : (rspOf x - 80#64 + BitVec.ofNat 64 i).toNat = (rspOf x - 80#64).toNat + i := by bv_omega
  have e' : (reg x .rdi + BitVec.ofNat 64 poolCounter).toNat = (reg x .rdi).toNat + 128 := by
    unfold poolCounter; bv_omega
  rintro (h | h)
  · rw [inRange_iff (by omega)] at h
    omega
  · rw [inRange_iff (by omega)] at h
    omega

/-- A byte of the frame is off the counter. -/
theorem Geo.off_ctr (g : Geo x) {q : BitVec 64} (h : InRange (rspOf x - 80#64) 80 q) :
    ¬ InRange (reg x .rdi + BitVec.ofNat 64 poolCounter) 8 q := by
  have hnw := g.nw
  have hpw := g.pool
  have ha := g.apart
  unfold NoWrap at hnw hpw
  unfold Apart at ha
  unfold poolBytes at hpw ha
  have e' : (reg x .rdi + BitVec.ofNat 64 poolCounter).toNat = (reg x .rdi).toNat + 128 := by
    unfold poolCounter; bv_omega
  rw [inRange_iff (by omega)] at h
  intro h'
  rw [inRange_iff (by omega)] at h'
  omega

/-- The saved registers and the return address stay under a change of memory that keeps their bytes. -/
theorem Saves.of_agree (h : Saves x d)
    (hs : ∀ i, 32 ≤ i → i < 88 →
      d'.get? (rspOf x - 80#64 + BitVec.ofNat 64 i) = d.get? (rspOf x - 80#64 + BitVec.ofNat 64 i)) :
    Saves x d' := by
  have w : ∀ {o v : Nat}, 32 ≤ o → o + 8 ≤ 88 → WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (rspOf x - 80#64 + BitVec.ofNat 64 o) 8 v := fun h1 h2 h ↦ h.of_agree fun i hi ↦ by
    rw [addr_add]
    exact hs _ (by omega) (by omega)
  refine ⟨w (by decide) (by decide) h.rbx, w (by decide) (by decide) h.r12, w (by decide) (by decide) h.r13,
    w (by decide) (by decide) h.r14, w (by decide) (by decide) h.r15, w (by decide) (by decide) h.rbp, fun i hi ↦ ?_⟩
  have e : rspOf x + BitVec.ofNat 64 i = rspOf x - 80#64 + BitVec.ofNat 64 (80 + i) := by
    rw [← addr_add, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.sub_add_cancel]
  rw [← h.ret i hi, e]
  exact hs _ (by omega) (by omega)

theorem Saves.wrote (g : Geo x) (h : Saves x d) (hw : Wrote x d d') : Saves x d' :=
  h.of_agree fun _ h1 h2 ↦ hw.1 _ (g.not_own (by omega) h2)

variable [Kraken.Labels]

/-- The environment of the walks after the prologue: the frame, and the `Pool`. -/
abbrev envL (x u : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine u [(rspOf x - 80#64, 88), (reg x .rdi, poolBytes)] (fun _ ↦ 0) ret

omit [Kraken.Labels] in
theorem envL_wf (g : Geo x) {u : MachineData} (hf : Frm x u.dmem) (ret : BitVec 64) : (envL x u ret).WF :=
  Env.wf_of ⟨⟨hf.1, g.nw⟩, ⟨hf.2, g.pool⟩, trivial⟩ (List.pairwise_pair.mpr g.apart)

omit [Kraken.Labels] in
theorem sp_at (u : MachineData) (h : rspOf u = rspOf x - 72#64) :
    u.regs.get64 .rsp = rspOf x - 80#64 + BitVec.ofInt 64 8 := by
  show rspOf u = _
  rw [h, show BitVec.ofInt 64 8 = 8#64 by decide]
  bv_omega

theorem envL_match {job : Job} {T v : Nat} {u : MachineData} (h : At x job T v u) (ret : BitVec 64) :
    Match (envL x u ret) sLoop u :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨sp_at u h.rsp, by
    show reg u .rbx = reg x .rdi + BitVec.ofInt 64 0
    rw [h.rbx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial

/-- The counter's load. -/
theorem ctr_load {v : Nat} {env : Env} (hb : env.base 1 = reg x .rdi)
    (h : WordAt env.mem0 (reg x .rdi + BitVec.ofNat 64 poolCounter) 8 v) : env.load 1 128 8 = BitVec.ofNat 64 v :=
  load_of_wordAt (by rw [hb]; exact h)

end

/-! ## The runs -/

section
variable [Host] {k : Nat} {x : MachineData} {job : Job} {T v : Nat}

/-- What a walk after the prologue writes. -/
theorem wrote_of (g : Geo x) {env : Env} (hwf : env.WFRo) {S : SState} {m : MachineData} (hm : Match env S m)
    (h0 : env.regions[0]? = some (rspOf x - 80#64, 88)) (h1 : env.regions[1]? = some (reg x .rdi, poolBytes))
    (hS : writes 8 S = true) : Wrote x env.mem0 m.dmem :=
  ⟨fun q hq ↦ hm.sameOutside_ro hwf q fun h ↦ hq (own_of_written g h0 h1 hS h), hm.kept_ro hwf⟩

omit [Host] in
theorem lt64 {d : DataMem} {a : BitVec 64} {n : Nat} (h : WordAt d a 8 n) : n < 2 ^ 64 := by
  rw [← h.2]; exact wordOf_lt_pow _ _ 8

omit [Host] in
theorem tasks_lt {u : MachineData} (h : At x job T v u) : job.tasks < 2 ^ 64 := by rw [← h.r15]; exact BitVec.isLt _

omit [Host] in
/-- A load of a word. -/
theorem load_word [Kraken.Labels] {env : Env} {r o n w : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) n w) :
    env.load r o n = BitVec.ofNat 64 w := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

omit [Host] in
/-- The low half of a value below `2 ^ 32`. -/
theorem low32 {a : BitVec 64} (ha : a.toNat < 2 ^ 32) : (low .W32 a).toNat = a.toNat := by
  simp only [low, Width.bits, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt ha

/-- **The first division's result**, in `drain`'s registers. -/
theorem div_fin (hp : NativeRustcX64.Placed ParallelDrain.code k) (hT : 0 < 4 * T) {w : Width}
    (hw : w = .W32 ∨ w = .W64) {j : Nat} (hj : ParallelDrain.code[j]? = some (divDir w .r12)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hvn : v < job.tasks) (a : At x job T v st.data) (hdx : reg st.data .rdx = 0)
    (hcx : (reg st.data .rcx).toNat = job.tasks - v) (hax : (low w (reg st.data .rax)).toNat = job.tasks - v)
    (h12 : (low w (reg st.data .r12)).toNat = 4 * T) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (j + 1)) ∧ st'.data.dmem = st.data.dmem ∧
      At x job T v st'.data ∧ Quot job T v st'.data ∧ reg st'.data .r13 = reg st.data .r13 ∧
      reg st'.data .rbp = reg st.data .rbp) st := by
  refine (div_run hp hw hj hpc hdx fun e ↦ ?_).mono fun st' ⟨p1, p2, p3, p4, p5⟩ ↦
    ⟨p1, p2, ⟨(p5 .rsp (by decide) (by decide)).trans a.rsp, (p5 .rbx (by decide) (by decide)).trans a.rbx, by
      rw [p5 .r12 (by decide) (by decide)]; exact a.r12, (p5 .r14 (by decide) (by decide)).trans a.r14, by
      rw [p5 .r15 (by decide) (by decide)]; exact a.r15, p3.trans a.df, by rw [p2]; exact a.ctr, by
      rw [p2]; exact a.saves⟩, quot_of hvn hT hcx hax h12 (p5 .rcx (by decide) (by decide)) p4,
      p5 .r13 (by decide) (by decide), p5 .rbp (by decide) (by decide)⟩
  rw [e] at h12
  rcases hw with rfl | rfl <;> simp at h12 <;> omega

/-- The environment of the walk from the entry: the frame, the `Pool`, and `TOPOLOGY`. -/
abbrev envH (x : MachineData) : Env :=
  { Env.ofMachine x [(rspOf x - 80#64, 88), (reg x .rdi, poolBytes), (addrOf topologyLabel, topoBytes)] with
    roRegions := [2] }

/-- **From the entry** to the epilogue, with no task left, or to the first quotient. It writes only the frame. -/
theorem head_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hf : Frm x x.dmem) {S w0 : Nat}
    {cell : BitVec 64} (hpre : DrainPre S T job cell v w0 x) (hT4 : 4 * T < 2 ^ 64)
    (htn : NoWrap (addrOf topologyLabel) topoBytes)
    (ha : Apart (rspOf x - 80#64) 88 (addrOf topologyLabel) topoBytes)
    (hb : Apart (reg x .rdi) poolBytes (addrOf topologyLabel) topoBytes) :
    Eventually (step1 Host.exe) (fun st ↦ SameOutside x.dmem st.data.dmem (InRange (rspOf x - 80#64) 80) ∧
      Kept x.dmem st.data.dmem ∧ ((st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ v ∧ Out x st.data) ∨
        (st.pc = Host.addrOf (k + 35) ∨ st.pc = Host.addrOf (k + 40)) ∧ At x job T v st.data ∧
          reg st.data .r13 = job.vtable ∧ Quot job T v st.data)) ⟨x, Kraken.label! drainLabel⟩ := by
  obtain ⟨-, -, ⟨pf, ef, t1, t2, t3, t4, t5⟩, -, hc, ⟨hj0, hj1, hj2, hj3, -⟩, -, -, hdf⟩ := hpre
  let env := envH x
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hf.1, g.nw⟩, ⟨hf.2, g.pool⟩, ⟨fun i hi ↦ ?_, htn⟩, trivial⟩ ?_
    · unfold topoBytes at hi
      show (x.dmem.get? _).isSome
      by_cases h8 : i < 8
      · exact t1.1 i h8
      by_cases h16 : i < 16
      · have := t2.1 (i - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, show 8 + (i - 8) = i by omega] at this
      · have := t3.1 (i - 16) (by omega)
        rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, show 16 + (i - 16) = i by omega] at this
    · intro r r' b b' n n' hro hne h1 h2
      match r, r', h1, h2 with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, h1, h2 => cases h1; cases h2; exact g.apart
      | 0, 2, h1, h2 => cases h1; cases h2; exact ha
      | 1, 0, h1, h2 => cases h1; cases h2; exact Or.symm g.apart
      | 1, 1, _, _ => exact absurd rfl hne
      | 1, 2, h1, h2 => cases h1; cases h2; exact hb
      | 0, _ + 3, _, h2 => nomatch h2
      | 1, _ + 3, _, h2 => nomatch h2
      | 2, _, _, _ => exact (hro (show 2 ∈ [2] by decide)).elim
      | _ + 3, _, h1, _ => nomatch h1
  have hm : Match env sHead x := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show rspOf x = rspOf x - 80#64 + BitVec.ofInt 64 80
      rw [show BitVec.ofInt 64 80 = 80#64 by decide, BitVec.sub_add_cancel]
    · show reg x .rdi = reg x .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  -- The words that the code reads.
  have hv := lt64 hc
  have hn := lt64 hj3
  have ld : env.load 1 512 8 = job.data := (load_word (env := env) (r := 1) (o := 512) hj1).trans (ofNat_toNat64 _)
  have lv : env.load 1 520 8 = job.vtable := (load_word (env := env) (r := 1) (o := 520) hj2).trans (ofNat_toNat64 _)
  have ln : env.load 1 528 8 = BitVec.ofNat 64 job.tasks := load_word (env := env) hj3
  have lc : env.load 1 128 8 = BitVec.ofNat 64 v := load_word (env := env) hc
  have l0 : env.load 2 0 8 = BitVec.ofNat 64 pf := load_word (env := env) (by
    show WordAt x.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 pf
    rw [BitVec.add_zero]; exact t1)
  have l8 : env.load 2 8 8 = BitVec.ofNat 64 ef := load_word (env := env) t2
  have l16 : env.load 2 16 4 = BitVec.ofNat 64 0 := load_word (env := env) t3
  have hr12 : ((BitVec.ofNat 64 pf + BitVec.ofNat 64 ef) <<< 2).toNat = 4 * T := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hsub : v < job.tasks → (BitVec.ofNat 64 job.tasks - BitVec.ofNat 64 v).toNat = job.tasks - v := fun h ↦ by
    rw [toNat_sub_of_le _ _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hv]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hv]
  -- The branch on the tasks left.
  have rest : SBool.eval env (.or (.cmp .ult .W64 (.load 1 528 8) (.load 1 128 8))
      (.cmp .eq .W64 (.load 1 528 8) (.load 1 128 8))) = decide (job.tasks ≤ v) := by
    simp only [SBool.eval, Sym.eval, ult64, eq64, ln, lc, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt hv]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have nz : SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.load 2 8 8))
      (.lit 2)) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.load 2 8 8)) (.lit 2))) (.lit 0)) = false := by
    simp only [SBool.eval, Sym.eval, eq64, and64, add64, l0, l8, decide_eq_false_iff_not]
    rw [shl2, BitVec.and_self]
    intro e
    rw [e] at hr12
    simp at hr12
    omega
  have mem : ∀ (S : SState) (st : MachineState), Match env S st.data → framed S = true →
      SameOutside x.dmem st.data.dmem (InRange (rspOf x - 80#64) 80) ∧ Kept x.dmem st.data.dmem := fun S st hs h1 ↦
    ⟨fun q hq ↦ hs.sameOutside_ro hwf q fun ⟨w, hw, b, sz, hb', hlo, hhi⟩ ↦ hq (by
      have hw' := List.all_eq_true.mp h1 w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
      rw [hw'.1] at hb'
      cases hb'
      have hnw := g.nw
      unfold NoWrap at hnw
      rw [inRange_iff (by omega)]
      omega), hs.kept_ro hwf⟩
  have sv : ∀ (S : SState) (st : MachineState), Match env S st.data → framed S = true → pushes S →
      Saves x st.data.dmem := by
    intro S st hs h1 h2
    have w : ∀ {o : Nat} {r : Reg64}, o + 8 ≤ 88 → (∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg r, i)) →
        WordAt st.data.dmem (rspOf x - 80#64 + BitVec.ofNat 64 o) 8 (reg x r).toNat := fun h3 h4 ↦
      wordAt_of_write hs (r := 0) rfl h3 h4 (Nat.mod_eq_of_lt (BitVec.isLt _))
    refine ⟨w (by decide) fun i hi ↦ (h2 i hi).1, w (by decide) fun i hi ↦ (h2 i hi).2.1,
      w (by decide) fun i hi ↦ (h2 i hi).2.2.1, w (by decide) fun i hi ↦ (h2 i hi).2.2.2.1,
      w (by decide) fun i hi ↦ (h2 i hi).2.2.2.2.1, w (by decide) fun i hi ↦ (h2 i hi).2.2.2.2.2, fun i hi ↦
        (mem S st hs h1).1 _ fun h ↦ ?_⟩
    have := g.base
    have := g.low
    have := g.top
    rw [inRange_iff (by omega)] at h
    have e : (rspOf x + BitVec.ofNat 64 i).toNat = (rspOf x).toNat + i := by bv_omega
    omega
  have sp : ∀ (S : SState) (st : MachineState), Match env S st.data → S.reg .rsp = some (.ptr 0 8) →
      rspOf st.data = rspOf x - 72#64 := fun S st hs h1 ↦ (hs.regs .rsp _ h1).trans (by
    show rspOf x - 80#64 + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = 8#64 by decide]
    bv_omega)
  have hT : 0 < 4 * T := by omega
  have small : SBool.eval env (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64
      (.bin .sub .W64 (.load 1 528 8) (.load 1 128 8)) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.load 2 8 8))
      (.lit 2))) (.lit 32)) (.lit 0)) = true →
      (BitVec.ofNat 64 job.tasks - BitVec.ofNat 64 v).toNat < 2 ^ 32 ∧ 4 * T < 2 ^ 32 := fun hc ↦ by
    simp only [SBool.eval, Sym.eval, eq64, sub64, or64, add64, ln, lc, l0, l8, decide_eq_true_eq] at hc
    rw [shr32, shl2] at hc
    have := small_of_or hc
    rwa [hr12] at this
  -- At the two divisions.
  have fin : ∀ {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat}, ParallelDrain.code[j]? = some (divDir w .r12) →
      (j + 1 = 35 ∨ j + 1 = 40) → v < job.tasks → ∀ (S : SState) (st : MachineState), Match env S st.data →
      st.pc = Host.addrOf (k + j) → framed S = true → pushes S → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rbx = some (.ptr 1 0) →
      S.reg .r12 = some (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.load 2 8 8)) (.lit 2)) →
      S.reg .r13 = some (.load 1 520 8) → S.reg .r14 = some (.load 1 512 8) → S.reg .r15 = some (.load 1 528 8) →
      S.reg .rdx = some (.lit 0) → S.reg .rcx = some (.bin .sub .W64 (.load 1 528 8) (.load 1 128 8)) →
      (low w (reg st.data .rax)).toNat = job.tasks - v → (4 * T < 2 ^ 32 ∨ w = .W64) →
      Eventually (step1 Host.exe) (fun st ↦ SameOutside x.dmem st.data.dmem (InRange (rspOf x - 80#64) 80) ∧
        Kept x.dmem st.data.dmem ∧ ((st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ v ∧ Out x st.data) ∨
          (st.pc = Host.addrOf (k + 35) ∨ st.pc = Host.addrOf (k + 40)) ∧ At x job T v st.data ∧
            reg st.data .r13 = job.vtable ∧ Quot job T v st.data)) st := by
    intro w hw j hj hj' hvn S st hs hpc' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    obtain ⟨m1, m2⟩ := mem S st hs h1
    have e12 : (reg st.data .r12).toNat = 4 * T := by
      rw [show reg st.data .r12 = _ from hs.regs .r12 _ h5]
      simp only [Sym.eval, add64, l0, l8]
      rw [shl2]
      exact hr12
    have a : At x job T v st.data := by
      refine ⟨sp S st hs h3, (hs.regs .rbx _ h4).trans ?_, e12, (hs.regs .r14 _ h7).trans ld, ?_, hs.df.trans hdf, ?_,
        sv S st hs h1 h2⟩
      · show reg x .rdi + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      · rw [show reg st.data .r15 = _ from hs.regs .r15 _ h8]
        simp only [Sym.eval, ln, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      · refine hc.of_agree fun i hi ↦ m1 _ fun h ↦ g.off_ctr h (LibcWitness.inRange_ofNat hi (by decide))
    refine (div_fin hp hT hw hj hpc' hvn a (hs.regs .rdx _ h9) ?_ h11 ?_).mono fun st' ⟨p1, p2, p3, p4, p5, _⟩ ↦
      ⟨by rw [p2]; exact m1, by rw [p2]; exact m2, .inr ⟨?_, p3, (p5.trans (hs.regs .r13 _ h6)).trans lv, p4⟩⟩
    · rw [show reg st.data .rcx = _ from hs.regs .rcx _ h10]
      simp only [Sym.eval, sub64, ln, lc]
      exact hsub hvn
    · rcases h12 with h | rfl
      · rcases hw with rfl | rfl
        · rw [low32 (by rw [e12]; exact h)]; exact e12
        · rw [low_W64]; exact e12
      · rw [low_W64]; exact e12
    · rcases hj' with e | e
      · exact .inl (by rw [← e]; exact p1)
      · exact .inr (by rw [← e]; exact p1)
  obtain ⟨dv, dl, -, -⟩ := div_at
  have hpc0 : (⟨x, Kraken.label! drainLabel⟩ : MachineState).pc = Host.addrOf (k + 0) := by
    show Kraken.label! drainLabel = _
    rw [show drainLabel = ParallelDrain.entryLabel from rfl, hp.label ParallelDrain.entry_at, entry_zero]
  refine walk_then hp headW hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨_, hc, _⟩ ↦ ?_,
      fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, trivial⟩
  · have h1 := hc.1
    simp only [SBool.eval, Sym.eval, eq64, and64, ld, BitVec.and_self, decide_eq_true_eq] at h1
    exact absurd h1 hj0
  · have h1 := hc.1
    simp only [SBool.eval, Sym.eval, l16] at h1
    exact absurd h1 (by decide)
  · obtain ⟨m1, m2⟩ := mem _ st hs (by decide +kernel)
    exact .done _ ⟨m1, m2, .inl ⟨hq, by simpa using rest.symm.trans hc.1, sp _ st hs rfl, hs.df.trans hdf,
      sv _ st hs (by decide +kernel) (by decide +kernel)⟩⟩
  · exact absurd (nz.symm.trans hc.1) (by decide)
  · have hvn : v < job.tasks := by simpa using rest.symm.trans hc.2.2.1
    obtain ⟨s1, s2⟩ := small hc.1
    refine fin (.inl rfl) dl (.inr rfl) hvn _ st hs hq (by decide +kernel) (by decide +kernel)
      rfl rfl rfl rfl rfl rfl rfl rfl ?_ (.inl s2)
    rw [show reg st.data .rax = _ from hs.regs .rax _ rfl]
    simp only [Sym.eval, sub64, ln, lc, UnOp.apply]
    have e : (ext .W32 (low .W32 (BitVec.ofNat 64 job.tasks - BitVec.ofNat 64 v))).toNat =
        (BitVec.ofNat 64 job.tasks - BitVec.ofNat 64 v).toNat := by
      simp only [ext, low, Width.bits, BitVec.toNat_setWidth]
      omega
    rw [low32 (by rw [e]; exact s1), e]
    exact hsub hvn
  · have hvn : v < job.tasks := by simpa using rest.symm.trans hc.2.2.1
    refine fin (.inr rfl) dv (.inl rfl) hvn _ st hs hq (by decide +kernel) (by decide +kernel)
      rfl rfl rfl rfl rfl rfl rfl rfl ?_ (.inr rfl)
    rw [show reg st.data .rax = _ from hs.regs .rax _ rfl]
    simp only [Sym.eval, sub64, ln, lc, low_W64]
    exact hsub hvn

/-- **From the return of the trampoline** (directive 57 or 93) to the epilogue, with no task left, or to the next
quotient. -/
theorem back_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hT : 0 < 4 * T) {u : MachineState}
    (hf : Frm x u.data.dmem) (h : At x job T v u.data)
    (hpc : u.pc = Host.addrOf (k + 57) ∨ u.pc = Host.addrOf (k + 93) ∧ reg u.data .rbp = 1) :
    Eventually (step1 Host.exe) (fun st ↦ st.data.dmem = u.data.dmem ∧
      ((st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ v ∧ Out x st.data) ∨
        (st.pc = Host.addrOf (k + 71) ∨ st.pc = Host.addrOf (k + 77)) ∧ At x job T v st.data ∧
          reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rbp = 1 ∧ Quot job T v st.data)) u := by
  have hwf := envL_wf g hf 0
  have hm := envL_match h 0
  have hv := lt64 h.ctr
  have hn := tasks_lt h
  have hl : (envL x u.data 0).load 1 128 8 = BitVec.ofNat 64 v := ctr_load rfl h.ctr
  have hlt : SBool.eval (envL x u.data 0) (.cmp .ult .W64 (.load 1 128 8) (.reg .r15)) = decide (v < job.tasks) := by
    simp only [SBool.eval, Sym.eval, ult64, hl]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    exact congrArg (fun z ↦ decide (v < z)) h.r15
  have hsub : ((reg u.data .r15) - BitVec.ofNat 64 v).toNat = job.tasks - v ∨ job.tasks ≤ v := by
    by_cases hc : job.tasks ≤ v
    · exact .inr hc
    · refine .inl ?_
      rw [toNat_sub_of_le _ _ (by rw [h.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; omega), h.r15,
        BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hv]
  -- The state at the epilogue and at a division, from the leaves.
  have out : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → Out x st.data := fun S st hs h1 h2 ↦
    ⟨(hs.regs .rsp _ h2).trans (sp_at u.data h.rsp).symm |>.trans h.rsp, hs.df.trans h.df, by
      rw [hs.dmem_eq hwf h1]; exact h.saves⟩
  have atd : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.ptr 1 0) → S.reg .r12 = some (.reg .r12) →
      S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) → At x job T v st.data :=
    fun S st hs h1 h2 h3 h4 h5 h6 ↦ by
      have o := out S st hs h1 h2
      have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf h1
      exact ⟨o.rsp, (hs.regs .rbx _ h3).trans ((hm.regs .rbx _ rfl).symm.trans h.rbx), by
        rw [show reg st.data .r12 = reg u.data .r12 from hs.regs .r12 _ h4]; exact h.r12,
        (hs.regs .r14 _ h5).trans h.r14, by
        rw [show reg st.data .r15 = reg u.data .r15 from hs.regs .r15 _ h6]; exact h.r15, o.df, by
        rw [hd]; exact h.ctr, o.saves⟩
  -- After a division.
  have fin : ∀ {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat}, ParallelDrain.code[j]? = some (divDir w .r12) →
      (k + (j + 1) = k + 71 ∨ k + (j + 1) = k + 77) → v < job.tasks → ∀ (S : SState) (st : MachineState),
      Match (envL x u.data 0) S st.data → st.pc = Host.addrOf (k + j) → S.mem = [] → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rbx = some (.ptr 1 0) → S.reg .r12 = some (.reg .r12) → S.reg .r14 = some (.reg .r14) →
      S.reg .r15 = some (.reg .r15) → S.reg .r13 = some (.reg .r13) → S.reg .rdx = some (.lit 0) →
      reg st.data .rbp = 1 → S.reg .rcx = some (.bin .sub .W64 (.reg .r15) (.load 1 128 8)) →
      (low w (reg st.data .rax)).toNat = job.tasks - v → (low w (reg u.data .r12)).toNat = 4 * T →
      Eventually (step1 Host.exe) (fun st ↦ st.data.dmem = u.data.dmem ∧
        ((st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ v ∧ Out x st.data) ∨
          (st.pc = Host.addrOf (k + 71) ∨ st.pc = Host.addrOf (k + 77)) ∧ At x job T v st.data ∧
            reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rbp = 1 ∧ Quot job T v st.data)) st := by
    intro w hw j hj hj' hvn S st hs hpc' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have a := atd S st hs h1 h2 h3 h4 h5 h6
    have e12 : reg st.data .r12 = reg u.data .r12 := hs.regs .r12 _ h4
    have ecx : (reg st.data .rcx).toNat = job.tasks - v := by
      rw [show reg st.data .rcx = _ from hs.regs .rcx _ h10]
      simp only [Sym.eval, sub64, hl]
      exact hsub.resolve_right (by omega)
    refine (div_run hp hw hj hpc' (hs.regs .rdx _ h8) (fun e ↦ ?_)).mono fun st' ⟨p1, p2, p3, p4, p5⟩ ↦
      ⟨p2.trans (hs.dmem_eq hwf h1), .inr ⟨?_, ⟨(p5 .rsp (by decide) (by decide)).trans a.rsp,
        (p5 .rbx (by decide) (by decide)).trans a.rbx, by rw [p5 .r12 (by decide) (by decide)]; exact a.r12,
        (p5 .r14 (by decide) (by decide)).trans a.r14, by rw [p5 .r15 (by decide) (by decide)]; exact a.r15,
        p3.trans a.df, by rw [p2]; exact a.ctr, by rw [p2]; exact a.saves⟩,
        (p5 .r13 (by decide) (by decide)).trans (hs.regs .r13 _ h7), (p5 .rbp (by decide) (by decide)).trans h9,
        quot_of hvn hT ecx h11 (by rw [e12]; exact h12) (p5 .rcx (by decide) (by decide)) p4⟩⟩
    · rw [e12] at e
      rw [e] at h12
      rcases hw with rfl | rfl <;> simp at h12 <;> omega
    · rcases hj' with e | e
      · exact .inl (by rw [← e]; exact p1)
      · exact .inr (by rw [← e]; exact p1)
  -- The width of the division, from the branch before it.
  have small : SBool.eval (envL x u.data 0) (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64
      (.bin .sub .W64 (.reg .r15) (.load 1 128 8)) (.reg .r12)) (.lit 32)) (.lit 0)) = true →
      ((reg u.data .r15) - BitVec.ofNat 64 v).toNat < 2 ^ 32 ∧ (reg u.data .r12).toNat < 2 ^ 32 := fun hc ↦ by
    simp only [SBool.eval, Sym.eval, eq64, sub64, or64, hl, decide_eq_true_eq] at hc
    rw [shr32] at hc
    exact small_of_or hc
  have w32 : ∀ {a : BitVec 64}, a.toNat < 2 ^ 32 → (low .W32 a).toNat = a.toNat := fun ha ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt ha
  have ax32 : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data →
      S.reg .rax = some (.un .trunc .W32 (.bin .sub .W64 (.reg .r15) (.load 1 128 8))) →
      ((reg u.data .r15) - BitVec.ofNat 64 v).toNat < 2 ^ 32 → v < job.tasks →
      (low .W32 (reg st.data .rax)).toNat = job.tasks - v := fun S st hs h1 h2 h3 ↦ by
    rw [show reg st.data .rax = _ from hs.regs .rax _ h1]
    simp only [Sym.eval, sub64, hl, UnOp.apply]
    have e : (ext .W32 (low .W32 (reg u.data .r15 - BitVec.ofNat 64 v))).toNat =
        (reg u.data .r15 - BitVec.ofNat 64 v).toNat := by
      simp only [ext, low, Width.bits, BitVec.toNat_setWidth]
      omega
    rw [show (envL x u.data 0).regs .r15 = reg u.data .r15 from rfl, w32 (by rw [e]; exact h2), e]
    exact hsub.resolve_right (by omega)
  have ax64 : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data →
      S.reg .rax = some (.bin .sub .W64 (.reg .r15) (.load 1 128 8)) → v < job.tasks →
      (low .W64 (reg st.data .rax)).toNat = job.tasks - v := fun S st hs h1 h3 ↦ by
    rw [show reg st.data .rax = _ from hs.regs .rax _ h1]
    simp only [Sym.eval, sub64, hl, low_W64]
    exact hsub.resolve_right (by omega)
  obtain ⟨-, -, dv, dl⟩ := div_at
  rcases hpc with hpc | ⟨hpc, hbp⟩
  · refine walk_then hp backW1 hwf.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc hm
      ⟨fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, trivial⟩
    · have hc1 := hc.1
      simp only [SBool.eval] at hc1
      rw [show CmpOp.apply _ _ _ _ = _ from hlt] at hc1
      exact .done _ ⟨hs.dmem_eq hwf rfl, .inl ⟨hq, by simpa using hc1, out _ st hs rfl rfl⟩⟩
    · have hc1 := hc.2.1
      simp only [SBool.eval] at hc1
      rw [show CmpOp.apply _ _ _ _ = _ from hlt] at hc1
      have hvn : v < job.tasks := by simpa using hc1
      obtain ⟨s1, s2⟩ := small hc.1
      exact fin (.inl rfl) dl (.inr rfl) hvn _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl (hs.regs .rbp _ rfl) rfl
        (ax32 _ st hs rfl s1 hvn) (by rw [w32 s2]; exact h.r12)
    · have hc1 := hc.2.1
      simp only [SBool.eval] at hc1
      rw [show CmpOp.apply _ _ _ _ = _ from hlt] at hc1
      have hvn : v < job.tasks := by simpa using hc1
      exact fin (.inr rfl) dv (.inl rfl) hvn _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl (hs.regs .rbp _ rfl) rfl
        (ax64 _ st hs rfl hvn) (by rw [low_W64]; exact h.r12)
  · refine walk_then hp backW2 hwf.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc hm
      ⟨fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, trivial⟩
    · have hvn : v < job.tasks := by simpa using hlt.symm.trans hc.2.1
      obtain ⟨s1, s2⟩ := small hc.1
      exact fin (.inl rfl) dl (.inr rfl) hvn _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl
        ((hs.regs .rbp _ rfl).trans hbp) rfl (ax32 _ st hs rfl s1 hvn) (by rw [w32 s2]; exact h.r12)
    · have hvn : v < job.tasks := by simpa using hlt.symm.trans hc.2.1
      exact fin (.inr rfl) dv (.inl rfl) hvn _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl
        ((hs.regs .rbp _ rfl).trans hbp) rfl (ax64 _ st hs rfl hvn) (by rw [low_W64]; exact h.r12)
    · exact .done _ ⟨hs.dmem_eq hwf rfl, .inl ⟨hq, by simpa using hlt.symm.trans hc.1, out _ st hs rfl rfl⟩⟩

/-- **At the call of the trampoline**, from a walk's leaf: `cS` is the size of the range. -/
theorem calls_of (g : Geo x) {env : Env} (hwf : env.WFRo) {u : MachineData} (h : At x job T v u)
    (hr : ∀ r, env.regs r = reg u r) (hd : env.mem0 = u.dmem) (hf : env.df = u.df)
    (h0 : env.regions[0]? = some (rspOf x - 80#64, 88)) (h1 : env.regions[1]? = some (reg x .rdi, poolBytes)) {cS : Sym}
    (hc1 : 1 ≤ (cS.eval env).toNat) (hc2 : (cS.eval env).toNat ≤ job.tasks - v) (hvn : v < job.tasks) {S : SState}
    {st : MachineState} (hs : Match env S st.data) (hS : writes 8 S = true) (e1 : S.reg .rsp = some (.ptr 0 0))
    (e2 : S.reg .rbx = some (.ptr 1 0)) (e3 : S.reg .r12 = some (.reg .r12)) (e4 : S.reg .r14 = some (.reg .r14))
    (e5 : S.reg .r15 = some (.reg .r15)) (e6 : S.reg .rdi = some (.reg .r14))
    (e7 : S.reg .rsi = some (.load 1 128 8))
    (e8 : S.reg .rdx = some (.ite (.cmp .ult .W64 (.reg .r15) (.bin .add .W64 (.load 1 128 8) cS)) (.reg .r15)
      (.bin .add .W64 (.load 1 128 8) cS)))
    (hw : ∀ i < 8, findWrite 1 (128 + i) S.mem = some (.bin .add .W64 (.load 1 128 8) cS, i)) {t s13 : Sym}
    (e9 : S.reg .r13 = some s13) (h13 : s13.eval env = job.entry.toBitVec) (ht : t.eval env = job.entry.toBitVec)
    {j : Nat} (hq : Stop.Ok env k st (.callAt t j)) :
    Calls k x job T v (v + (cS.eval env).toNat) j st ∧ Wrote x u.dmem st.data.dmem := by
  have b0 : env.base 0 = rspOf x - 80#64 := by unfold Env.base; rw [h0]; rfl
  have b1 : env.base 1 = reg x .rdi := by unfold Env.base; rw [h1]; rfl
  have hv := lt64 h.ctr
  have hn := tasks_lt h
  have hl : env.load 1 128 8 = BitVec.ofNat 64 v := ctr_load b1 (by rw [hd]; exact h.ctr)
  have z0 : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ by
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hsum : (BitVec.ofNat 64 v + cS.eval env).toNat = v + (cS.eval env).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    exact Nat.mod_eq_of_lt (by omega)
  have hW := wrote_of g hwf hs h0 h1 hS
  rw [hd] at hW
  have hr15 : (env.regs .r15).toNat = job.tasks := by rw [hr]; exact h.r15
  refine ⟨⟨by rw [hq.1, ht, Int64.ofBitVec_toBitVec], hq.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hs.df.trans (hf.trans h.df), ?_, h.saves.wrote g hW, by omega, by omega⟩, hW⟩
  · exact (hs.regs .rsp _ e1).trans (by simp only [Sym.eval, b0, z0])
  · exact (hs.regs .rdi _ e6).trans ((hr .r14).trans h.r14)
  · rw [show reg st.data .rsi = _ from hs.regs .rsi _ e7]
    simp only [Sym.eval, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  · rw [show reg st.data .rdx = _ from hs.regs .rdx _ e8]
    simp only [Sym.eval, SBool.eval, ult64, add64, hl, hsum, hr15]
    by_cases hc : job.tasks < v + (cS.eval env).toNat
    · omega
    · rw [ite_eq_right (by simpa using hc)]
      exact hsum
  · exact (hs.regs .rbx _ e2).trans (by simp only [Sym.eval, b1, z0])
  · rw [show reg st.data .r12 = _ from hs.regs .r12 _ e3]
    show (env.regs .r12).toNat = _
    rw [hr]; exact h.r12
  · exact (hs.regs .r13 _ e9).trans h13
  · exact (hs.regs .r14 _ e4).trans ((hr .r14).trans h.r14)
  · rw [show reg st.data .r15 = _ from hs.regs .r15 _ e5]
    exact hr15
  · refine wordAt_of_write hs h1 (o := 128) (by decide) hw ?_
    simp only [Sym.eval, add64, hl, hsum]
    exact Nat.mod_eq_of_lt (by omega)

/-- **From a later quotient to the call** (directive 71 after the 64-bit division, 77 after the 32-bit one). -/
theorem next_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {u : MachineState}
    (hf : Frm x u.data.dmem) (h : At x job T v u.data) (hq : Quot job T v u.data)
    (hpc : u.pc = Host.addrOf (k + 71) ∨ u.pc = Host.addrOf (k + 77)) (h13 : reg u.data .r13 = job.entry.toBitVec)
    (hbp : reg u.data .rbp = 1) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ w, Calls k x job T v w 93 st ∧ reg st.data .rbp = 1 ∧
      Wrote x u.data.dmem st.data.dmem) u := by
  let env := envL x u.data (Host.addrOf (k + 93)).toBitVec
  have hwf : env.WF := envL_wf g hf _
  have key : ∀ u' : MachineState, u'.pc = Host.addrOf (k + 77) → Match env sLoop u'.data →
      Eventually (step1 Host.exe) (fun st ↦ ∃ w, Calls k x job T v w 93 st ∧ reg st.data .rbp = 1 ∧
        Wrote x u.data.dmem st.data.dmem) u' := by
    intro u' hpc' hm
    have hl : env.load 1 128 8 = BitVec.ofNat 64 v := ctr_load rfl h.ctr
    have hv := lt64 h.ctr
    have hr12 : (env.regs .r12).toNat = 4 * T := h.r12
    have hrcx : (env.regs .rcx).toNat = job.tasks - v := hq.rcx
    have hlt := hq.lt
    refine walk_then hp nextW hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc' hm
      ⟨fun st ⟨hs, hc, _⟩ ↦ ?_, fun st ⟨hs, hc, hs'⟩ ↦ ?_, trivial⟩
    · have hc1 := hc.1
      simp only [SBool.eval, Sym.eval, ult64, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
        show (env.regs .r15).toNat = job.tasks from h.r15] at hc1
      simp at hc1
      omega
    · have hb : ∀ cS : Sym, cS = .ite (.and (.not (.cmp .ult .W64 (.reg .r12) (.reg .rcx)))
          (.not (.cmp .eq .W64 (.reg .r12) (.reg .rcx)))) (.reg .rbp)
          (.ite (.not (.cmp .ult .W64 (.reg .rax) (.lit 4096))) (.lit 4096) (.reg .rax)) →
          1 ≤ (cS.eval env).toNat ∧ (cS.eval env).toNat ≤ job.tasks - v := by
        rintro _ rfl
        have hax : (env.regs .rax).toNat ≤ job.tasks - v := hq.rax
        have pos : 4 * T ≤ job.tasks - v → 1 ≤ (env.regs .rax).toNat := hq.pos
        have hbx : env.regs .rbp = 1 := hbp
        simp only [Sym.eval, SBool.eval, ult64, eq64, hr12, hrcx, hbx, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
        split
        · exact ⟨by decide, (by show 1 ≤ _; omega)⟩
        · rename_i hc
          have : 4 * T ≤ job.tasks - v := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
            omega
          have := pos this
          split
          · rename_i hc'
            simp at hc'
            exact ⟨by decide, (by show 4096 ≤ _; omega)⟩
          · exact ⟨by omega, hax⟩
      obtain ⟨hc1, hc2⟩ := hb _ rfl
      obtain ⟨p1, p2⟩ := calls_of (t := .reg .r13) (s13 := .reg .r13)
        g hwf.toWFRo h (fun _ ↦ rfl) rfl rfl rfl rfl hc1 hc2 hlt hs (by decide +kernel)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel) rfl h13 h13 hs'
      exact .done _ ⟨_, p1, (hs.regs .rbp _ rfl).trans hbp, p2⟩
  rcases hpc with hpc | hpc
  · exact walk_then hp hop2_eq hwf.toWFRo ⟨trivial, trivial⟩ hpc (envL_match h _)
      ⟨fun st ⟨hs, _, hq'⟩ ↦ key st hq' hs, trivial⟩
  · exact key u hpc (envL_match h _)

/-- The environment of the first range: the frame, the `Pool`, and the trampoline's slot in the vtable. -/
abbrev envF (x : MachineData) (job : Job) (u : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine u [(rspOf x - 80#64, 88), (reg x .rdi, poolBytes), (job.vtable + BitVec.ofNat 64 vtableCall, 8)]
      (fun _ ↦ 0) ret with
    roRegions := [2] }

/-- **From the first quotient to the call**, which reads the trampoline in the job's vtable. -/
theorem first_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {u : MachineState}
    (hf : Frm x u.data.dmem) (h : At x job T v u.data) (hq : Quot job T v u.data)
    (hpc : u.pc = Host.addrOf (k + 35) ∨ u.pc = Host.addrOf (k + 40)) (h13 : reg u.data .r13 = job.vtable)
    (hsl : VtableSlotAt u.data.dmem job.vtable vtableCall job.entry)
    (ha : Apart (rspOf x - 80#64) 88 (job.vtable + BitVec.ofNat 64 vtableCall) 8)
    (hb : Apart (reg x .rdi) poolBytes (job.vtable + BitVec.ofNat 64 vtableCall) 8) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ w, Calls k x job T v w 57 st ∧ Wrote x u.data.dmem st.data.dmem) u := by
  let env := envF x job u.data (Host.addrOf (k + 57)).toBitVec
  have hvw : NoWrap (job.vtable + BitVec.ofNat 64 vtableCall) 8 := by
    have := hsl.2
    unfold NoWrap vtableCall at *
    bv_omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hf.1, g.nw⟩, ⟨hf.2, g.pool⟩, ⟨hsl.1.1, hvw⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    match r, r', h1, h2 with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, h1, h2 => cases h1; cases h2; exact g.apart
    | 0, 2, h1, h2 => cases h1; cases h2; exact ha
    | 1, 0, h1, h2 => cases h1; cases h2; exact Or.symm g.apart
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, h1, h2 => cases h1; cases h2; exact hb
    | 0, _ + 3, _, h2 => nomatch h2
    | 1, _ + 3, _, h2 => nomatch h2
    | 2, _, _, _ => exact (hro (show 2 ∈ [2] by decide)).elim
    | _ + 3, _, h1, _ => nomatch h1
  have hm0 : Match env sFirst u.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨sp_at u.data h.rsp, ?_, ?_, trivial⟩ trivial trivial trivial
    · show reg u.data .rbx = reg x .rdi + BitVec.ofInt 64 0
      rw [h.rbx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show reg u.data .r13 = job.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
      rw [h13, show BitVec.ofInt 64 (-40) = -40#64 by decide, show BitVec.ofNat 64 vtableCall = 40#64 from rfl]
      bv_omega
  have hle : env.load 2 0 8 = job.entry.toBitVec := by
    refine (load_of_wordAt (v := job.entry.toBitVec.toNat) ?_).trans (ofNat_toNat64 _)
    rw [BitVec.add_zero]
    exact hsl.1
  have key : ∀ u' : MachineState, u'.pc = Host.addrOf (k + 40) → Match env sFirst u'.data →
      Eventually (step1 Host.exe) (fun st ↦ ∃ w, Calls k x job T v w 57 st ∧ Wrote x u.data.dmem st.data.dmem) u' := by
    intro u' hpc' hm
    have hl : env.load 1 128 8 = BitVec.ofNat 64 v := ctr_load rfl h.ctr
    have hv := lt64 h.ctr
    have hr12 : (env.regs .r12).toNat = 4 * T := h.r12
    have hrcx : (env.regs .rcx).toNat = job.tasks - v := hq.rcx
    have hlt := hq.lt
    refine walk_then hp firstW hwf ⟨trivial, rfl, trivial⟩ hpc' hm
      ⟨fun st ⟨hs, hc, _⟩ ↦ ?_, fun st ⟨hs, hc, hs'⟩ ↦ ?_, trivial⟩
    · have hc1 := hc.1
      simp only [SBool.eval, Sym.eval, ult64, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
        show (env.regs .r15).toNat = job.tasks from h.r15] at hc1
      simp at hc1
      omega
    · have hb : ∀ cS : Sym, cS = .ite (.or (.cmp .ult .W64 (.reg .r12) (.reg .rcx))
          (.cmp .eq .W64 (.reg .r12) (.reg .rcx)))
          (.ite (.cmp .ult .W64 (.reg .rax) (.lit 4096)) (.reg .rax) (.lit 4096)) (.lit 1) →
          1 ≤ (cS.eval env).toNat ∧ (cS.eval env).toNat ≤ job.tasks - v := by
        rintro _ rfl
        have hax : (env.regs .rax).toNat ≤ job.tasks - v := hq.rax
        have pos : 4 * T ≤ job.tasks - v → 1 ≤ (env.regs .rax).toNat := hq.pos
        simp only [Sym.eval, SBool.eval, ult64, eq64, hr12, hrcx, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
        split
        · rename_i hc
          have : 4 * T ≤ job.tasks - v := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
            omega
          have := pos this
          split
          · exact ⟨by omega, hax⟩
          · rename_i hc'
            simp at hc'
            exact ⟨by decide, (by show 4096 ≤ _; omega)⟩
        · exact ⟨by decide, (by show 1 ≤ _; omega)⟩
      obtain ⟨hc1, hc2⟩ := hb _ rfl
      obtain ⟨p1, p2⟩ := calls_of (t := .load 2 0 8) (s13 := .load 2 0 8)
        g hwf h (fun _ ↦ rfl) rfl rfl rfl rfl hc1 hc2 hlt hs (by decide +kernel)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel) rfl hle hle hs'
      exact .done _ ⟨_, p1, p2⟩
  rcases hpc with hpc | hpc
  · exact walk_then hp hop1_eq hwf ⟨trivial, trivial⟩ hpc hm0 ⟨fun st ⟨hs, _, hq'⟩ ↦ key st hq' hs, trivial⟩
  · exact key u hpc hm0

/-- **The epilogue**: `drain` returns, with the entry's callee-saved registers. -/
theorem leave_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x)
    (hx : Mapped x.dmem (rspOf x) 8) {u : MachineState} (hf : Frm x u.data.dmem) (h : Out x u.data)
    (hpc : u.pc = Host.addrOf (k + 96)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf x ∧ rspOf st.data = rspOf x + 8#64 ∧
      (∀ r, calleeSaved r = true → st.data.regs.get64 r = x.regs.get64 r) ∧ st.data.df = false ∧
      st.data.dmem = u.data.dmem) u := by
  let env := Env.ofMachine u.data [(rspOf x - 80#64, 88)]
  have hwf : env.WF := Env.wf_of ⟨⟨hf.1, g.nw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sLeave u.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨sp_at u.data h.rsp, trivial⟩ trivial trivial trivial
  have ld : ∀ {o : Nat} {b : BitVec 64},
      WordAt u.data.dmem (rspOf x - 80#64 + BitVec.ofNat 64 o) 8 b.toNat →
      env.load 0 o 8 = b := fun hw ↦ (load_of_wordAt hw).trans (ofNat_toNat64 _)
  refine walk_then hp leaveW hwf.toWFRo ⟨trivial, trivial⟩ hpc hm ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ?_, trivial⟩
  refine ⟨hq.trans (NativeRustcProverX64.Transcript.Sample.load_retOf (fun i ↦ ?_) h.saves.ret hx), ?_, fun r hr ↦ ?_,
    hs.df.trans h.df, hs.dmem_eq hwf rfl⟩
  · show rspOf x - 80#64 + BitVec.ofNat 64 (80 + i) = _
    rw [← addr_add, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.sub_add_cancel]
  · refine (hs.regs .rsp _ rfl).trans ?_
    show rspOf x - 80#64 + BitVec.ofInt 64 88 = _
    bv_omega
  · have hr' := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hs.regs .rbx _ rfl).trans (ld h.saves.rbx)
    · exact (hs.regs .rbp _ rfl).trans (ld h.saves.rbp)
    · exact (hs.regs .r12 _ rfl).trans (ld h.saves.r12)
    · exact (hs.regs .r13 _ rfl).trans (ld h.saves.r13)
    · exact (hs.regs .r14 _ rfl).trans (ld h.saves.r14)
    · exact (hs.regs .r15 _ rfl).trans (ld h.saves.r15)

end

end

end ProverAsm.Runtime.DrainWalk
