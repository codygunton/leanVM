module

public import ProverX64V3Clmul.Ntt.Transform.ValGaJob
public import ProverX64V3Clmul.Ntt.Scratch.Regrow
public import ProverX64V3Clmul.Ntt.HandOver.Call

/-!
# `GatheredPass::run`'s task closure: a claim and its bytes

- `GArgs`: `GatheredRunSpec`'s arguments (the pass, its source, the stream flag, the message, the addresses);
  `GCtx`: a call of the closure on a claim (the runtime, the stacks, the workers' scratches, the claim, the
  machine `m0` at the entry); `GCtx.Ok`: `GatheredRunSpec`'s hypotheses and the trampoline's precondition.
- The bytes: the frame is the `560` bytes below the entry's RSP and the return address (`fb`, `568` bytes, region
  `0` of every cut); `Own`, the claim's own bytes (the frame, the GOT slots of `memcpy` and `memset`, worker `0`'s
  `SCRATCH` cell, the job's regions but the window); `Out`, all others: the window, the lines, the runtime's memory,
  the callees' stack.
- `scr`: the scratch kit's context (`Ntt.Scratch`), whose outer memory is everything (`At2`'s `Out` is not its
  concern).
- The window in the model: `f0` the entry's rows, `G0` the source's replicas of them, `LG` the pass's layers on
  `G0`: what every row of the window ends as. `Win D d`: the window's words in `d`, those of the cells `D` done, the
  others as at the entry.
- `RunG D l len f d`: **the claim between two of its steps**, the scratch borrowed (flag `f`) with the lines `l` of
  length `len`, the cells `D` of the window done, no other byte changed but the claim's stack, the cell, the window
  and the memory the runtime could change at the entry.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (ScrCtx RtIn RtNow)
open ProverX64V3Clmul.Ntt.Transform (GaInv gaInvR gaJobRs gaJob gaBatch)

@[expose] public section

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **`GatheredRunSpec`'s arguments**: the pass, its source, the stream flag, the message; the environment, the
pass, the window's header, the table with its buffers `ev`, `tb`, the word holding the window's words' address, the
words. -/
structure GArgs where
  gp : Gathered
  src : GSrc
  stream : Bool
  msg : Array K
  env : BitVec 64
  pass : BitVec 64
  win : BitVec 64
  ntt : BitVec 64
  basep : BitVec 64
  w : BitVec 64
  ev : BitVec 64
  tb : BitVec 64

/-- **A call of the closure on a claim**: `S` bytes of stack, `Sc` for the callees called from the frame (`512`
below the entry's RSP), `Sr` for `run_layers` (`560` below it). -/
structure GCtx extends GArgs where
  rt : Runtime
  S : Nat
  Sc : Nat
  Sr : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  cell : BitVec 64
  c : Claim
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  m0 : MachineData

namespace GArgs

variable (x : GArgs)

/-- The words of a row. -/
abbrev n : Nat := x.gp.numNtts

/-- The window's words. -/
def len : Nat := x.gp.held * x.n

/-- The window's blocks. -/
def nB : Nat := x.gp.held / x.gp.B

/-- The words of a group's row: `64` staged, else `num_ntts`. -/
def width : Nat := if x.src.staged then 64 else x.gp.numNtts

/-- A group's words. -/
def group : Nat := 2 ^ x.gp.g * x.width

/-- Whether the pass uses the stage. -/
def usesStage : Bool := x.src.staged || x.src matches .inPlace

/-- The stage's words. -/
def stageLen : Nat := if x.usesStage then x.group else 0

/-- The scratch's words. -/
def scratchLen : Nat := if !x.usesStage || 1 < x.nB then x.group else 0

/-- The model's source. -/
abbrev srcM : Source := x.src.model x.msg

section
variable [Kraken.Labels]

/-- The job's regions but the window. -/
def rsI : List (BitVec 64 × Nat) := gaInvR x.gp x.src x.env x.pass x.win x.ntt x.basep x.ev x.tb

/-- The job's regions. -/
def rs : List (BitVec 64 × Nat) := gaJobRs x.gp x.src x.env x.pass x.win x.ntt x.basep x.w x.ev x.tb

/-- The job's invariant. -/
def Inv : DataMem → Prop := GaInv x.gp x.src x.stream x.msg x.env x.pass x.win x.ntt x.basep x.w x.ev x.tb

end

end GArgs

namespace GCtx

variable (x : GCtx)

/-- The frame's base: `560` bytes below the entry's RSP. -/
def fb : BitVec 64 := rspOf x.m0 - 560#64

/-- Worker `0`'s `SCRATCH` cell. -/
def cell0 : BitVec 64 := scratchCell (x.tbs 0) x.off

/-- **The scratch's context**: the calls from the frame, `512` below the entry's RSP. -/
def scr : ScrCtx :=
  { m0 := x.m0, rt := x.rt, S := x.Sc, n := x.S, σ0 := x.σ0, T := x.T, tbs := x.tbs, off := x.off,
    lines := x.lines, w := 0, fb := rspOf x.m0 - 512#64, Out := fun _ ↦ True }

/-- The window's rows at the entry. -/
def f0 : ProverAsm.Model.Ntt.Buf := winBuf x.m0.dmem x.w x.n x.gp.firstRow

/-- The source's replicas of the entry's rows. -/
def G0 : ProverAsm.Model.Ntt.Buf := x.srcM.buf x.gp.B x.gp.firstRow x.n x.f0

/-- **What the pass leaves**: its layers on the source's replicas. -/
def LG : ProverAsm.Model.Ntt.Buf := gatheredG x.gp x.srcM x.f0

/-- **The window's words**: those of the cells `D` (row, lane) done, the others the entry's. -/
def Win (D : Nat → Nat → Prop) (d : DataMem) : Prop :=
  ∀ i < x.gp.held, ∀ l < x.n,
    (D (x.gp.firstRow + i) l →
      BytesAt d (winAddr x.w x.n x.gp.firstRow (x.gp.firstRow + i) l) (x.LG (x.gp.firstRow + i) l).toBytes) ∧
    (¬ D (x.gp.firstRow + i) l →
      BytesAt d (winAddr x.w x.n x.gp.firstRow (x.gp.firstRow + i) l) (x.f0 (x.gp.firstRow + i) l).toBytes)

/-- The bytes a claim may change from its entry. -/
def Wr (p : BitVec 64) : Prop :=
  scratch x.m0 x.S p ∨ InRange x.cell0 scratchCellBytes p ∨ InRange x.w (8 * x.len) p ∨
    RtMem x.σ0 x.T x.lines x.m0.dmem p

/-- **The unstaged cells done** at residue `t`, down to block `b`: the residues before `t`, and `t`'s in the blocks
from `b` on (a task takes the blocks from the last to the first). -/
def DU (t b : Nat) (p _ : Nat) : Prop :=
  x.c.start ≤ p % x.gp.step ∧ (p % x.gp.step < t ∨ p % x.gp.step = t ∧ b ≤ p / x.gp.B)

/-- **The staged cells done** at octet `o`, batch `tb`, down to block `b`. -/
def DS (o tb b : Nat) (p l : Nat) : Prop :=
  (x.c.start ≤ p % x.gp.step / 8 ∧ p % x.gp.step / 8 < x.c.stop) ∧
    (l / 8 < o ∨ l / 8 = o ∧
      (p % x.gp.step / 8 < tb ∨ p % x.gp.step / 8 = tb ∧ b ≤ p / x.gp.B))

/-- Row `i` of an unstaged group: residue `t` of block `b`. -/
abbrev rowU (b t i : Nat) : Nat := b * x.gp.B + t + i * x.gp.step

/-- **An unstaged group at `a`**, the rows of the buffer `F`: residue `t` of block `b`, `num_ntts` words a row. -/
def GrpU (F : ProverAsm.Model.Ntt.Buf) (b t : Nat) (a : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < 2 ^ x.gp.g, ∀ l < x.n, BytesAt d (Commit.off a (8 * (i * x.n + l))) (F (x.rowU b t i) l).toBytes

/-- **A staged group at `a`**, the cells of the buffer `F`: batch `tb` of block `b`, octet `o`, `64` words a row,
word `j` of row `i` lane `8 o + j % 8` of row `b B + 8 tb + j / 8 + i step`. -/
def GrpS (F : ProverAsm.Model.Ntt.Buf) (b tb o : Nat) (a : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < 2 ^ x.gp.g, ∀ j < 64,
    BytesAt d (Commit.off a (8 * (i * 64 + j))) (F (x.rowU b (8 * tb + j / 8) i) (8 * o + j % 8)).toBytes

section
variable [Kraken.Labels]

/-- The job. -/
def job : Job := gaJob x.gp x.src x.env

/-- **The claim's own bytes**: the frame, the GOT slots of `memcpy` and `memset`, worker `0`'s cell, the job's
regions but the window. -/
def Own (p : BitVec 64) : Prop :=
  InRange x.fb 568 p ∨ InRange (gotAddr "memcpy") 8 p ∨ InRange (gotAddr "memset") 8 p ∨
    InRange x.cell0 scratchCellBytes p ∨ InRegions x.rsI p

/-- **The outer memory**: all but the claim's own bytes. -/
def Out (p : BitVec 64) : Prop := ¬ x.Own p

/-- **The claim between two steps**, the scratch borrowed. -/
structure RunG (D : Nat → Nat → Prop) (l : BitVec 64 × Nat) (len f : Nat) (d : MachineData) : Prop where
  rtIn : RtIn x.scr d l len f
  kept : Kept x.m0.dmem d.dmem
  win : x.Win D d.dmem
  wr : SameOutside x.m0.dmem d.dmem x.Wr
  df : d.df = false

/-- The borrow flag of a held `RefCell`: `-1`. -/
def busy : Nat := 2 ^ 64 - 1

/-- **The claim with its scratch in place**: the lines hold the stage's and the scratch's words. -/
def RunB (D : Nat → Nat → Prop) (l : BitVec 64 × Nat) (d : MachineData) : Prop :=
  ∃ len, x.RunG D l len busy d ∧ x.stageLen + x.scratchLen ≤ 8 * len

/-- **The ghosts of the regions** every cut from `c102` on has. -/
def Gh (g : Nat → BitVec 64) : Prop :=
  g 17 = x.fb ∧ g 5 = x.env ∧ g 18 = gotAddr "memcpy" ∧ g 19 = gotAddr "memset" ∧ g 20 = x.pass ∧ g 21 = x.cell0 ∧
    g 23 = x.win ∧ g 24 = x.basep ∧ g 25 = addrOf ".LJTI627_0"

/-- **The values the frame keeps** from `c102` on: the table (`26`), the scratch's words (`30`), the stage's (`31`),
the lines' buffer (`32`), the scratch's (`33`), the stream byte (`34`). -/
def Gv (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  g 26 = x.ntt ∧ g 30 = BitVec.ofNat 64 x.scratchLen ∧ g 31 = BitVec.ofNat 64 x.stageLen ∧ g 32 = l.1 ∧
    g 33 = Commit.off l.1 (8 * x.stageLen) ∧ g 34 = BitVec.ofNat 64 (if x.stream then 1 else 0)

/-- No cell done. -/
def D0 (_ _ : Nat) : Prop := False

/-- **At `c102`**, the scratch in place: the regions' ghosts, the frame's values, no cell of the window done. -/
def P102 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ ∃ l, x.Gv l g ∧ x.RunB D0 l d

end

end GCtx

/-- **The claim's hypotheses**: `GatheredRunSpec`'s and the trampoline's precondition, the callees' stacks inside
the claim's, worker `0`'s `SCRATCH` cell apart from the GOT slots (the contract's `CellsGot`). -/
structure GCtx.Ok [Host] (x : GCtx) : Prop where
  gpOk : x.gp.Ok
  nPos : 0 < x.n
  staged : x.src.staged → 8 ∣ x.n ∧ 3 ≤ x.gp.logStep
  step : x.gp.step * x.n < 2 ^ 64
  al : x.stream = true → 64 ∣ x.w.toNat
  dtp : ScratchDtpoff x.off
  cxa : CxaThreadAtexitLinked
  geo : GRunOk x.gp x.src x.stream (winRegion x.w x.n x.gp.held) x.rsI
  sc : x.Sc + 56 + 512 ≤ x.S
  sr : x.Sr + 560 ≤ x.S
  claim : ClaimOf x.T x.job.tasks x.c
  pre : JobPre x.rt x.S x.T x.tbs x.off x.job x.cell x.Inv (fun p ↦ InRegions x.rs p) (fun _ _ ↦ True)
    (fun _ ↦ []) x.c x.σ0 x.lines x.m0
  cellGot : GotApart x.cell0 scratchCellBytes

end

public section

open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)

theorem memcpy_mem : "memcpy" ∈ runtimeSyms := by decide
theorem memset_mem : "memset" ∈ runtimeSyms := by decide

/-- An address of an `off` is one of the sum. -/
theorem off_add (a : BitVec 64) (o i : Nat) : Commit.off a o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [Commit.off, BitVec.add_assoc, BitVec.ofNat_add]

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok)
include hx

theorem Ok.stackOk : StackOk x.m0 x.S := hx.pre.1.2.2.2.1
theorem Ok.rsp16 : (rspOf x.m0).toNat % 16 = 8 := hx.pre.1.2.2.2.2.1
theorem Ok.stackJ : ∀ p, scratchRet x.m0 x.S p → ¬ InRegions x.rs p := hx.pre.1.2.2.2.2.2.1
theorem Ok.inv : x.Inv x.m0.dmem := hx.pre.1.2.2.2.2.2.2.2.1
theorem Ok.df : x.m0.df = false := hx.pre.1.2.2.2.2.2.2.2.2.2
theorem Ok.rtAt : RtAt x.rt x.σ0 x.m0.dmem := hx.pre.2.2.1
theorem Ok.tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem := hx.pre.2.2.2.1
theorem Ok.offRt : ∀ p, InRegions x.rs p ∨ scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p :=
  hx.pre.2.2.2.2
theorem Ok.T_pos : 0 < x.T := Nat.lt_of_le_of_lt (Nat.zero_le _) hx.claim.2.2
theorem Ok.got : GotSlots x.σ0 x.m0.dmem := hx.rtAt.2.2
theorem Ok.S_le : x.S ≤ (rspOf x.m0).toNat := hx.stackOk.1
theorem Ok.rsp_lt : (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := hx.stackOk.2.1

theorem Ok.stackBase_toNat : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by
  have := hx.S_le
  have : x.S < 2 ^ 64 := by have := hx.rsp_lt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

/-- The claim's stack and return address, as an interval. -/
theorem Ok.scratchRet_iff {p : BitVec 64} :
    scratchRet x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat + 8 := by
  unfold scratchRet
  have := hx.stackBase_toNat
  have := hx.S_le
  have := hx.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

theorem Ok.scratch_iff {p : BitVec 64} :
    scratch x.m0 x.S p ↔ (rspOf x.m0).toNat - x.S ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat := by
  unfold scratch
  have := hx.stackBase_toNat
  have := hx.S_le
  have := hx.rsp_lt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

theorem Ok.scratch_ret {p : BitVec 64} (hp : scratch x.m0 x.S p) : scratchRet x.m0 x.S p := by
  rw [hx.scratch_iff] at hp
  rw [hx.scratchRet_iff]
  omega

theorem Ok.stack_mapped {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : (x.m0.dmem.get? p).isSome := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact hx.stackOk.2.2 _ hi

/-- `n` bytes below the entry's RSP, as a number. -/
theorem Ok.rsp_sub {n : Nat} (hn : n ≤ x.S) : (rspOf x.m0 - BitVec.ofNat 64 n).toNat = (rspOf x.m0).toNat - n := by
  have := hx.S_le; have := hx.rsp_lt
  have : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

theorem Ok.fb_toNat : x.fb.toNat = (rspOf x.m0).toNat - 560 := hx.rsp_sub (n := 560) (by have := hx.sc; omega)

/-- **Byte `i` of the frame**: on the claim's stack. -/
theorem Ok.frameByte {i : Nat} (hi : i < 568) :
    (x.fb + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 560 + i ∧
      scratchRet x.m0 x.S (x.fb + BitVec.ofNat 64 i) := by
  have := hx.S_le; have := hx.sc; have := hx.rsp_lt; have := hx.fb_toNat
  have e : (x.fb + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 560 + i := by
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  exact ⟨e, by rw [hx.scratchRet_iff, e]; omega⟩

theorem Ok.frame_stack {p : BitVec 64} (hp : InRange x.fb 568 p) : scratchRet x.m0 x.S p := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact (hx.frameByte hi).2

/-- The frame, as an interval. -/
theorem Ok.frame_iff {p : BitVec 64} :
    InRange x.fb 568 p ↔ (rspOf x.m0).toNat - 560 ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat + 8 := by
  have := hx.S_le; have := hx.sc; have := hx.rsp_lt; have := hx.fb_toNat
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-! ## The job's regions and the window -/

omit hx in
/-- A region but the window is one of the job's. -/
theorem rsI_rs {p : BitVec 64} (hp : InRegions x.rsI p) : InRegions x.rs p := by
  obtain ⟨r, hr, hin⟩ := hp
  refine ⟨r, ?_, hin⟩
  simp only [GArgs.rsI, gaInvR, GArgs.rs, gaJobRs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with ((((h1 | h1 | h1 | h1) | h1) | h1) | h1) | h1
  · exact .inl (.inl (.inl (.inl (.inl h1))))
  · exact .inl (.inl (.inl (.inl (.inr (.inl h1)))))
  · exact .inl (.inl (.inl (.inl (.inr (.inr (.inl h1))))))
  · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl h1)))))))
  · exact .inl (.inl (.inl (.inr h1)))
  · exact .inl (.inl (.inr h1))
  · exact .inl (.inr h1)
  · exact .inr h1

omit hx in
/-- A byte of the window is one of the job's. -/
theorem win_rs {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : InRegions x.rs p :=
  ⟨winRegion x.w x.n x.gp.held, by simp [GArgs.rs, gaJobRs], hp⟩

theorem Ok.win_rsI {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : ¬ InRegions x.rsI p :=
  fun h ↦ hx.geo.apart p h hp

theorem Ok.win_nw : x.w.toNat + 8 * x.len ≤ 2 ^ 64 := hx.geo.noWrap _ List.mem_cons_self

theorem Ok.win_mapped : Mapped x.m0.dmem x.w (8 * x.len) := hx.inv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem Ok.rsI_nw {r : BitVec 64 × Nat} (hr : r ∈ x.rsI) : NoWrap r.1 r.2 :=
  hx.geo.noWrap r (List.mem_cons_of_mem _ hr)

theorem Ok.rsI_stack {p : BitVec 64} (hp : InRegions x.rsI p) : ¬ scratchRet x.m0 x.S p :=
  fun hs ↦ hx.stackJ p hs (rsI_rs hp)

theorem Ok.win_stack {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : ¬ scratchRet x.m0 x.S p :=
  fun hs ↦ hx.stackJ p hs (win_rs hp)

/-- A byte of the claim's stack is no GOT slot's byte. -/
theorem Ok.stack_got {p : BitVec 64} (hp : scratchRet x.m0 x.S p) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : gotAddr l + BitVec.ofNat 64 i ≠ p :=
  fun he ↦ (hx.offRt p (.inr hp)).2.1 l hl i hi (inRange_one.mpr he)

/-- A byte of the job's bytes is no GOT slot's byte. -/
theorem Ok.rs_got {p : BitVec 64} (hp : InRegions x.rs p) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : gotAddr l + BitVec.ofNat 64 i ≠ p :=
  fun he ↦ (hx.offRt p (.inl hp)).2.1 l hl i hi (inRange_one.mpr he)

/-! ## The scratch's kit -/

/-- **The scratch's facts of the claim** (`ScrCtx.Ok`). -/
theorem Ok.scr : x.scr.Ok := by
  have hS := hx.S_le; have hr := hx.rsp_lt; have hc := hx.sc
  have hfb : (rspOf x.m0 - 512#64).toNat = (rspOf x.m0).toNat - 512 := hx.rsp_sub (n := 512) (by omega)
  have hlo : x.scr.lo.toNat = (rspOf x.m0).toNat - 512 - (x.Sc + 56) := by
    show (rspOf x.m0 - 512#64 - BitVec.ofNat 64 (x.Sc + 56)).toNat = _
    have : x.Sc + 56 < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, hfb]
    omega
  refine ⟨⟨hx.stackOk, hx.rtAt.1, hx.rtAt.2.1, fun p hp ↦ (hx.offRt p (.inr hp)).1, hx.rtAt.2.2,
    fun l hl i hi hp ↦ (hx.offRt _ (.inr hp)).2.1 l hl i hi (inRange_one.mpr rfl)⟩, hx.tls, hx.T_pos,
    fun i hi p hin hp ↦ (hx.offRt p (.inr hp)).2.2 i hi hin, fun p hp ↦ ?_, ?_, ?_, fun p hp ↦ ?_,
    fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  · -- the thread's scratch is apart from the GOT slots: its cell by `CellsGot`, its lines a live block
    rcases hp with hp | hp
    · exact hx.cellGot.at_byte hp
    · obtain ⟨e, hi⟩ := inRange_base hp
      have hpos : 0 < (x.lines 0).2 := by
        rcases Nat.eq_zero_or_pos (x.lines 0).2 with h' | h'
        · have hi' : (p - (x.lines 0).1).toNat < lineBytes * (x.lines 0).2 := hi
          rw [h'] at hi'; omega
        · exact h'
      have hlive := (hx.tls 0 hx.T_pos).2.1 hpos
      intro s hs k hk he
      refine hx.rtAt.2.2.2.1 _ hlive s hs k hk ?_
      rw [inRange_one] at he
      rw [he]
      exact hp
  · show x.Sc + 56 ≤ (rspOf x.m0 - 512#64).toNat
    omega
  · show (rspOf x.m0 - 512#64).toNat + 8 ≤ 2 ^ 64
    omega
  · have hp' : InRange x.scr.lo (x.Sc + 56 + 8) p := hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hlo] at hp'
    show scratchRet x.m0 x.S p
    rw [hx.scratchRet_iff]
    omega

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
