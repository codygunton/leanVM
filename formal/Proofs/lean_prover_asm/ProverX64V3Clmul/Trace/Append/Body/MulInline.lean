module

public import ProverX64V3Clmul.Trace.Append.Body.MulPub
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XLoop

/-!
# The `MUL` table's inline path (x86-64)

With fewer than two tasks or threads (`MInline`, `.LBB507_172`), `RowSet::append` runs the `MUL` dispatch's closure inline:
blocks 203 to 212 (`mulLoopSeg`). They are the `XOR` table's blocks 74 to 83 (`xLoopSeg`) instruction for instruction; only the
labels differ: the loop's own (inside the segment, through its jump table), the end `.LBB507_203` for `.LBB507_95` and the three
panics `.LBB507_652`, `_651`, `_650` for `_649`, `_648`, `_647` (`mulRelabel`). So `mulLoopCode : XLoopCode mulLoopSeg mulRelabel`
(`XLoop.lean`, where the `XOR` walks' states unfold: the `MUL` walks are the `XOR` walks with these labels), and the `XOR` table's
loop proof (`xl_loop_of`) is the `MUL` table's: there is no second copy of it.

- `mul_inline_entry` (blocks 203 and 204, `wMlIn`): the task count (R15) tested; with none, to `.LBB507_203` (`XDoneL`), else
  RAX the environment (`F + 136`, the word at `F + 96`), RDI `0`, to task `0`'s head (`XOuter`, `.LBB507_175`). No memory written.
- `mul_inline_loop`: then every task's rows written (`xl_loop_of`), to `.LBB507_203`, `MUL`'s `IN_TASK` clear (`movb $0, (%rax)`,
  the analogue of `.LBB507_95`), which is not here. `IN_TASK` is still `1` there: the loop writes rows and the spill slot only.

WHAT IS NOT HERE (the first unsupported case). The loop takes the job's invariant at `MInline`'s memory for the `MUL` table's
layout `L` (`XCtx L F md`, with `L.e = F + 136`, R15 the task count `L.n`, `IN_TASK` off the rows, `OffRows`). For `XOR` it is
`XHead.ctx` (with `XHead.rowLive` and `XHead.itOff`), from `XHead`, which carries the tasks' loop's end (`LoopRt`, `TFrame`,
`DoneAt`), the resize and the copy (`AState`, `DstOk`) and the job's words. `MUL`'s chain keeps only the resize's and the copy's
state to `MPubAt` (`MJob`, `MJobW`); the tasks' loop's facts (`TEnd`'s `LoopRt`, `TFrame` and `DoneAt` at `MulEndAt`) are dropped
at `mul_rstart`/`mul_to_job`. They are the premises `hctx`, `he`, `hn`, `hoff` of `mul_inline_loop`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The entry of the `MUL` table's inline path, blocks 203 and 204: to the tasks' loop's head or its end. -/
def mulInSeg : List Directive := b203 ++ b204

theorem mulInSeg_in_code : mulInSeg.IsInfixAt code b203Offset :=
  isInfixAt_append_of' b203_in_code b203_next b204_in_code

theorem mulInSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulInSeg (K + b203Offset) :=
  Placed.infix hp mulInSeg_in_code (append_ne_nil (ne_nil_of_length b203_length (by decide)))

end

set_option Elab.async false

sym_walk wMlIn := run mulInSeg (jumpTable mulInSeg) [] 0 xinS

public section

section
variable [Host]

/-- **The entry of the `MUL` table's inline path** (x86-64): from `MInline` (`.LBB507_172`), for a layout `L` whose environment is
`F + 136` and whose task count is R15's, the code tests the task count: with none, to `.LBB507_203` (`XDoneL`, no row written);
else to task `0`'s head (`XOuter`), from the memory there. No memory is written; no contract is called. -/
theorem mul_inline_entry {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : MInline K0 rt S m0 K X T st) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ (0 < L.n ∧ XOuter (K0 + b203Offset) L X.F st.data 0 st') ∨
      (L.n = 0 ∧ XDoneL ".LRowSetAppend_203" L X.F st.data st')) st := by
  obtain ⟨hpc, -, s, hj, -, hrsp, hdf, -, -, -, hk, hsame, -⟩ := hs
  obtain ⟨-, σ, hc, cp, dp, dJ, hsA, -, hkJ, -, hw, -⟩ := hj
  have hp : Placed mulInSeg (K0 + b203Offset) := mulInSeg_placed hcode
  have hw96 : WordAt st.data.dmem (slot X.F 96) 8 (slot X.F 136).toNat := hw.data.of_agree fun i hi ↦
    hsame _ fun hin ↦ hitLow ((eq_of_inRange_one hin) ▸ slot_range_low hF (by omega) (inRange_off0 hi (by decide)))
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hk _ (hkJ _ (hsA.rs.lowOk _ (frame_low hF hi)).1), hF.noWrap⟩,
      trivial⟩ ?_
    intro r' r'' b b' n n' hr _ h1 _
    have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env xinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have c_n : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval env = decide (L.n = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = _
    rw [hn]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hn64 (by decide)
  have hpc0 : st.pc = Host.addrOf (K0 + b203Offset + 0) := hpc.trans (hp.label rfl)
  -- Memory as at the entry: the tasks before `0` written, none.
  have hmem : ∀ {d : MachineData}, d.dmem = st.data.dmem → ∀ t, t = 0 →
      Kept st.data.dmem d.dmem ∧ MemAt (xSpillM X.F st.data) 16 (doneTo .drow L 0 t 0 st.data.dmem) d.dmem := by
    intro d hdm t ht0
    subst ht0
    refine ⟨fun p hp ↦ by rw [hdm]; exact hp, fun q _ ↦ ?_⟩
    rw [hdm, show doneTo .drow L 0 0 0 st.data.dmem = st.data.dmem by simp [doneTo]]
  refine walk_then hp wMlIn hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have h0 : L.n = 0 := of_decide_eq_true hc1
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) L.n h0
    exact .done _ (.inr ⟨h0, hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, g1, g2⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have hrax : reg d .rax = L.e := by
      have hL : env.load 0 104 8 = slot X.F 136 := by
        rw [frame_load (env := env) rfl rfl hw96, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ((hm'.regs .rax (.load 0 104 8) rfl).trans hL).trans he.symm
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) 0 rfl
    exact .done _ (.inl ⟨Nat.pos_of_ne_zero (of_decide_eq_false hc1),
      hpc'.trans ((mulLoopSeg_placed hcode).label rfl),
      ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, hrax, hm'.regs .rdi (.lit 0) rfl,
        (hm'.regs .r15 _ rfl).trans hn⟩, g1, g2⟩)

/-- **The `MUL` table's inline path** (x86-64): from `MInline` (`.LBB507_172`), for a layout `L` that meets the inline loop's
context at the memory there (`XCtx`), its environment `F + 136`, its task count R15's and `IN_TASK` off its rows, every task's
rows written, to `.LBB507_203` (`XDoneL`, before `MUL`'s `IN_TASK` clear), `IN_TASK` still `1`. No contract is called. -/
theorem mul_inline_loop {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : MInline K0 rt S m0 K X T st) (hctx : XCtx L X.F st.data) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) (hoff : OffRows .drow L X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ XDoneL ".LRowSetAppend_203" L X.F st.data st' ∧
      WordAt st'.data.dmem X.tls 1 1) st := by
  have hit1 : WordAt st.data.dmem X.tls 1 1 := by
    obtain ⟨-, -, _, -, -, -, -, -, -, -, -, -, h1⟩ := hs
    exact h1
  -- `IN_TASK` off the spill slot and the rows: as at `MInline`.
  have keep : ∀ {d : DataMem} {t : Nat}, MemAt (xSpillM X.F st.data) 16 (doneTo .drow L 0 t 0 st.data.dmem) d →
      WordAt d X.tls 1 1 := fun hm ↦ hit1.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero, hm X.tls fun hsc ↦ hitLow (slot_range_low (o := 32) (n := 24) hF (by omega)
      (inRange_le (N := 24) (xSpillM_scratch.mp hsc) (by omega)))]
    exact doneTo_out hctx.hc hoff 0 _ 0 st.data.dmem
  refine (mul_inline_entry hcode hF hitLow hs he hn hn64).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpos, h1⟩ | ⟨-, h1⟩
  · refine (xl_loop_of (mulLoopSeg_placed hcode) mulLoopCode hctx hn64 hpos h1).mono fun st' h' ↦ ?_
    rw [mulRelabel_end] at h'
    exact ⟨h', keep h'.2.2.2.2⟩
  · exact .done _ ⟨h1, keep h1.2.2.2.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_inline_entry
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_inline_loop
