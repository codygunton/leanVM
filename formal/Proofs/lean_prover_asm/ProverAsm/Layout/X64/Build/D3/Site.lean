module

public import ProverAsm.Layout.X64.Build.D3.Job
public import ProverAsm.Layout.X64.Build.D3.Head
public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Runtime.RtCuts
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.Realize
public import ProverAsm.Heavy
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Layout.X64.Build.D1Head
public import ProverX64V3Clmul.Pool.FinishCall.Window

/-!
# The dispatch D3 of the build: from S3's end (1856) to S4's start (2009) (x86-64)

- `At3`: the state at 1856, as S3 leaves it.
- `End3`: the state at 2009: the runtime at `σ1` and the workers' lines at `l1`, the column `witness::run`'s, every
other byte that the build may use as at 1856, but `IN_TASK`, which is set, and the frame's bytes `wr3`.
- `run_site`: from the one to the other, or to a stop (`FailStop`, where the allocator fails), on both paths: the
dispatch (`Disp.site_run`), and the claim of all tasks on the build's own thread (`ClaimRunAlloc.lone`).
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Witness.X64.Tramp.Run (RunEnv run_claim)

@[expose] public section

/-- The frame's bytes that D3 writes (offset, size). -/
def wr3 : List (Nat × Nat) := headR ++ site3.frW

/-- **S3's end** (1856): the job's column `col` (`50` slots of `2 ^ nLog` words), its inputs at `inp` and the padding
lanes at `pad` (made only when a task is past the inputs). -/
structure At3 [Host] (cold : Option Nat) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState)
    (inp col pad : BitVec 64) (nInputs nLog padLen : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 1856)
  rsp : rspOf s.data = rspOf m0
  df : s.data.df = false
  rax : reg s.data .rax = rspOf m0 + 304#64
  rbx : (reg s.data .rbx).toNat = 2 ^ nLog / 512
  rbp : (reg s.data .rbp).toNat = 2 ^ nLog
  r12 : (reg s.data .r12).toNat = nInputs
  r15 : (reg s.data .r15).toNat = (nInputs + 511) / 512
  past : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ s.data
  taskW : WordAt s.data.dmem (rspOf m0 + 128#64) 8 it.toNat
  clear : WordAt s.data.dmem it 1 0
  colW : WordAt s.data.dmem (rspOf m0 + 1680#64) 8 col.toNat
  inpW : WordAt s.data.dmem (rspOf m0 + 912#64) 8 inp.toNat
  depth : WordAt s.data.dmem (rspOf m0 + 304#64) 8 12
  padW : WordAt s.data.dmem (rspOf m0 + 848#64) 8 pad.toNat
  lenW : WordAt s.data.dmem (rspOf m0 + 856#64) 8 padLen
  nine : 9 ≤ nLog
  colNoWrap : NoWrap col (8 * (50 * 2 ^ nLog))
  colB : ∀ q, InRange col (8 * (50 * 2 ^ nLog)) q → JobByte S σ0 T pool wp cell sc m0 l σ s.data q ∧
      LooseF σ0 T sc fr m0 q
  inpNoWrap : NoWrap inp (200 * nInputs)
  inpB : ∀ q, InRange inp (200 * nInputs) q → JobByte S σ0 T pool wp cell sc m0 l σ s.data q ∧ ¬ InRange (rspOf m0) 2888
      q ∧ q ≠ it ∧
    ¬ InRange col (8 * (50 * 2 ^ nLog)) q
  padB : (nInputs + 511) / 512 < 2 ^ nLog / 512 → padLen = 512 * 50 ∧ NoWrap pad (8 * padLen) ∧
    Apart col (8 * (50 * 2 ^ nLog)) pad (8 * padLen) ∧
    ∀ q, InRange pad (8 * padLen) q → JobByte S σ0 T pool wp cell sc m0 l σ s.data q ∧ LooseF σ0 T sc fr m0 q
  padNe : (nInputs + 511) / 512 < 2 ^ nLog / 512 → pad ≠ 0
  padIn : (nInputs + 511) / 512 < 2 ^ nLog / 512 →
    (env3 (rspOf m0) inp col pad nInputs nLog padLen).PadIn s.data.dmem

/-- **S4's start** (2009), from the state `s` at 1856. -/
structure End3 [Host] (cold : Option Nat) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState)
    (inp col : BitVec 64) (nInputs nLog : Nat) (s : MachineData) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2009)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  r13 : reg st.data .r13 = reg s .r13
  r14 : reg st.data .r14 = BitVec.ofNat 64 (wordOf s.dmem (rspOf m0 + 224#64) 8)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (wordOf s.dmem (rspOf m0 + 160#64) 8)
  past : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l1 fr Ex σ1 st.data
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live ∧ ∀ i < T, b ≠ lineBlock (l1 i)
  task : WordAt st.data.dmem it 1 1
  /-- `slots`' capacity word, that the head writes: no buffer to give back. -/
  tag : WordAt st.data.dmem (rspOf m0 + 2192#64) 8 (2 ^ 64 - 1)
  mapped : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → (st.data.dmem.get? q).isSome
  same : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → ¬ InRange col (8 * (50 * 2 ^ nLog)) q → q ≠ it →
    (∀ w ∈ wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q) → st.data.dmem.get? q = s.dmem.get? q
  column : ∀ q, InRange col (8 * (50 * 2 ^ nLog)) q →
    st.data.dmem.get? q = some (runVal ⟨nLog, 12⟩ col (decodeInputs inp nInputs s.dmem) q)

end

public section

variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {inp col pad : BitVec 64}
  {nInputs nLog padLen : Nat} {s : MachineState}

omit [Host] in
/-- **`IN_TASK`'s byte** is one that a job may use. -/
theorem inTask_job [Kraken.Labels] {d : MachineData} (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) :
    JobByte S σ0 T pool wp cell sc m0 l σ d (tb + addrOf inTaskDtpoffLabel) := by
  have hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by unfold InRange; simp
  obtain ⟨-, h2, h3⟩ := P.inTask h hS8 hq
  refine ⟨h3, fun hb ↦ (pool_byte h hb).2.2.2.1 hq, P.offRt (fun hx ↦ (frame_firm h hS8 (.inr hq)).2
      (loose_mono P.sub hx)) h2 fun hr ↦
    h.scratchPre _ hr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right
        _ List.mem_cons_self))), hq⟩,
    fun hx ↦ Fragment.not_scratchRet_of_offStack h.rtPre.1 (h.read (List.mem_append_right _ List.mem_cons_self)).1 hq
        ?_⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
  omega

end

end ProverAsm.Layout.X64.Build.D3
