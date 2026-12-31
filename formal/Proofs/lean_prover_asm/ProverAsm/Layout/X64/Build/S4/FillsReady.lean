module

public import ProverAsm.Layout.X64.Build.S4.Fills

/-!
# The walk of the tables' fills, from `BuildPre` for a pool that is ready (x86-64)

`FillsRun` starts from `BuildPreAt` and from `At2009`, which also speak of a pool that is not set up (`cold`). Here is
the case of a pool that is ready, on the frozen `BuildPre`:

- `FillsRunPre`: `FillsRun` from `BuildPre`, with `At2009` at `none`. `fills_run_of_pre` proves it.
- `Ready.At2009`, `Ready.BackF` and what they name: the same facts without `cold`, each written out. `Ready.at2009_iff`
  and `Ready.backF_iff`: at `none`, `At2009` and `BackF` say the same as these.
- `Ready.FillsRun`: the walk on these definitions alone. `fills_run_of_ready` proves it.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
  ProverAsm.Layout.X64.Build.Back
open ProverAsm.Layout.X64.Build.Disp (JobByte)
open ProverAsm.Layout.X64.Build.S4 (FillsCode)
open ProverAsm.Layout.X64.Build.D3 (env3 wr3)
open ProverAsm.Witness.X64.Tramp.Run (RunEnv)

@[expose] public section

/-- **The tables' fills** (S4, 2009 to 2126) from `BuildPre`: `FillsRun` for a pool that is ready. -/
def FillsRunPre [Host] (Stp : MachineState → Prop) (rt : Runtime) (S cd : Nat) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) : Prop :=
  ∀ Q σ0 a m0 st, (∃ κ, a.mem.len = 2 ^ κ) → TausFit a.layout → StopOk Stp a →
    BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 →
      Build.At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0
      st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ g, AtT cd m0 c2126 (Back.BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st') st

namespace Ready

/-! ## The facts for a pool that is ready, written out -/

/-- **The runtime and the pool at a later point `d`**, with the runtime at `σ` and the workers' lines `l`, from the
start `m0`. -/
structure PastL [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState)
    (d : MachineData) : Prop where
  rt : DispatchRt rt σ0 σ pool wp cell T sc a.taken l m0 d
  live : ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ fr → b ∈ σ.live
  own : ∀ q, σ.own q → LooseF σ0 T sc fr m0 q
  lines : ∀ i < T, ∀ q, InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → LooseF σ0 T sc fr m0 q
  new : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → LooseF σ0 T sc fr m0 q
  hole : HoleKept m0 d
  kept : KeptOff (LooseF σ0 T sc fr m0) m0.dmem d.dmem
  since : 2 ≤ T → CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ l d.dmem
  same : SameOutside m0.dmem d.dmem fun q ↦ DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨
      InRange it 1 q ∨ InRegions fr q ∨ Ex q
  sub : ∀ b ∈ fr, b ∈ a.taken
  tab : ∀ q, Ex q → TabB q

/-- **The facts with `build`'s windows**: `wins` are `split_stack`'s, `q_keccak`'s window (at ghost 204) holds the
states; `X` says more. -/
def PV [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (X : RtState → BufAddrs → Bufs → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ ∃ b wins,
    splitStack (bufs0 (g 94).toNat (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧ wins.size = nCols ∧
    qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len ∧ g 204 = g 95 + BitVec.ofNat 64
        (8 * (wins.getD 5 Win.empty).off) ∧
    ∃ σ ba, PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ d ∧
      BufMem σ0 m0 a g ba b (spareWindows (winsV (stepsOf a) wins) (wins.getD 5 Win.empty) (stepsOf a)) σ d ∧ X σ ba b d

/-- **The facts at D3's start**: `build`'s windows, the rows' numbers, the padding `Vec`: none (its capacity's word
`-1`), or `PadAt` with its pointer for D3 (ghost 209) and in R13 (ghost 211). -/
def PD [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L, RowsAt a L g ∧ (g 206 = BitVec.allOnes 64 ∧ ¬ Past3 a L ∧ PV rt S σ0 T pool wp cell sc a cd tb m0 noX g d ∨
    (g 209 = g 207 ∧ g 211 = g 207) ∧ Past3 a L ∧ PV rt S σ0 T pool wp cell sc a cd tb m0 (PadAt σ0 T sc m0 g) g d)

/-- The padding lanes that a claim of `run` reads, when a block of the column is past the inputs. -/
def PadIn (e : RunEnv) (d : DataMem) : Prop :=
  e.written < e.nBlocks → ∀ s < e.slots, ∀ i < 512,
    WordAt d (e.pad + BitVec.ofNat 64 (8 * (512 * s + i))) 8
      ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto e.shape.depth #[] none
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col (s * 512 + i)).toNat

/-- **S3's end** (1856): the job's column `col` (`50` slots of `2 ^ nLog` words), its inputs at `inp` and the padding
lanes at `pad` (made only when a task is past the inputs). -/
structure At3 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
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
  past : PastL rt S σ0 T pool wp cell sc a it m0 l fr Ex σ s.data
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
  padIn : PadIn (env3 (rspOf m0) inp col pad nInputs nLog padLen) s.data.dmem

/-- **S4's start** (2009), from the state `s` at 1856. -/
structure End3 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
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
  past : PastL rt S σ0 T pool wp cell sc a it m0 l1 fr Ex σ1 st.data
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live ∧ ∀ i < T, b ≠ lineBlock (l1 i)
  task : WordAt st.data.dmem it 1 1
  /-- `slots`' capacity word, that the head writes: no buffer to give back. -/
  tag : WordAt st.data.dmem (rspOf m0 + 2192#64) 8 (2 ^ 64 - 1)
  mapped : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → (st.data.dmem.get? q).isSome
  same : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → ¬ InRange col (8 * (50 * 2 ^ nLog)) q → q ≠ it →
    (∀ w ∈ wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q) → st.data.dmem.get? q = s.dmem.get? q
  column : ∀ q, InRange col (8 * (50 * 2 ^ nLog)) q →
    st.data.dmem.get? q = some (runVal ⟨nLog, 12⟩ col (decodeInputs inp nInputs s.dmem) q)

/-- **D3's site is done** (`st`, 2009), from the cut `s` at 1856 with the ghosts `g`: S3's facts `PD` at `s`, and `End3`
from `s`. -/
def JoinedAt [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (s st : MachineState) : Prop :=
  ∃ L σ σ1 l1, AtT cd m0 c1856 (PD rt S σ0 T pool wp cell sc a cd tb m0) g s ∧ RowsAt a L g ∧
    PV rt S σ0 T pool wp cell sc a cd tb m0 (fun σ' ba b d ↦ σ' = σ ∧ S3.Pad3 σ0 T sc m0 a L g σ' ba b d) g s.data ∧
    At3 cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ a.blocksBuf
        (g 204) (g 209)
      a.blocks.size L (g 208).toNat s ∧
    End3 cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ a.blocksBuf
        (g 204)
      a.blocks.size L s.data σ1 l1 st

/-- **The state after D3's site** (2009), or a stop in `Stp`. The committed stack's length and address at 1856 are `Q`.
-/
def At2009 [Host] (Stp : MachineState → Prop) (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat)
    (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  Stp st ∨ ∃ g s, (g 94, g 95) = Q ∧ JoinedAt rt S σ0 T pool wp cell sc a cd tb m0 g s st

/-- **The facts of the back part's cuts**, with the fills `F` done after the tables', the blocks `fr` given back. -/
structure BackF [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (F : Array Win → Bufs → Bufs) (fr : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  base : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d
  /-- The stack's length and address are those of `Q`, so the buffer is the one of 1856. -/
  sbuf : (g 94, g 95) = Q
  rows : g 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size)
  ex : ∃ wins b l σ ba, ModelAt a (g 94).toNat wins b ∧
    PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d ∧
    (∀ x ∈ blocksE g ba b, ∀ i < T, x ≠ lineBlock (l i)) ∧ BufMem σ0 m0 a g ba (F (winsB a wins) b) (winsB a wins) σ d

/-- **The tables' fills** (S4, 2009 to 2126), from D3's end to the facts that the back part starts from, or to a stop
in `Stp`, on the facts for a pool that is ready. -/
def FillsRun [Host] (Stp : MachineState → Prop) (rt : Runtime) (S cd : Nat) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) : Prop :=
  ∀ Q σ0 a m0 st, (∃ κ, a.mem.len = 2 ^ κ) → TausFit a.layout → StopOk Stp a →
    BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 →
      At2009 Stp Q rt S σ0 T pool wp cell sc a cd tb m0
      st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ g, AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st') st

end Ready

end

public section

namespace Ready

/-! ## The same as at `none` -/

section
variable [Host] {Stp : MachineState → Prop} {Q : BitVec 64 × BitVec 64} {rt : Runtime} {S : Nat} {σ0 σ σ1 : RtState}
  {T : Nat} {pool wp cell tb it inp col pad : BitVec 64} {sc : Scratches} {a : BuildArgs} {cd k : Nat}
  {m0 d : MachineData} {l l1 : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
  {X : RtState → BufAddrs → Bufs → MachineData → Prop} {g : Nat → BitVec 64} {nInputs nLog padLen : Nat}
  {s st : MachineState} {F : Array Win → Bufs → Bufs}

theorem pastL_iff : PastLAt none rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d ↔
    PastL rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d :=
  ⟨fun h ↦ ⟨h.rt, h.live, h.own, h.lines, h.new, h.hole, h.kept, h.since, h.same, h.sub, h.tab⟩,
    fun h ↦ ⟨h.rt, h.live, h.own, h.lines, h.new, h.hole, h.kept, h.since, h.same, h.sub, h.tab⟩⟩

theorem pv_iff : S3.PV none rt S σ0 T pool wp cell sc a cd tb m0 X g d ↔
    PV rt S σ0 T pool wp cell sc a cd tb m0 X g d := by
  unfold S3.PV PV
  simp only [pastL_iff]
  exact Iff.rfl

theorem pd_iff : S3.PD none rt S σ0 T pool wp cell sc a cd tb m0 g d ↔
    PD rt S σ0 T pool wp cell sc a cd tb m0 g d :=
  exists_congr fun _ ↦ and_congr Iff.rfl (or_congr (and_congr Iff.rfl (and_congr Iff.rfl pv_iff))
    (and_congr Iff.rfl (and_congr Iff.rfl pv_iff)))

theorem pd_eq : S3.PD none rt S σ0 T pool wp cell sc a cd tb m0 = PD rt S σ0 T pool wp cell sc a cd tb m0 :=
  funext fun _ ↦ funext fun _ ↦ propext pd_iff

theorem at3_iff : D3.At3 none k rt S σ0 T pool wp cell sc a it m0 l fr Ex σ inp col pad nInputs nLog padLen s ↔
    At3 k rt S σ0 T pool wp cell sc a it m0 l fr Ex σ inp col pad nInputs nLog padLen s :=
  ⟨fun h ↦ ⟨h.pc, h.rsp, h.df, h.rax, h.rbx, h.rbp, h.r12, h.r15, pastL_iff.1 h.past, h.taskW, h.clear, h.colW, h.inpW,
      h.depth, h.padW, h.lenW, h.nine, h.colNoWrap, h.colB, h.inpNoWrap, h.inpB, h.padB, h.padNe, h.padIn⟩,
    fun h ↦ ⟨h.pc, h.rsp, h.df, h.rax, h.rbx, h.rbp, h.r12, h.r15, pastL_iff.2 h.past, h.taskW, h.clear, h.colW, h.inpW,
      h.depth, h.padW, h.lenW, h.nine, h.colNoWrap, h.colB, h.inpNoWrap, h.inpB, h.padB, h.padNe, h.padIn⟩⟩

theorem end3_iff : D3.End3 none k rt S σ0 T pool wp cell sc a it m0 l fr Ex σ inp col nInputs nLog d σ1 l1 st ↔
    End3 k rt S σ0 T pool wp cell sc a it m0 l fr Ex σ inp col nInputs nLog d σ1 l1 st :=
  ⟨fun h ↦ ⟨h.pc, h.rsp, h.df, h.r13, h.r14, h.r15, pastL_iff.1 h.past, h.live, h.task, h.tag, h.mapped, h.same,
      h.column⟩,
    fun h ↦ ⟨h.pc, h.rsp, h.df, h.r13, h.r14, h.r15, pastL_iff.2 h.past, h.live, h.task, h.tag, h.mapped, h.same,
      h.column⟩⟩

theorem joinedAt_iff : Build.JoinedAt none rt S σ0 T pool wp cell sc a cd tb m0 g s st ↔
    JoinedAt rt S σ0 T pool wp cell sc a cd tb m0 g s st := by
  unfold Build.JoinedAt JoinedAt
  rw [pd_eq]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr pv_iff (and_congr at3_iff end3_iff)))

/-- **`At2009` at `none`** is the state after D3's site for a pool that is ready. -/
theorem at2009_iff : Build.At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st ↔
    At2009 Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st :=
  or_congr Iff.rfl (exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl joinedAt_iff)

/-- **`BackF`** is the facts of the back part's cuts for a pool that is ready. -/
theorem backF_iff : Back.BackF Q rt S σ0 T pool wp cell sc a cd tb m0 F fr g d ↔
    BackF Q rt S σ0 T pool wp cell sc a cd tb m0 F fr g d := by
  constructor
  · rintro ⟨h1, h2, h3, wins, b, l, σ, ba, hM, hP, hx⟩
    exact ⟨h1, h2, h3, wins, b, l, σ, ba, hM, pastL_iff.1 hP, hx⟩
  · rintro ⟨h1, h2, h3, wins, b, l, σ, ba, hM, hP, hx⟩
    exact ⟨h1, h2, h3, wins, b, l, σ, ba, hM, pastL_iff.2 hP, hx⟩

theorem backF_eq : Back.BackF Q rt S σ0 T pool wp cell sc a cd tb m0 F fr =
    BackF Q rt S σ0 T pool wp cell sc a cd tb m0 F fr :=
  funext fun _ ↦ funext fun _ ↦ propext backF_iff

end

end Ready

/-! ## The walk -/

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S cd T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches}

/-- `BuildPre` gives the start of `FillsRun`. -/
theorem FillsRun.pre (h : FillsRun Stp rt S cd T pool wp cell tb sc) : FillsRunPre Stp rt S cd T pool wp cell tb sc :=
  fun Q σ0 a m0 st hm ht hs hp hst ↦ h rt Q σ0 a m0 st hm ht hs hp.held.2 hp.held.1 hst

/-- The walk on the facts written out is the walk from `BuildPre`. -/
theorem fillsRunPre_iff : FillsRunPre Stp rt S cd T pool wp cell tb sc ↔
    Ready.FillsRun Stp rt S cd T pool wp cell tb sc := by
  unfold FillsRunPre Ready.FillsRun
  simp only [Ready.at2009_iff, Ready.backF_eq]

end

end

public section

/-- **2009 to 2126 from `BuildPre`**, from placed code and the contracts at one runtime. -/
theorem fills_run_of_pre [Host] {cd : Nat} (hp : Placed code cd) (hc : FillsCode) (Stp : MachineState → Prop)
    {rt : Runtime} {S Sr Sc Sd Sf T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    (hSr : Sr + 72464 ≤ Sf) (hSc : Sc + 520 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ Sf) (hSf : Sf + 8 ≤ S)
    (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSj : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSk : rt.budget + 8 + 51600 ≤ Sd)
    (hSp : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) (hSl : 56 + 51600 ≤ Sd)
    (hfree : FreeSpec rt Sr) (hcal : CallocSpec rt Sc) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell sc.off) :
    FillsRunPre Stp rt S cd T pool wp cell tb sc :=
  (S4.fills_run_of hp hc Stp hSr hSc hSd hSf hSs hSe hSj hSa hSk hSp hSl hfree hcal hmc htls hplt hmem hdr).pre

/-- **2009 to 2126**, on the facts for a pool that is ready, written out. -/
theorem fills_run_of_ready [Host] {cd : Nat} (hp : Placed code cd) (hc : FillsCode) (Stp : MachineState → Prop)
    {rt : Runtime} {S Sr Sc Sd Sf T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    (hSr : Sr + 72464 ≤ Sf) (hSc : Sc + 520 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ Sf) (hSf : Sf + 8 ≤ S)
    (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSj : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSk : rt.budget + 8 + 51600 ≤ Sd)
    (hSp : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) (hSl : 56 + 51600 ≤ Sd)
    (hfree : FreeSpec rt Sr) (hcal : CallocSpec rt Sc) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell sc.off) :
    Ready.FillsRun Stp rt S cd T pool wp cell tb sc :=
  fillsRunPre_iff.1 (fills_run_of_pre hp hc Stp hSr hSc hSd hSf hSs hSe hSj hSa hSk hSp hSl hfree
    hcal hmc htls hplt hmem hdr)

end

#guard_axioms fills_run_of_pre
#guard_axioms fills_run_of_ready
#guard_axioms Ready.at2009_iff
#guard_axioms Ready.backF_iff

end ProverAsm.Layout.X64.Build
