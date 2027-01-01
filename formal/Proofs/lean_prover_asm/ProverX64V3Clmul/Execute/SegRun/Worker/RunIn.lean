module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Inv
public import ProverX64V3Clmul.Execute.SegRun.Worker.WalkIn
public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import ProverAsm.Runtime.X64.CallRule

/-!
# The segment worker under a run (x86-64): the bytes that it takes

`On ρ c`: the worker's call `c` in the run `ρ` (`RunCfg`): its stack, what it reads and what it writes are the run's bytes; the shared g-power table's blocks may
be frozen. `On.malloc`, `On.calloc`, `On.free`, `On.memcpy`: the C library's contracts at the worker's runtime. `On.kept`: a call into the runtime keeps the claim's
memory (`RunCfg.Full`).

`OwnE`, `ArgsE`, `OutDropE`: `Prediction::own`, `Prediction::args` and the output's drop under `ρ`, with the bytes that each takes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region BlocksLive LiveSwap)
open ProverAsm.Model.Execute (GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk (Reads Owns Has FrozenIsTable has_live thaw_of)

@[expose] public section

/-- **The sizes at the worker's call**, by which its panics and the walk's do not occur. -/
structure Fits {T : Type} (c : Call T) : Prop where
  /-- Fewer than `2 ^ 60` cursors or steps: their `Vec`s are live blocks (`LiveMapped`), so `capacity_overflow` does not occur. -/
  few : min c.p.at2.cursors.length c.p.dcur.length < 2 ^ 60
  /-- The worker's copy of the run's streams has the plan's streams. -/
  streams : c.plan.streams.size ≤ min c.s.2.1.streams.size (min c.p.at2.cursors.length c.p.dcur.length)
  /-- The copy has the stream that the loop pops. -/
  stream : c.p.stream < min c.s.2.1.streams.size (min c.p.at2.cursors.length c.p.dcur.length)

/-- **The worker's call `c` in the run `ρ`** (see the module's docstring). -/
structure On [Host] {T : Type} (ρ : RunCfg) (c : Call T) : Prop where
  ok : ρ.Ok
  full : ρ.Full
  rt : c.rt = ρ.rt
  budget : c.rt.budget ≤ c.S
  stk : ∀ q, scratchRet c.m0 (c.S + workerFrame) q → ρ.Stk q
  reads : Reads ρ (InRegions c.reads)
  shared : Reads ρ c.K.reads
  /-- The streams' names are short, if the run needs it. -/
  names : SegWalk.AnyStop ρ ∨ ∀ i < c.s.2.1.streams.size, SegWalk.NameFew c.m0.dmem (c.hs.ptr + BitVec.ofNat 64 (40 * i))
  /-- The slots and the segments' own cells. -/
  own : Owns ρ c.W
  /-- The cells that the segments read. -/
  cells : ∀ cc, c.lo ≤ cc → cc < c.hi → ∀ k < pageCells * c.n, segReads (seg0 c.s c.p c.bs cc) k = true → Reads ρ (InRange (cellAddr c.pg k) cellBytes)
  ro : Reads ρ (InRegions (walkConsts ++ HashTable.poolRegions SegWalk.segConsts ++ segJtRegions))
  gtab : Reads ρ (InRange c.E.ga Hints.gpowBytes)
  gblocks : Reads ρ (InRegions (c.K.gBlocks c.m0.dmem c.E.ga c.s.1.g))
  prog : Reads ρ (InRange (c.E.pl + 72#64) 8)
  sites : ∀ prog, WordAt c.m0.dmem (c.E.pl + 72#64) 8 prog → Reads ρ (SegWalk.sitesFoot c.m0.dmem (BitVec.ofNat 64 prog))
  /-- The names in the sites are short, if the run needs it. -/
  short : ∀ prog, WordAt c.m0.dmem (c.E.pl + 72#64) 8 prog → SegWalk.Short ρ (SegWalk.sitesFoot c.m0.dmem (BitVec.ofNat 64 prog))
  /-- Frozen bytes are the g-power table's blocks, or `bounded_dlog`'s table once it is published. -/
  frozen : FrozenIsTable ρ (InRegions (c.K.gBlocks c.m0.dmem c.E.ga c.s.1.g))
  /-- The g-power table's blocks are off the worker's stack and what it writes. -/
  gOff : ∀ q, InRegions (c.K.gBlocks c.m0.dmem c.E.ga c.s.1.g) q → ¬ scratchRet c.m0 (c.S + workerFrame) q ∧ ¬ c.W q
  fits : Fits c
  /-- The streams' `Vec` is a live block (`LiveMapped`), so the copy of its streams fits. -/
  copy : 40 * c.s.2.1.streams.size < 2 ^ 63

/-! ## The callees -/

/-- **The bytes that `Prediction::own` takes**: its stack, the result to write; to read, the prediction, its cursors and steps, its constant. Nothing that it may
write is frozen. -/
structure OwnIn [Kraken.Labels] {A : Type} (ρ : RunCfg) (S : Nat) (σ : RtState) (p : Prediction A) (hc hd : VecHdr) (m : MachineData) : Prop where
  stk : ρ.OnStk (S + ownFrame) m
  out : Owns ρ (InRange (reg m .rdi) 16)
  pred : Reads ρ (InRange (reg m .rsi) predBytes)
  curs : Reads ρ (InRange hc.ptr (8 * p.at2.cursors.length))
  dcur : Reads ρ (InRange hd.ptr (8 * p.dcur.length))
  low : Reads ρ (InRange (addrOf ownLowLabel) 4)
  thaw : Thaw ρ σ (S + ownFrame) m (InRange (reg m .rdi) 16)

/-- **`Prediction::own`'s contract under the run `ρ`** (`OwnSpec`). -/
def OwnE [Host] {A : Type} (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : Prediction A) hc hd, ρ.SpecStop (Kraken.label! PredictionOwn.entryLabel) (fun m ↦ OwnPre rt S σ p hc hd m ∧ OwnIn ρ S σ p hc hd m) (OwnPost rt S σ p)

/-- **The bytes that `Prediction::args` takes**: its stack, the result to write; to read, the prediction, its arguments, the empty table and the constants. Nothing
that it may write is frozen. -/
structure ArgsIn [Kraken.Labels] (ρ : RunCfg) (S : Nat) (σ : RtState) (p : Prediction Arg) (ha : VecHdr) (m : MachineData) : Prop where
  stk : ρ.OnStk (S + Args.argsFrame) m
  out : Owns ρ (InRange (reg m .rdi) 32)
  pred : Reads ρ (InRange (reg m .rsi) predBytes)
  args : Reads ρ (InRange ha.ptr (Args.argBytes * p.args.length))
  table : Reads ρ (InRange (addrOf Args.emptyTableLabel) 32)
  consts : ∀ q ∈ Args.argsConsts, Reads ρ (InRange (addrOf q.1) 16)
  thaw : Thaw ρ σ (S + Args.argsFrame) m (InRange (reg m .rdi) 32)
  /-- Fewer than `2 ^ 60` cursors or steps, so that `capacity_overflow` does not occur. -/
  few : min p.at2.cursors.length p.dcur.length < 2 ^ 60

/-- **`Prediction::args`' contract under the run `ρ`** (`ArgsSpec`, but for the hole). -/
def ArgsE [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : Prediction Arg) hc hd ha, ρ.SpecStop (Kraken.label! PredictionArgs.entryLabel) (fun m ↦ Args.ArgsPreG rt S σ p hc hd ha m ∧ ArgsIn ρ S σ p ha m)
    (Args.ArgsPost rt S σ p)

/-- **The bytes that the output's drop takes** beside the output's blocks, which are live: its stack, the output, the static data that its tables may point to.
Nothing that it may write is frozen. -/
structure OutDropIn [Kraken.Labels] {T : Type} (ρ : RunCfg) (K : WalkKit T) (S : Nat) (σ : RtState) (bl : List Region) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  out : Owns ρ (InRange (reg m .rdi) outBytes)
  ro : Reads ρ (InRegions K.ro)
  thaw : Thaw ρ σ S m (InRegions bl)

/-- **The output's drop under the run `ρ`** (`OutDropSpec`). -/
def OutDropE [Host] {T : Type} (ρ : RunCfg) (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (g : SegOut) bl, ρ.SpecStop (Kraken.label! ExecuteRunVec2.entryLabel)
    (fun m ↦ (RtPre rt S σ m ∧ CallRule m ∧ (∃ x, OutAt m.dmem (reg m .rdi) x g) ∧
      K.Heap m.dmem (reg m .rdi) (reg m .rdi + 288#64) (reg m .rdi + 560#64) g.1 g.2.1 g.2.2 bl ∧
      BlocksLive σ m.dmem bl ∧ ProverAsm.Statement.TranscriptTier.Disjoint bl ∧ OutPlace σ m S bl) ∧ OutDropIn ρ K S σ bl m)
    (fun m m' ↦ ∃ σ', RtPostRel rt S σ σ' (InRegions bl) (InRegions bl) m m' ∧ LiveSwap σ σ' bl [] ∧ m'.df = false ∧ HoleKept m m')

end

public section

/-- A callee's effect in a run that keeps its memory. -/
theorem CallEff.full {E : Env} {Out : BitVec 64 → Prop} {m0 : MachineData} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    {Rc : BitVec 64 → Prop} {d1 d2 : MachineData} {rel : Option (BitVec 64 → Prop)} (h : CallEff E Out m0 B g' p clim Rc d1 d2 rel) (hk : Kept d1.dmem d2.dmem) :
    CallEff E Out m0 B g' p clim Rc d1 d2 :=
  ⟨h.frame, h.rc, h.apart, hk, h.saved⟩

/-- A call that released nothing. -/
theorem _root_.ProverAsm.Runtime.RtPostRel.full [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G R : BitVec 64 → Prop} {m m' : MachineData}
    (h : RtPostRel rt S σ σ' G R m m') (hk : Kept m.dmem m'.dmem) : RtPost rt S σ σ' G m m' :=
  ⟨⟨h.1.1, fun p _ hp ↦ hk p hp⟩, h.2⟩

namespace On

variable {T : Type} [Host] {ρ : RunCfg} {c : Call T}

/-- **A call into the runtime keeps the claim's memory**, what the callee may release in live blocks. -/
theorem kept (hρ : On ρ c) {S : Nat} {σ σ' : RtState} {G R : BitVec 64 → Prop} {m m' : MachineData} (hp : c.rt.Inv σ m.dmem)
    (hrt : RtPostRel c.rt S σ σ' G R m m') (hR : ∀ q, R q → InWords σ.live q := by exact fun _ h ↦ h.elim) : Kept m.dmem m'.dmem :=
  hρ.full.kept (hρ.rt ▸ hp) (hρ.rt ▸ hrt.2.1) hrt.2.2.1 hR hrt.1.2

/-- The worker's frame is the run's stack. -/
theorem frame (hρ : On ρ c) (he : c.Entry) {q : BitVec 64} (h : InRange c.fr.base (workerFrame + 8) q) : ρ.Stk q := hρ.stk q (he.ok.frame_scratch h)

/-- A callee's stack, from RSP at the frame's base. -/
theorem onStk (hρ : On ρ c) (he : c.Entry) {d : MachineData} (hd : rspOf d = c.fr.base) : ρ.OnStk c.S d := fun q hq ↦ hρ.stk q (he.ok.scratch_sub hd hq)

theorem malloc (hρ : On ρ c) (σ : RtState) : ρ.Fn c.S (Kraken.label! "malloc") (fun m ↦ RtPre c.rt c.S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (fun m m' ↦ (∃ σ', Allocated c.rt c.S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false) := by
  have hb := hρ.budget
  rw [hρ.rt] at hb ⊢
  exact hρ.ok.malloc _ hb σ

theorem calloc (hρ : On ρ c) (σ : RtState) : ρ.Fn c.S (Kraken.label! "calloc")
    (fun m ↦ RtPre c.rt c.S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m) (fun m m' ↦ CallocPost c.rt c.S σ m m' ∧ m'.df = false) := by
  have hb := hρ.budget
  rw [hρ.rt] at hb ⊢
  exact hρ.ok.calloc _ hb σ

theorem free (hρ : On ρ c) (σ : RtState) (n : Nat) : ρ.Fn c.S (Kraken.label! "free")
    (fun m ↦ RtPre c.rt c.S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n, ¬ scratchRet m c.S (reg m .rdi + BitVec.ofNat 64 i)) ∧ CallRule m ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ ρ.Frozen m.dmem q) (fun m m' ↦ FreePost c.rt c.S σ n m m' ∧ m'.df = false) := by
  have hb := hρ.budget
  rw [hρ.rt] at hb ⊢
  exact hρ.ok.free _ hb σ n

theorem memcpy (hρ : On ρ c) : ρ.Fn c.S (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m c.S ∧ DataRule c.rt (CopyMem c.S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → ρ.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → ρ.Wr m.dmem q) (fun m m' ↦ UpToScratch c.S MemcpyPost m m' ∧ m'.df = false) := by
  have hb := hρ.budget
  rw [hρ.rt] at hb
  have h := hρ.ok.memcpy _ hb
  rw [hρ.rt] at h
  exact h

end On

end

end ProverX64V3Clmul.Execute.SegRun.Worker
