module

public import ProverAsm.Contract.Prove.WarmReturn
public import ProverAsm.Layout.X64.Build.D1Cold
public import ProverAsm.Layout.X64.Build.D2.Cold
public import ProverAsm.Layout.X64.Build.D3.Cold
import ProverAsm.Heavy

/-!
# The build from 118 to 2656 with no pool: the join

With two threads or more some dispatch sets the pool up: `g_powers` (D1), the pad tail (D2), `run` (D3), or a table's
fill, the KECCAK fill at the
latest, since it always dispatches. From there on the facts are from a moved start. With one thread no setup runs.

`Cx` is the data of a run. `Cx.Nest`, `.Tail`, `.Last` are the nested cuts at 1856, 2009 and 2624 (then 2656), as in
`WarmStart.nested`; the start of each fact may be
moved. The arms are statements: `MovedArm`, `ColdArm`, `Arm1069`, `Arm1856`, `ColdEnd9`, `MovedEnd9`, `OneArm`. `join`:
they give the whole run.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Back
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- The data of a build's run with no pool, `n` threads detected. -/
structure Cx where
  rt : Runtime
  (S Si off n cd : Nat)
  σ0 : RtState
  (tb pool wp0 : BitVec 64)
  line : BitVec 64 × Nat
  prog : LeanIsaProgram
  {κ : Nat}
  img : MemoryImage κ
  steps : Array Step
  a : BuildArgs
  m0 : MachineData
  Stp : MachineState → Prop

namespace Cx

variable [Host] (c : Cx)

abbrev it : BitVec 64 := c.tb + addrOf inTaskDtpoffLabel
abbrev cell : BitVec 64 := c.tb + addrOf workerIdDtpoffLabel
abbrev sc0 : Scratches := coldScratch c.tb c.off c.line
abbrev a0 : BuildArgs := onFoot c.a c.m0

/-- **A start with a pool**, whose registers and return address are the run's: the build's arguments `a1`, with or
without the steps' lanes. -/
structure Started (rt₀ : Runtime) (σ1 : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (a1 : BuildArgs)
    (m1 : MachineData) : Prop where
  regs : m1.regs = c.m0.regs
  ret : word m1.dmem (rspOf c.m0) = word c.m0.dmem (rspOf c.m0)
  off : sc.off = c.off
  args : ∃ i, a1 = { c.a with inputs := i } ∨ a1 = { c.a.freeLanes with inputs := i }
  pre : BuildPreAt none rt₀ c.S σ1 T p wp c.cell c.tb sc proveBuildLoc a1 m1
  main : σ1.tls 0 = c.tb
  count : T = c.n
  kept : ∃ a2 gone, (a2 = c.a ∨ a2 = c.a.freeLanes) ∧ (∃ i, a1 = { a2 with inputs := i }) ∧
    (∀ b ∈ gone, b = lineBlock c.line ∨ b ∈ c.a.taken) ∧ (a2 = c.a → ∀ b ∈ gone, 0 < b.2 → b ∈ σ1.live) ∧
    WarmStart rt₀ c.S σ1 c.tb c.off c.prog c.img c.steps a2 T p wp sc m1 ∧
    StartKept c.S c.σ0 c.tb c.cell gone a2 c.m0 σ1 T p wp sc m1

/-- **2656**: the build's result, from a start with a pool. -/
def Ended (cut stop : MachineData) : Prop :=
  ∃ rt₀ σ1 T p wp sc a1 m1, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ BuildPostRtTabs c.rt c.S σ1 T p wp c.cell c.tb sc
      proveBuildLoc a1 m1 stop ∧
    StackAt (stackQ cut) stop

/-- The window at 1856 when no pool is set up there. -/
def coldWin (cut : MachineData) : Prop := ∃ σw, ColdWindow c.rt c.S c.σ0 σw c.n c.tb c.off c.line c.a0 c.m0 cut

/-- **1856**: the window with no pool, or from a start with a pool. -/
def Window (cut : MachineData) : Prop :=
  c.coldWin cut ∨ ∃ rt₀ σ1 T p wp sc a1 m1 σw, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ a1.LanesHeld ∧
    StateWindow c.rt c.S σ1 σw T p wp c.cell c.tb sc a1 m1 cut

/-- **2624**, where the execution is not copied yet, and from there **2656**. -/
def Last (cut : MachineData) (mid : MachineState) : Prop :=
  c.Stp mid ∨ (mid.pc = Host.addrOf (c.cd + 2624) ∧ Exec2624 c.rt c.S c.a (stackQ cut) mid.data ∧
    Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (c.cd + 2656) ∧ c.Ended cut stop.data) mid)

/-- The lanes at 2009, in the window of the cut at 1856. -/
def Lanes (cut st : MachineData) : Prop := KsAt st.dmem (windowBase cut) (keccakInputsOf c.a.blocks
    (2 ^ rowsLog c.a)).toList

def Tail (cut : MachineData) (st : MachineState) : Prop :=
  c.Stp st ∨ (st.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes cut st.data ∧ Eventually (step1 Host.exe) (c.Last cut) st)

def Nest (cut : MachineState) : Prop :=
  c.Stp cut ∨ (cut.pc = Host.addrOf (c.cd + 1856) ∧ c.Window cut.data ∧ Eventually (step1 Host.exe)
      (c.Tail cut.data) cut)

/-! ## The facts at the cuts -/

/-- 1038 with no pool. -/
def Cold1038 (s : MachineState) : Prop :=
  ∃ g, AtB c.cd c.σ0 1 c.sc0 c.a0 c.it c.m0 c1038 (PEAt (some c.n) c.rt c.S c.σ0 1 c.pool c.wp0 c.cell c.sc0 c.a0 c.cd
      c.tb c.it c.m0) g s

/-- 1038 with a pool, whose place in the image is that of a warm start. -/
def Warm1038 (s : MachineState) : Prop :=
  ∃ rt₀ σ1 T p wp sc a1 m1 g, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ a1.LanesHeld ∧ sc.tbs 0 = c.tb ∧
    PoolPlaced σ1 T p wp c.cell sc m1.dmem ∧ (2 ≤ T → PoolPlaces σ1 T p wp c.cell sc m1.dmem) ∧
    AtB c.cd σ1 T sc a1 c.it m1 c1038 (PE c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb c.it m1) g s

/-- 1856 with no pool. -/
def Cold1856 (s : MachineState) : Prop :=
  ∃ g, AtT c.cd c.m0 c1856 (S3.PD (some c.n) c.rt c.S c.σ0 1 c.pool c.wp0 c.cell c.sc0 c.a0 c.cd c.tb c.m0) g s

/-- 1856 with a pool, whose place in the image is that of a warm start. -/
def Warm1856 (s : MachineState) : Prop :=
  ∃ rt₀ σ1 T p wp sc a1 m1 g, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ a1.LanesHeld ∧ sc.tbs 0 = c.tb ∧
    PoolPlaced σ1 T p wp c.cell sc m1.dmem ∧ (2 ≤ T → PoolPlaces σ1 T p wp c.cell sc m1.dmem) ∧
    AtT c.cd m1 c1856 (S3.PD none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1) g s

/-- 2009 with no pool, `s` the state at 1856. -/
def Cold2009 (s st : MachineState) : Prop :=
  ∃ g, (g 94, g 95) = stackQ s.data ∧ JoinedAt (some c.n) c.rt c.S c.σ0 1 c.pool c.wp0 c.cell c.sc0 c.a0 c.cd c.tb c.m0
      g s st

/-- 2009 with a pool: the facts at 1856 are from the start with the pool too, at a state `s1` whose committed stack is
that of `s`. -/
def Warm2009 (s st : MachineState) : Prop :=
  ∃ rt₀ σ1 T p wp sc a1 m1 g s1, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ a1.LanesHeld ∧ (g 94, g 95) = stackQ s.data ∧
    JoinedAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 g s1 st

/-! ## The arms -/

/-- **From 1038 with a pool** (D1 set it up). -/
def MovedArm : Prop := ∀ s, c.Warm1038 s → Eventually (step1 Host.exe) c.Nest s

/-- **From 1038 with no pool**: to 1856, or past the pad tail's test (1069) with a pool, or a stop. -/
def ColdArm : Prop := ∀ s, c.Cold1038 s → Eventually (step1 Host.exe) (fun e ↦ c.Stp e ∨ c.Cold1856 e ∨
  D2.Cold2 c.rt c.Si c.S c.σ0 c.n c.pool c.wp0 c.cell c.tb c.off c.line c.a0 c.cd c.m0 e) s

/-- **From 1069 with a pool** (D2 set it up). -/
def Arm1069 : Prop := ∀ e, D2.Cold2 c.rt c.Si c.S c.σ0 c.n c.pool c.wp0 c.cell c.tb c.off c.line c.a0 c.cd c.m0 e →
  Eventually (step1 Host.exe) c.Nest e

/-- **From 1856 with no pool**: the window, and 2009 with the lanes, still with no pool, or with one (D3 set it up), or
a stop. -/
def Arm1856 : Prop := ∀ s, c.Cold1856 s → c.coldWin s.data ∧ Eventually (step1 Host.exe) (fun e ↦ c.Stp e ∨
  (e.pc = Host.addrOf (c.cd + 2009) ∧ c.Lanes s.data e.data ∧ (c.Cold2009 s e ∨ c.Warm2009 s e))) s

/-- **From 2009 with no pool** and two threads or more: the first fill that dispatches sets it up. -/
def ColdEnd9 : Prop := 2 ≤ c.n → ∀ s e, c.Cold2009 s e → Eventually (step1 Host.exe) (c.Last s.data) e

/-- **From 2009 with a pool.** -/
def MovedEnd9 : Prop := ∀ s e, c.Warm2009 s e → Eventually (step1 Host.exe) (c.Last s.data) e

/-- **With one thread** the start itself is one with a pool of one thread. -/
def OneArm : Prop := c.n < 2 → Eventually (step1 Host.exe) c.Nest ⟨c.m0, Host.addrOf (c.cd + 118)⟩

/-- What `cold_1038` concludes. -/
def First (e : MachineState) : Prop :=
  (c.Cold1038 e ∨ 2 ≤ c.n ∧ MovedAt c.S c.σ0 [lineBlock c.line] c.tb c.off c.prog c.img c.steps c.a c.n c.line c.m0
      fun σ1 p wp sc m1 ↦
    ∃ g, AtB c.cd σ1 c.n sc (onFoot c.a m1) c.it m1 c1038 (PE c.rt c.S σ1 c.n p wp c.cell sc
        (onFoot c.a m1) c.cd c.tb c.it m1) g e) ∨ c.Stp e

end Cx

end

public section

variable [Host] {c : Cx}

/-- The dispatcher's line of a start with a pool is live. -/
theorem WarmStart.line_live {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {p wp : BitVec 64} {sc : Scratches}
    {m : MachineData} (W : WarmStart rt S σ tb off prog img steps a T p wp sc m) {line : BitVec 64 × Nat}
    (h : sc.lines 0 = line) : ∀ b ∈ [lineBlock line], 0 < b.2 → b ∈ σ.live := fun b hb h0 ↦ by
  obtain rfl := List.mem_singleton.mp hb
  subst h
  exact (W.ready.tls 0 W.ready.pos).2.1 (Nat.pos_of_ne_zero fun h ↦ by simp [lineBlock, h] at h0)

theorem Cx.warm1038 (hL : c.a.LanesHeld) {s : MachineState} (h : MovedAt c.S c.σ0 [lineBlock c.line] c.tb c.off
    c.prog c.img c.steps c.a c.n
    c.line c.m0 fun σ1 p wp sc m1 ↦
    ∃ g, AtB c.cd σ1 c.n sc (onFoot c.a m1) c.it m1 c1038 (PE c.rt c.S σ1 c.n p wp c.cell sc
        (onFoot c.a m1) c.cd c.tb c.it m1) g s) : c.Warm1038 s := by
  obtain ⟨rt₀, σ1, p, wp, sc, m1, e1, e2, e3, K, W, g, hA⟩ := h
  exact ⟨rt₀, σ1, c.n, p, wp, sc, onFoot c.a m1, m1, g, ⟨e2, e3, by rw [e1]; rfl, ⟨_, .inl rfl⟩, W.buildPre,
      by rw [← W.tbs, e1]; rfl, rfl,
      ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
        fun _ ↦ W.line_live (by rw [e1]; rfl), W, K⟩⟩, hL,
      W.tbs, W.placed, W.places, hA⟩

/-- **118 to 2656 with no pool at 118**, from the run to 1038 (`cold_1038`) and the arms. -/
theorem Cx.join (hL : c.a.LanesHeld) (h0 : Eventually (step1 Host.exe) c.First ⟨c.m0,
    Host.addrOf (c.cd + 118)⟩) (h1 : c.OneArm) (hA : c.MovedArm)
    (hB : c.ColdArm) (hC : c.Arm1069) (hD : c.Arm1856) (hE : c.ColdEnd9) (hF : c.MovedEnd9) :
    Eventually (step1 Host.exe) c.Nest ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  by_cases hn : 2 ≤ c.n
  swap
  · exact h1 (Nat.lt_of_not_le hn)
  refine h0.bind fun s hs ↦ ?_
  rcases hs with (hs | ⟨-, hs⟩) | hs
  · refine (hB s hs).bind fun e he ↦ ?_
    rcases he with he | he | he
    · exact .done _ (.inl he)
    · obtain ⟨hw, hr⟩ := hD e he
      have hpc : e.pc = Host.addrOf (c.cd + 1856) := by
        obtain ⟨g, hg⟩ := he
        exact hg.pc
      refine .done _ (.inr ⟨hpc, .inl hw, hr.mono fun st h ↦ h.imp_right fun ⟨p1, p2, p3⟩ ↦ ⟨p1, p2, ?_⟩⟩)
      exact p3.elim (hE hn e st) (hF e st)
    · exact hC e he
  · exact hA s (Cx.warm1038 hL hs)
  · exact .done _ (.inl hs)

end

#guard_axioms Cx.join

end ProverAsm.Contract.Prove.EntryImage
