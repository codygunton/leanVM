module

public import ProverX64V3Clmul.Ntt.Transform.Tls0
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.RtKeep
public meta import ProverX64V3Clmul.Ntt.Transform.Tls0
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `transform`: the gathered passes' call of `__tls_get_addr`, run

`Call.tls_site`: a call of `__tls_get_addr@PLT` at any site of the plan (`TlsSite`), the cuts before and after it given.

`Call.tls_call`: from directive 438 (`Call.AtTls`), under `TlsGetAddrSpec` and `PltJmp`, the machine returns to 439
(`Call.AfterTls`). RAX is the thread's block of thread-local storage, RSP and the callee-saved registers are as before
the call, and the direction flag is clear. No stop is on the way.

**Memory** (`Call.FrTls`): as at `transform`'s entry but in the frame, in the memory that the runtime owned at the
entry, in the callee's `Sc` bytes of stack and where the entry had no data memory. The contract lets the callee unmap
bytes of the runtime, so from here on the cuts state what is kept with `rtRel`.

**The runtime** (`Call.RtTls`): at some state with the entry's live blocks and threads.

**The premises.** `IN_TASK`'s `tls_index` is in place wherever memory is the entry's but in the frame. The stack
argument's word is none of the runtime's and off the stack: `TransformPre` does not say this of it.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## The cuts and the walk -/

/-- `c438` with R13 and R15 named (ghosts `44` and `45`), its call returning to `439`. -/
def c438r : Cut2 :=
  { c438 with ret := 439, regs := c438.regs ++ [(.r13, .var 44), (.r15, .var 45)] }

/-- **After the gathered passes' `__tls_get_addr`** (directive `439`): RAX the thread's block of thread-local storage
(ghost `30`), the callee-saved registers and the frame's words as before the call. -/
def c439 : Cut2 :=
  base 439 [(.rax, .var 30), (.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rbp, .var 21), (.r12, .var 2),
    (.r13, .var 44), (.r14, .lit 3), (.r15, .var 45)]
    (logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++ [⟨0, 320, 8, .ptr 3 16⟩])

sym_walk w438 := run AdditiveNttF64Transform.code jt [439] c438r.i c438r.S

theorem w438_0 : callOk2 [] [(.rax, 30)] [] c438r c439 7 w438.S0 limF [] [] = true := by
  decide +kernel

theorem w438_cov : (c438r.dirty ++ limF ++ []).all (covered [] (exOf [(.rax, 30)] []) c438r c439) = true := by
  decide +kernel

/-- RSP and RDI at the callee's entry. -/
theorem w438_regs : w438.S0.reg .rsp = some (.ptr 0 0) ∧ w438.S0.reg .rdi = some (.label inTaskTlsIndexLabel) := by
  decide +kernel

/-- `c438`'s state reads neither of the ghosts `44` and `45`, nor the return address. -/
theorem c438_free : stFree (some 44) c438.S = true ∧ stFree (some 45) c438.S = true ∧ stFree none c438.S = true := by
  decide +kernel

/-- `c438r`'s registers are `c438`'s, and R13 and R15. -/
theorem c438r_reg (r : Reg64) : c438r.S.reg r =
    if r = .r13 then some (.var 44) else if r = .r15 then some (.var 45) else c438.S.reg r := by
  cases r <;> decide +kernel

/-- RSP and the callee-saved registers before the call. -/
theorem c438r_regs : c438r.S.reg .rsp = some (.ptr 0 8) ∧
    c438r.S.reg .rbx = some (.bin .sub .W64 (.var 21) (.var 2)) ∧ c438r.S.reg .rbp = some (.var 21) ∧
    c438r.S.reg .r12 = some (.var 2) ∧ c438r.S.reg .r13 = some (.var 44) ∧ c438r.S.reg .r14 = some (.lit 3) ∧
    c438r.S.reg .r15 = some (.var 45) := by
  decide +kernel

/-- RSP, the callee-saved registers and RAX after the call. -/
theorem c439_regs : c439.S.reg .rsp = some (.ptr 0 8) ∧
    c439.S.reg .rbx = some (.bin .sub .W64 (.var 21) (.var 2)) ∧ c439.S.reg .rbp = some (.var 21) ∧
    c439.S.reg .r12 = some (.var 2) ∧ c439.S.reg .r13 = some (.var 44) ∧ c439.S.reg .r14 = some (.lit 3) ∧
    c439.S.reg .r15 = some (.var 45) ∧ c439.S.reg .rax = some (.var 30) := by
  decide +kernel

/-- The registers that a callee keeps. -/
theorem calleeSaved_cases {r : Reg64} (h : calleeSaved r = true) :
    r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 := by
  cases r <;> first | exact absurd h (by decide) | simp

/-! ## The facts after the call -/

section
variable [Kraken.Labels]

/-- **The plan's numbers** in the ghosts, whose first gathered pass reads the lanes: `P430` without the facts on the
machine's data. -/
def Call.PlanAt (c : Call) (g : Nat → BitVec 64) : Prop :=
  (g 20).toNat = 2 ^ (c.a.N - c.a.start) ∧ (g 21).toNat = c.a.N ∧
    (g 22).toNat = planDeep c.a.N c.a.numNtts c.a.start ∧ (g 23).toNat = planParLog c.T c.a.N ∧
    (g 24).toNat = 2 ^ 17 / c.a.numNtts ∧
    (g 25).toNat = max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start) ∧
    (g 26).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧
    (g 27).toNat = planFit (2 ^ 17) c.a.numNtts ∧ (g 29).toNat = c.a.numNtts ∧
    ReadsLanes c.T c.a.N c.a.numNtts c.a.start

/-- **Memory after the call**, the callee run with `Sc` bytes of stack: as at the entry but in the frame, in the
runtime's memory at the entry, in the callee's stack and where the entry had no data memory. -/
def Call.FrTls (c : Call) (Sc : Nat) (d : MachineData) : Prop :=
  SameOutside c.m0.dmem d.dmem fun p => InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz p ∨ c.σ.own p ∨
    InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc p ∨ Unm c.m0 p

/-- **The runtime after the call**: at a state with the entry's live blocks and threads, owning only what it owned at
the entry or what was not data memory then; the hole is left alone. -/
def Call.RtTls (c : Call) (d : MachineData) : Prop :=
  ∃ σ', RtAt c.rt σ' d.dmem ∧ σ'.live = c.σ.live ∧ (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
    SameThreads c.σ σ' ∧ HoleKept c.m0 d

/-- **At directive 439**: the direction flag clear, the plan's numbers, RAX's ghost the thread's block `tb`, memory and
the runtime after the call. -/
def Call.P439 (c : Call) (Sc : Nat) (tb : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ c.PlanAt g ∧ g 30 = tb ∧ c.FrTls Sc d ∧ c.RtTls d

variable {c : Call} {g g' : Nat → BitVec 64} {d : MachineData}

/-- The facts at `c430` name no ghost from `44` on. -/
theorem P430_low (hg : ∀ j < 44, g' j = g j) (h : c.P430 g d) : c.P430 g' d :=
  ⟨⟨P157_of h.1.1 h.1.1.1.1.1.1 h.1.1.1.1.1.2.1 fun j hj =>
      hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 29], j < 44) j hj),
    by rw [hg 27 (by decide)]; exact h.1.2⟩, h.2⟩

/-- The plan's numbers from the facts at `c430`, for ghosts that agree below `30`. -/
theorem Call.PlanAt.of (hg : ∀ j < 30, g' j = g j) (h : c.P430 g d) : c.PlanAt g' := by
  obtain ⟨⟨⟨⟨⟨⟨-, -, h20, h21, h29⟩, h22⟩, h23⟩, h24, h25, h26⟩, h27⟩, hr⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr⟩
  · rw [hg 20 (by decide)]; exact h20
  · rw [hg 21 (by decide)]; exact h21
  · rw [hg 22 (by decide)]; exact h22
  · rw [hg 23 (by decide)]; exact h23
  · rw [hg 24 (by decide)]; exact h24
  · rw [hg 25 (by decide)]; exact h25
  · rw [hg 26 (by decide)]; exact h26
  · rw [hg 27 (by decide)]; exact h27
  · rw [hg 29 (by decide)]; exact h29

end

/-- **A call site of `__tls_get_addr@PLT`** on `IN_TASK`'s `tls_index`, returning to `j`: the cuts `A` before the call
and `B` after it are cuts of the plan (`BaseLike`), the walk from `A` has one leaf, the callee's entry `S`, and `B`
holds after the call with RAX's ghost `30` (`callOk2`). All fields are checks on the code and the cuts. -/
structure TlsSite (A B : Cut2) (j : Nat) (S : SState) : Prop where
  likeA : BaseLike A
  likeB : BaseLike B
  retA : A.ret = j
  iB : B.i = j
  bornA : A.born = []
  walk : run AdditiveNttF64Transform.code jt [j] A.i A.S = some [⟨[], S, .call "__tls_get_addr@PLT" j⟩]
  ok : callOk2 [] [(.rax, 30)] [] A B 7 S limF [] [] = true
  cov : (A.dirty ++ limF ++ []).all (covered [] (exOf [(.rax, 30)] []) A B) = true
  rsp : S.reg .rsp = some (.ptr 0 0)
  rdi : S.reg .rdi = some (.label inTaskTlsIndexLabel)

section
variable [Host] {k : Nat} {c : Call}

/-- **The machine at 439**, `s0` its state before the call: the cut `c439` with its facts, RAX the thread's block, RSP
and the callee-saved registers as in `s0`. -/
def Call.AfterTls (c : Call) (k Sc : Nat) (tb : BitVec 64) (s0 s : MachineState) : Prop :=
  (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c439 (c.P439 Sc tb) g s (rtRel c.σ.own)) ∧
    reg s.data .rax = tb ∧ rspOf s.data = rspOf s0.data ∧
    ∀ r, calleeSaved r = true → reg s.data r = reg s0.data r

/-- Memory after the call, the invocation's entry data and runtime state named by equations. -/
theorem Call.AfterTls.frame {Sc : Nat} {tb : BitVec 64} {s0 s : MachineState} (h : c.AfterTls k Sc tb s0 s)
    {σ : RtState} {m : MachineData} (hσ : c.σ = σ) (hm : c.m0 = m) :
    SameOutside m.dmem s.data.dmem fun p => InRange (rspOf m - BitVec.ofNat 64 624) 624 p ∨ σ.own p ∨
      InRange (rspOf m - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm m p := by
  subst hσ hm
  obtain ⟨⟨_, hA⟩, -⟩ := h
  exact hA.p.2.2.2.1

/-! ## The regions, the runtime and the callee's stack -/

/-- **A byte of the cuts' regions** is none of the runtime's and not on the callee's `Sc` bytes of stack below the
frame. The stack argument's part is the premise `harg`; the rest is `TransformPre`'s. -/
theorem Pre.regs_off (h : Pre c)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) {Sc : Nat}
    (hSc : Sc + 624 ≤ c.S) {q : BitVec 64} (hq : InRegions c.regs q) :
    ¬ c.σ.own q ∧ ¬ InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc q := by
  obtain ⟨ev, tb, -, hrdx, -, -, -, -, hr8, -, -, -, -, -, -, -, -, ⟨hall, -⟩, hSA⟩ := h.args
  have hstk := h.stackOk
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hown : ∀ p, scratchRet c.m0 c.S p → ¬ c.σ.own p := h.pre.2.2.1.2.2.2.1
  have e1 : (rspOf c.m0 - BitVec.ofNat 64 624).toNat = (rspOf c.m0).toNat - 624 :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have e2 : (rspOf c.m0 - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc).toNat = (rspOf c.m0).toNat - 624 - Sc := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [e1]; omega), e1]
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hS0
  -- a byte of the callee's stack is on `transform`'s, below its frame
  have low : ∀ a : BitVec 64, InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc a →
      scratchRet c.m0 c.S a ∧ a.toNat < (rspOf c.m0).toNat - 624 := fun a ha => by
    change InRange (rspOf c.m0 - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc a at ha
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2] at ha
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hlo]; omega), hlo]
    omega
  -- a byte of one of `Regions`' regions
  have reg1 : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables,
      InRange r.1 r.2 q →
      ¬ c.σ.own q ∧ ¬ InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc q := fun r hr hin => by
    obtain ⟨hos, hno, -⟩ := hall r hr
    refine ⟨fun ho => ?_, fun hs => Fragment.not_scratchRet_of_offStack hstk hos hin (low q hs).1⟩
    obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hos.1 hin
    rw [e] at ho
    exact hno i hi ho
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb,
      r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables := fun _ hr =>
    List.mem_append_left _ hr
  have mres : (reg c.m0 .rdi, 48) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions]
  have mwin : (reg c.m0 .rdx, windowBytes) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions, hrdx]
  have msrc : (reg c.m0 .r8, 32) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions, hr8]
  have mntt : (reg c.m0 .rsi, nttBytes) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions, nttRegions]
  obtain ⟨r, hr, hin⟩ := hq
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame, the return address and the stack argument
    by_cases ha : InRange (off (rspOf c.m0) 8) 8 q
    · exact ⟨(harg q ha).1, fun hs => (harg q ha).2 (low q hs).1⟩
    · have hb : (rspOf c.m0).toNat - 624 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 := by
        change ¬ (q - (rspOf c.m0 + BitVec.ofNat 64 8)).toNat < 8 at ha
        change (q - (rspOf c.m0 - BitVec.ofNat 64 624)).toNat < 640 at hin
        rw [BitVec.toNat_sub, e1] at hin
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
        have := q.isLt
        have := (rspOf c.m0).isLt
        omega
      refine ⟨hown q ?_, fun hs => ?_⟩
      · unfold scratchRet
        rw [NativeRustcX64.Sym.inRange_iff (by rw [hlo]; omega), hlo]
        omega
      · have := (low q hs).2
        omega
  · exact reg1 _ (mem _ mwin) (Nat.lt_of_lt_of_le hin (by decide : 33 ≤ windowBytes))
  · exact reg1 _ (mem _ mntt) hin
  · exact reg1 _ (mem _ msrc) hin
  · exact reg1 _ (mem _ mres) hin
  · obtain ⟨hs, ho, -⟩ := hSA.2.2.2.1 q (.inl (.inr (.inl hin)))
    exact ⟨ho, fun hc => hs (low q hc).1⟩

/-! ## The call -/

/-- **`c438` with R13 and R15 named**, its call returning to `439`. -/
theorem Call.at438r {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c438 c.P430 g s) :
    ∃ g1, At2 k c.m0 fsz c.Out (fun _ _ => False) c438r c.P430 g1 s := by
  have hBl : BaseLike c438 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨f44, f45, fr⟩ := c438_free
  have h1 := Call.upd (c := c) (P := c.P430) (j := 45) (x := s.data.regs.get64 .r15) hBl P430_low
    (Call.upd (c := c) (P := c.P430) (j := 44) (x := s.data.regs.get64 .r13) hBl P430_low hA (by decide) f44)
    (by decide) f45
  have hm := Match.ret (ra := (Host.addrOf (k + 439)).toBitVec) h1.m fr
  refine ⟨_, h1.pc, h1.fixed, ⟨h1.wf.noWrap, h1.wf.mapped, h1.wf.disjointOf⟩,
    { hm with regs := fun r v h => ?_ }, h1.kept, h1.frame, h1.outer, h1.born, h1.p⟩
  by_cases h13 : r = .r13
  · subst h13
    rw [c438r_reg, ite_eq_left rfl] at h
    cases h
    show s.data.regs.get64 .r13 =
      setG (setG g 44 (s.data.regs.get64 .r13)) 45 (s.data.regs.get64 .r15) 44
    rw [setG_ne (by decide), setG_eq]
  · by_cases h15 : r = .r15
    · subst h15
      rw [c438r_reg, ite_eq_right h13, ite_eq_left rfl] at h
      cases h
      show s.data.regs.get64 .r15 =
        setG (setG g 44 (s.data.regs.get64 .r13)) 45 (s.data.regs.get64 .r15) 45
      rw [setG_eq]
    · rw [c438r_reg, ite_eq_right h13, ite_eq_right h15] at h
      exact hm.regs r v h

/-- **RAX, RSP and the callee-saved registers at 439** against the state before the call, for ghosts that differ only
in RAX's. -/
theorem Call.afterTls_of {Sc : Nat} {tb : BitVec 64} {g g' : Nat → BitVec 64} {s0 s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c438r c.P430 g s0)
    (hB : At2 k c.m0 fsz c.Out (fun _ _ => False) c439 (c.P439 Sc tb) g' s (rtRel c.σ.own))
    (hg : ∀ j, j ≠ 30 → g' j = g j) : c.AfterTls k Sc tb s0 s := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := c438r_regs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := c439_regs
  have hrax : reg s.data .rax = g' 30 := hB.m.regs .rax _ b7
  refine ⟨⟨g', hB⟩, hrax.trans hB.p.2.2.1, ?_, fun r hr => ?_⟩
  · have ha : rspOf s0.data = (c438r.envAt k g s0.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ a0
    have hb : rspOf s.data = (c439.envAt k g' s.data).base 0 + BitVec.ofInt 64 8 := hB.m.regs .rsp _ b0
    have ea : (c438r.envAt k g s0.data).base 0 = g 17 :=
      Env.base_eq (regions_at (A := c438r) (r := 0) (j := 17) (n := fsz + 8) rfl)
    have eb : (c439.envAt k g' s.data).base 0 = g' 17 :=
      Env.base_eq (regions_at (A := c439) (r := 0) (j := 17) (n := fsz + 8) rfl)
    rw [hb, ha, ea, eb, hg 17 (by decide)]
  · rcases calleeSaved_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have ha : reg s0.data .rbx = BinOp.apply .sub .W64 (g 21) (g 2) := hA.m.regs .rbx _ a1
      have hb : reg s.data .rbx = BinOp.apply .sub .W64 (g' 21) (g' 2) := hB.m.regs .rbx _ b1
      rw [hb, ha, hg 21 (by decide), hg 2 (by decide)]
    · have ha : reg s0.data .rbp = g 21 := hA.m.regs .rbp _ a2
      have hb : reg s.data .rbp = g' 21 := hB.m.regs .rbp _ b2
      rw [hb, ha, hg 21 (by decide)]
    · have ha : reg s0.data .r12 = g 2 := hA.m.regs .r12 _ a3
      have hb : reg s.data .r12 = g' 2 := hB.m.regs .r12 _ b3
      rw [hb, ha, hg 2 (by decide)]
    · have ha : reg s0.data .r13 = g 44 := hA.m.regs .r13 _ a4
      have hb : reg s.data .r13 = g' 44 := hB.m.regs .r13 _ b4
      rw [hb, ha, hg 44 (by decide)]
    · have ha : reg s0.data .r14 = BitVec.ofNat 64 3 := hA.m.regs .r14 _ a5
      have hb : reg s.data .r14 = BitVec.ofNat 64 3 := hB.m.regs .r14 _ b5
      rw [hb, ha]
    · have ha : reg s0.data .r15 = g 45 := hA.m.regs .r15 _ a6
      have hb : reg s.data .r15 = g' 45 := hB.m.regs .r15 _ b6
      rw [hb, ha, hg 45 (by decide)]

/-- The ghosts after the call but RAX's are those before it. -/
theorem gC_ne {A : Cut2} {g : Nat → BitVec 64} {d d2 : MachineData} {j : Nat} (hj : j ≠ 30) :
    gC [] [(.rax, 30)] [] (A.envAt k g d) d2 j = g j := by
  unfold gC
  simp only [List.find?, show ((30 : Nat) == j) = false from by simpa using Ne.symm hj]
  rfl

/-- **The call of `__tls_get_addr` at a site**, under the callee's contract for `Sc` bytes of stack: from `A`, with
memory the entry's but in the frame, to `B`. Its facts `P'` follow from the ghosts kept but RAX's, which is the thread's
block `tb`, the direction flag clear, and memory and the runtime after the call. -/
theorem Call.tls_site (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {A B : Cut2} {j : Nat}
    {S : SState} (hs : TlsSite A B j S) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA0 : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s) (hdf : s.data.df = false)
    (hFs : c.Fr0 s.data) {Sc : Nat} {tb : BitVec 64} (hSc : Sc + 624 ≤ c.S) (htls : TlsGetAddrSpec c.rt Sc tb)
    (hplt : PltJmp "__tls_get_addr")
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q)
    (hti : ∀ d : MachineData,
      SameOutside c.m0.dmem d.dmem (fun p => InRange (rspOf c.m0 - BitVec.ofNat 64 624) 624 p) →
        TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel))
    (hP : ∀ (g' : Nat → BitVec 64) (d2 : MachineData), (∀ i, i ≠ 30 → g' i = g i) → g' 30 = tb → d2.df = false →
      c.FrTls Sc d2 → c.RtTls d2 → P' g' d2) :
    Eventually (step1 Host.exe) (fun s2 => ∃ g', (∀ i, i ≠ 30 → g' i = g i) ∧
      At2 k c.m0 fsz c.Out (fun _ _ => False) B P' g' s2 (rtRel c.σ.own)) s := by
  have hA1 : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s (rtRel c.σ.own) := hA0.toRel
  have hf : fsz = 624 := rfl
  have hstk := hp.stackOk
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA0.fixed.base, BitVec.add_sub_cancel]
  have r0 : (A.envAt k g s.data).regions[0]? = some (g 17, fsz + 8) :=
    regions_at (A := A) (r := 0) (j := 17) (n := fsz + 8) (by rw [hs.likeA.rs]; rfl)
  have r6 : (A.envAt k g s.data).regions[6]? = some (g 19, 8) :=
    regions_at (A := A) (r := 6) (j := 19) (n := 8) (by rw [hs.likeA.rs]; rfl)
  have hw : writesWithin S limF = true := by
    have := hs.ok
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  refine At2.walk (cuts := [j]) (jt := jt) hk hA1 hs.walk
    ⟨(by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hs.retA]), trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  -- the callee's entry
  have hk1 : Kept s.data.dmem st1.data.dmem := hm.kept_ro hA1.wf
  have hk0 : Kept c.m0.dmem st1.data.dmem := fun p hp' => hk1 p (hA0.kept p hp')
  have hrsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    have h0 : rspOf st1.data = (A.envAt k g s.data).base 0 + BitVec.ofInt 64 0 :=
      hm.regs .rsp _ hs.rsp
    rw [h0, Env.base_eq r0, h17, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs .rdi _ hs.rdi
  have hF1 : c.Fr0 st1.data := fun a ha => by
    refine (hm.sameOutside_within hA1.wf hw a fun ⟨x, hx, b, sz, hb, h1, h2⟩ => ha ?_).trans (hFs a ha)
    simp only [limF, List.mem_singleton] at hx
    subst hx
    have hb' : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb'
    rw [h17, hfr] at h1 h2
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hfr]; omega), hfr]
    simp only at h1 h2
    omega
  have hpre : RtPre c.rt Sc c.σ st1.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (S := Sc) (j := fsz)
      (ProverAsm.Runtime.RtPre.down hSc hp.pre.2.2.1) hrsp1 hk0 hF1
  obtain ⟨hmap, hnw, hw0⟩ := hti st1.data hF1
  -- what the callee may change, against the entry
  have hscr : ∀ a, scratch st1.data Sc a →
      InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc a := fun a h => by
    unfold scratch at h
    rwa [hrsp1] at h
  have unm0 : ∀ p, (st1.data.dmem.get? p).isNone → Unm c.m0 p := fun p h => by
    unfold Unm
    cases h0 : c.m0.dmem.get? p with
    | none => rfl
    | some v =>
      have := hk0 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine Eventually.mono (At2.call (B := B) (H' := fun _ _ => False) (P' := P') hA1 hm hpc
    (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt c.σ)
    ⟨hpre, by rw [hrdi1]; exact hmap, by rw [hrdi1]; exact hnw, hm.df.trans hdf⟩ hs.iB
    (Rc := fun a => c.σ.own a ∨ scratch st1.data Sc a ∨ (fun _ => False) a ∨ (st1.data.dmem.get? a).isNone) hs.ok
    fun st2 ⟨⟨σ', hpost, hlive, hrax, hhk⟩, hdf2⟩ => ?_)
    fun _ hB => ⟨_, fun _ hj => gC_ne hj, hB⟩
  refine ⟨CallEff.of_rt (Rel := c.σ.own) hpost (Kept.toRel hk0) (fun a h => .inl h)
      (fun a h => .inl fun hr => (hp.regs_off harg hSc hr).1 h)
      (fun a h => .inl fun hr => (hp.regs_off harg hSc hr).2 (hscr a h)) (fun _ h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA1.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    fun x hx => absurd hx List.not_mem_nil, fresh2_none (by rw [hs.likeB.rs]; decide), fun q hq => ?_,
    (fun q hq => by rw [hs.likeB.bounds] at hq; cases hq), fun a h => ?_, ?_⟩
  · -- the cut's regions are none of the runtime's and off the callee's stack
    have hreg : InRegions c.regs (b + BitVec.ofNat 64 i) :=
      Classical.not_not.mp (hA1.outer r b n hr (by rw [hs.bornA]; exact List.not_mem_nil) i hi)
    rcases h with h | h | h
    · exact (hp.regs_off harg hSc hreg).1 h
    · exact (hp.regs_off harg hSc hreg).2 (hscr _ h)
    · exact h
  · -- the stack argument's alias
    rw [hs.likeB.aliases] at hq
    simp only [stkA, List.mem_singleton] at hq
    subst hq
    have hal : (A.envAt k g s.data).base 0 + BitVec.ofInt 64 632 =
        (A.envAt k g s.data).base 6 + BitVec.ofInt 64 0 :=
      hA1.m.aliases (.ptr 0 632) 6 0 (by unfold Cut2.S; rw [hs.likeA.aliases, hs.likeA.bounds]; rfl)
    rw [Env.base_eq r0, Env.base_eq r6] at hal
    have b0 := regions_at (k := k) (A := B)
      (g := gC [] [(.rax, 30)] [] (A.envAt k g s.data) st2.data) (d := st2.data) (r := 0) (j := 17)
      (n := fsz + 8) (by rw [hs.likeB.rs]; rfl)
    have b6 := regions_at (k := k) (A := B)
      (g := gC [] [(.rax, 30)] [] (A.envAt k g s.data) st2.data) (d := st2.data) (r := 6) (j := 19)
      (n := 8) (by rw [hs.likeB.rs]; rfl)
    rw [gC_ne (by decide)] at b0 b6
    show (B.envAt k _ st2.data).base 0 + BitVec.ofInt 64 632 = (B.envAt k _ st2.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq b0, Env.base_eq b6]
    exact hal
  · -- the frame stays dirty
    rcases covered_cov (H' := fun _ => False) (gC_gok _ _ _ _ _) hs.cov (fun _ h => h) a h with h | h
    · exact .inl h
    · exact h.elim
  · -- the facts after the call
    refine hP _ st2.data (fun _ hj => gC_ne hj) ?_ hdf2 (fun q hq => ?_)
      ⟨σ', hpost.rtAt, hlive, fun p h => ?_, hpost.threads, fun p hp' hu => hhk p hp' ?_⟩
    · have h30 : gC [] [(.rax, 30)] [] (A.envAt k g s.data) st2.data 30 = reg st2.data .rax := rfl
      rw [h30, hrax, hrdi1, hw0.2]
      exact BitVec.add_zero _
    · refine (hpost.frame q fun h => hq ?_).trans (hF1 q fun hin => hq (.inl hin))
      rcases h with h | h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (hscr q h)))
      · exact h.elim
      · exact .inr (.inr (.inr (unm0 q h)))
    · rcases hpost.owns p h with h | h | h
      · exact .inl h
      · exact .inr (unm0 p h)
      · exact h.elim
    · -- the hole: a byte of the frame is data memory at the entry
      rw [hF1 p fun hin => ?_]
      · exact hu
      · obtain ⟨hall, -⟩ := hp.entry_facts
        obtain ⟨hnwF, hmF⟩ := hall (rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8) List.mem_cons_self
        have hin' : InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) p :=
          Nat.lt_of_lt_of_le hin (Nat.le_add_right _ _)
        obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hnwF hin'
        have h3 : (c.m0.dmem.get? p).isSome := by
          rw [e]
          exact hmF i hi
        rw [Option.isNone_iff_eq_none.mp hu] at h3
        cases h3

omit [Host] in
/-- The gathered passes' call site. -/
theorem site438 : TlsSite c438r c439 439 w438.S0 :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, w438, w438_0, w438_cov, w438_regs.1, w438_regs.2⟩

/-- The ghosts after the call at 438 but RAX's are those before it. -/
theorem gC_439 {g : Nat → BitVec 64} {d d2 : MachineData} {j : Nat} (hj : j ≠ 30) :
    gC [] [(.rax, 30)] [] (c438r.envAt k g d) d2 j = g j := gC_ne hj

/-- **The gathered passes' call of `__tls_get_addr`**, for any invocation `c` whose fields the equations name: from
directive 438 to 439, under the callee's contract for `Sc` bytes of stack, `Sc + 624 ≤ Sr`. -/
theorem Call.tls_call (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    {g : Nat → BitVec 64} {s : MachineState} (hA : c.AtTls k g s) {rt : Runtime} {σ : RtState} {Sr Sc : Nat}
    {m : MachineData} {tb : BitVec 64} (hrt : c.rt = rt) (hσ : c.σ = σ) (hS : c.S = Sr) (hm0 : c.m0 = m)
    (hSc : Sc + 624 ≤ Sr) (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (harg : ∀ q, InRange (off (rspOf m) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet m Sr q)
    (hti : ∀ d : MachineData,
      SameOutside m.dmem d.dmem (fun p => InRange (rspOf m - BitVec.ofNat 64 624) 624 p) →
        TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel)) :
    Eventually (step1 Host.exe) (fun s2 => c.AfterTls k Sc tb s s2) s := by
  subst hrt hσ hS hm0
  obtain ⟨g1, hA0⟩ := Call.at438r hA.1
  exact (Call.tls_site (P' := c.P439 Sc tb) hp hk site438 hA0 hA0.p.1.1.1.1.1.1 hA0.p.1.1.1.1.1.2.1 hSc htls hplt harg
    hti fun _ _ hg h30 hdf hfr hrt =>
      ⟨hdf, Call.PlanAt.of (fun j hj => hg j (by omega)) hA0.p, h30, hfr, hrt⟩).mono
    fun _ ⟨_, hg, hB⟩ => Call.afterTls_of hA0 hB hg

end

end

#guard_axioms c438r_reg
#guard_axioms Call.PlanAt.of
#guard_axioms Pre.regs_off
#guard_axioms Call.at438r
#guard_axioms Call.afterTls_of
#guard_axioms Call.tls_site
#guard_axioms Call.tls_call

end ProverX64V3Clmul.Ntt.Transform
