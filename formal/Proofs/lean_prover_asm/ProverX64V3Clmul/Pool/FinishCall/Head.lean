module

public import ProverX64V3Clmul.Pool.FinishCall.ExecHead
public import ProverX64V3Clmul.Pool.FinishCall.Arith
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `finish`'s head in `segments::run` (x86-64)

`head_spec`: from the cut (`L567`, directive `3625`), with `run`'s frame at `R` holding the outputs'
count `L` (at `16`), their base (at `24`) and the thread's `IN_TASK` byte's address `it` (at `64`),
the machine reaches the job's publication (`L583`, `3728`) with the fixups' environment's chain in
the frame (`FinishFixupsEnvAt`, data at `R + 704`), the chunk width `chunkW L T`, the task count
`⌈L / w⌉` in RBX, and `IN_TASK` set; or a panic.

The walks (`ExecHead`) run in `renv`: region 0 the frame (2456 bytes from `R - 8`), region 1
`TOPOLOGY`'s 20 bytes (read-only), region 2 `IN_TASK`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (load_eval wordAt_of_write)
open ProverX64V3Clmul.Pool.FillEq (div32_apply div64_apply shr_or_eq_zero)
open ProverX64V3Clmul.Runtime (topoBytes)
open ProverAsm.Runtime (WordAt AtStop FixupsLayout FinishFixupsEnvAt TopologyAt topologyLabel addrOf
  stopEntries)

@[expose] public section

/-- The environment of a walk of `run` at `st`: region 0 `run`'s frame (RSP `R` at its offset
`8`), then `rs`, those of `ro` read-only. -/
abbrev renv (R : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) : Env :=
  { Env.ofMachine st ((R - 8#64, 2456) :: rs) vars with roRegions := ro }

/-- The head's regions: `TOPOLOGY`'s bytes and `IN_TASK`. -/
abbrev headRs [Kraken.Labels] (it : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (it, 1)]

/-- The cut's facts for the head: the frame mapped, not wrapping, apart from `TOPOLOGY` and
`IN_TASK`; `TOPOLOGY` initialized with `T` threads; `IN_TASK` clear, apart from `TOPOLOGY`; the
frame's words `L` (at `16`), `base` (at `24`) and `it` (at `64`). -/
structure HeadPre [Kraken.Labels] (R it base : BitVec 64) (L T : Nat) (d : DataMem) : Prop where
  frame : Mapped d (R - 8#64) 2456
  frameNw : NoWrap (R - 8#64) 2456
  frameTopo : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes
  frameIt : Apart (R - 8#64) 2456 it 1
  topo : TopologyAt T d
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  T32 : T < 2 ^ 32
  itW : WordAt d it 1 0
  itNw : NoWrap it 1
  itTopo : Apart it 1 (addrOf topologyLabel) topoBytes
  wL : WordAt d (R + 16#64) 8 L
  wBase : WordAt d (R + 24#64) 8 base.toNat
  wIt : WordAt d (R + 64#64) 8 it.toNat
  L63 : L < 2 ^ 63

/-- The fixups' layout a run at `R` publishes. -/
def fixLayout (R base : BitVec 64) (L T : Nat) (segBytes : BitVec 64 → Prop) : FixupsLayout :=
  ⟨R + 704#64, R + 800#64, R + 1024#64, base, chunkW L T, L, segBytes⟩

/-- The task count. -/
def nTasksOf (L T : Nat) : Nat := (L + chunkW L T - 1) / chunkW L T

/-- What the head leaves at the publication: RSP, the frame mapped, the registers of `headKeep`,
the direction flag; RBX the task count; memory as before but the frame's `[448, 1048)` and
`IN_TASK`, now set; the environment's chain. -/
structure HeadOut [Kraken.Labels] (R it base : BitVec 64) (L T : Nat) (st st' : MachineData) :
    Prop where
  rsp : rspOf st' = R
  frame : Mapped st'.dmem (R - 8#64) 2456
  regs : ∀ r ∈ headKeep, reg st' r = reg st r
  df : st'.df = st.df
  rbx : reg st' .rbx = BitVec.ofNat 64 (nTasksOf L T)
  out : ∀ q, ¬ InRange (R + 448#64) 600 q → ¬ InRange it 1 q → st'.dmem.get? q = st.dmem.get? q
  it1 : WordAt st'.dmem it 1 1
  env : ∀ sb, FinishFixupsEnvAt (fixLayout R base L T sb) st'.dmem

end

public section

/-! ## The environment -/

theorem fr_add (R : BitVec 64) (o : Nat) :
    R - 8#64 + BitVec.ofNat 64 (o + 8) = R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem renv_base0 {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} : (renv R st rs ro vars).base 0 = R - 8#64 := rfl

/-- RSP at the frame's offset `8`. -/
theorem renv_rsp {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} (h : rspOf st = R) :
    reg st .rsp = (Sym.ptr 0 8).eval (renv R st rs ro vars) := by
  show rspOf st = R - 8#64 + BitVec.ofInt 64 8
  rw [h, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- A frame word: frame offset `o` is region offset `o + 8`. -/
theorem renv_word {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {o n v : Nat} (h : WordAt st.dmem (R + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 (o + 8) n).eval (renv R st rs ro vars) = BitVec.ofNat 64 v :=
  load_eval (by show WordAt st.dmem (R - 8#64 + BitVec.ofNat 64 (o + 8)) n v; rw [fr_add]; exact h)

theorem renv_ptr {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (renv R st rs ro vars) = R + BitVec.ofNat 64 o := by
  show R - 8#64 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, fr_add]

/-- The head's environment is well formed. -/
theorem head_wf {R it base : BitVec 64} {L T : Nat} {st : MachineData}
    (h : HeadPre R it base L T st.dmem) (vars : Nat → BitVec 64) :
    (renv R st (headRs it) [1] vars).WFRo := by
  have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by unfold Apart at h ⊢; omega
  refine Env.wf_of_ro ⟨⟨h.frame, h.frameNw⟩, ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo, h.topoNw⟩, ⟨h.itW.1, h.itNw⟩, trivial⟩
    fun r r' b b' n n' hro hne hr hr' ↦ ?_
  have hro' : r ≠ 1 := fun h ↦ hro (by subst h; simp)
  rcases r with _ | _ | _ | r
  · rcases r' with _ | _ | _ | r'
    · exact absurd rfl hne
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact h.frameTopo
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact h.frameIt
    · simp [Env.ofMachine] at hr'
  · exact absurd rfl hro'
  · rcases r' with _ | _ | _ | r'
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact hsym h.frameIt
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact h.itTopo
    · exact absurd rfl hne
    · simp [Env.ofMachine] at hr'
  · simp [Env.ofMachine] at hr

omit [Kraken.Labels] in
theorem udiv32_ofNat {n w : Nat} (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, low, Width.bits, Nat.mod_eq_of_lt (show n < 4294967296 by omega),
    Nat.mod_eq_of_lt (show w < 4294967296 by omega)]

omit [Kraken.Labels] in
theorem low_ne_zero {w : Width} (hw : w = .W32 ∨ w = .W64) {x : Nat} (h0 : 0 < x)
    (hx : x < 2 ^ 32) : low w (BitVec.ofNat 64 x) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rcases hw with rfl | rfl <;>
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this <;>
    rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)] at this <;>
    simp at this <;> omega

end

public section

theorem low64_ne_zero {x : Nat} (h0 : 0 < x) (hx : x < 2 ^ 64) : low .W64 (BitVec.ofNat 64 x) ≠ 0 := by
  rw [low_W64]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  simp at this
  omega

variable [Host] {k : Nat}

/-- A directive of the placed code is an infix of the program at its index. -/
theorem run_infix (hp : Placed Execute.SegmentsRun.code k) {j : Nat} {d : Directive}
    (hj : Execute.SegmentsRun.code[j]? = some d) :
    [d].IsInfixAt Host.prog (k + j) := by
  rw [List.isInfixAt_iff_getElem?]
  intro i hi
  have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst hi0
  obtain ⟨hjl, hd⟩ := List.getElem?_eq_some_iff.mp hj
  have := (List.isInfixAt_iff_getElem?.mp hp.1) j hjl
  rw [hd] at this
  exact this

/-- At the second `div`'s head (`L578`): memory, RSP, the direction flag and `headKeep` as at the
cut; RAX and RDX the quotient and the remainder of `L` by `32·T`. -/
structure Div1Out (R : BitVec 64) (L T : Nat) (st st' : MachineData) : Prop where
  mem : st'.dmem = st.dmem
  rsp : rspOf st' = R
  regs : ∀ r ∈ headKeep, reg st' r = reg st r
  df : st'.df = st.df
  rax : reg st' .rax = BitVec.ofNat 64 (L / (32 * T))
  rdx : reg st' .rdx = BitVec.ofNat 64 (L % (32 * T))

/-- **The chunks' count's `div`**: from the cut to `L578`, or a panic. -/
theorem head_div1 (hp : Placed Execute.SegmentsRun.code k) {R it base : BitVec 64} {L T : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : rspOf st.data = R)
    (h : HeadPre R it base L T st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 3674) ∧ Div1Out R L T st.data st'.data)) st := by
  obtain ⟨perf, eff, hperf, heff, hTe, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts h.topo
  have honce := ProverX64V3Clmul.Runtime.TopologyAt.once h.topo
  let vars : Nat → BitVec 64 := fun j ↦
    if j = 0 then BitVec.ofNat 64 (L / (32 * T)) else BitVec.ofNat 64 (L % (32 * T))
  let env := renv R st.data (headRs it) [1] vars
  have hwf : env.WFRo := head_wf h vars
  have hb1 : env.base 1 = addrOf topologyLabel := rfl
  have hm : Match env headS st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩
      ⟨rfl, trivial⟩ trivial ⟨by
        show env.load 0 72 8 = env.base 2 + BitVec.ofInt 64 0
        rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word h.wIt,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (BitVec.add_zero _).symm, trivial⟩
  have hLv : env.load 0 24 8 = BitVec.ofNat 64 L :=
    show (Sym.load 0 (16 + 8) 8).eval env = _ from renv_word h.wL
  have hpv : env.load 1 0 8 = BitVec.ofNat 64 perf := by
    show (Sym.load 1 0 8).eval env = _
    exact ProverX64V3Clmul.Pool.Fixups.load0_eval (by rw [hb1]; exact hperf)
  have hev : env.load 1 8 8 = BitVec.ofNat 64 eff := load_eval (by rw [hb1]; exact heff)
  have hov : env.load 1 16 4 = BitVec.ofNat 64 0 := load_eval (by rw [hb1]; exact honce)
  have hperf64 := ProverX64V3Clmul.Pool.Fixups.wordAt_lt hperf
  have heff64 := ProverX64V3Clmul.Pool.Fixups.wordAt_lt heff
  have hT32 := h.T32
  have hL63 := h.L63
  have htS : tS.eval env = BitVec.ofNat 64 (32 * T) := by
    simp only [tS, Sym.eval]
    rw [hpv, hev]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Width.bits]
    rw [Nat.mod_eq_of_lt (show perf < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show eff < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show eff + perf < 2 ^ 64 by omega)]
    omega
  have hcTopo : cTopo.eval env = false := by
    simp only [cTopo, SBool.eval, Sym.eval, hov, CmpOp.apply, BinOp.apply]
    decide
  have hcT0 : cT0.eval env = false := by
    simp only [cT0, SBool.eval, htS, Sym.eval, CmpOp.apply, low_W64]
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 32 * T < 2 ^ 64 by omega)]
    omega
  have hcSmall : cSmall.eval env = decide (L < 2 ^ 32 ∧ 32 * T < 2 ^ 32) := by
    simp only [cSmall, SBool.eval, Sym.eval, htS]
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.load 0 24 8)
      (BitVec.ofNat 64 (32 * T))) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = _
    rw [hLv]
    exact shr_or_eq_zero (by omega) (by omega)
  obtain ⟨hrax2, hrcx2, hrdx2, hrsp2, hmem2⟩ := hA_S2
  -- The common end: from a match of `afterDiv`-like state at `L578`.
  have fin : ∀ (S : SState) (s : MachineState), Match env S s.data → s.pc = Host.addrOf (k + 3674) →
      S.reg .rsp = some (.ptr 0 8) → S.mem = [] → keepsAll S headKeep = true →
      S.reg .rax = some (.var 0) → S.reg .rdx = some (.var 1) →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        (st'.pc = Host.addrOf (k + 3674) ∧ Div1Out R L T st.data st'.data)) s :=
    fun S s hms hpcs hrs hmems hks hra hrd ↦ .done _ (.inr ⟨hpcs, hms.dmem_eq_ro hwf hmems,
      by rw [rspOf, hms.regs .rsp _ hrs]; exact (renv_ptr 0).trans (BitVec.add_zero _),
      fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hms.regs r v h) hks hr,
      hms.df, hms.regs .rax _ hra, hms.regs .rdx _ hrd⟩)
  refine walk_then hp hA_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcTopo) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcT0) (by decide),
      fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- The 32-bit `div`.
    simp only [CondsOk, AllOf, hcSmall, hcT0, hcTopo, and_true, decide_eq_true_eq] at hc1
    obtain ⟨hL32, hT32'⟩ := hc1
    obtain ⟨d1, pc1⟩ := s1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hra : reg d1 .rax = BitVec.ofNat 64 L := (hm1.regs .rax _ hrax2).trans hLv
    have hrc : reg d1 .rcx = BitVec.ofNat 64 (32 * T) := (hm1.regs .rcx _ hrcx2).trans htS
    have hq := udiv32_ofNat hL32 hT32'
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (run_infix hp div1_32) hm1 (by rw [hm1.regs .rdx _ hrdx2]; rfl)
      (by rw [show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hrc]
          exact low_ne_zero (.inl rfl) (by omega) hT32')
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.1]; rfl)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.2]; rfl))
      fun s ⟨hps, hms⟩ ↦ fin (afterDiv hA.S2) s hms hps aD1.1 aD1.2.1 aD1.2.2.1 aD1.2.2.2.1
        aD1.2.2.2.2
  · -- The 64-bit `div`, then `L578`.
    simp only [CondsOk, AllOf, hcSmall, hcT0, hcTopo, and_true] at hc1
    obtain ⟨d1, pc1⟩ := s1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hra : reg d1 .rax = BitVec.ofNat 64 L := (hm1.regs .rax _ hrax2).trans hLv
    have hrc : reg d1 .rcx = BitVec.ofNat 64 (32 * T) := (hm1.regs .rcx _ hrcx2).trans htS
    have hq := div64_apply L (32 * T) (by omega) (by omega)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
      (run_infix hp div1_64) hm1 (by rw [hm1.regs .rdx _ hrdx2]; rfl)
      (by rw [show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hrc]
          exact low64_ne_zero (by omega) (by omega))
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.1]; rfl)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.2]; rfl))
      fun s ⟨hps, hms⟩ ↦ ?_
    obtain ⟨hr64, hmem64, hra64, hrd64, hk64⟩ := hA64_S0
    exact walk_then hp hA64_eq hwf (by simp [AllOf, Stop.RetOk]) hps hms
      ⟨fun s' ⟨hm', _, hpc'⟩ ↦ fin _ s' hm' hpc' hr64 hmem64 hk64 hra64 hrd64, trivial⟩

end

end ProverX64V3Clmul.Pool.FinishCall
