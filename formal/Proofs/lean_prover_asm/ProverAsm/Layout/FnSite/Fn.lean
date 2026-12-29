module

public import ProverAsm.Layout.FnSite.Cfg
import ProverAsm.Heavy

/-!
# A function that dispatches one job: its code around the site (x86-64)

`FnC` is a site (`SiteC`) with the function's code before and after it: the test of `IN_TASK` and of the counts of
tasks and threads (from `head`,
`__tls_get_addr`'s return), which sets `IN_TASK`; the inline path (from `inl`), which calls the job's trampoline on
all tasks when the height is not
zero; and the exit (from the site's end `fin`), which clears `IN_TASK`, takes the saved registers from the frame and
returns. RBP holds `IN_TASK`'s
address from the head on. `FnC.Ok` are the checks on the walks, each decided by the kernel.

- `head_run`: to `POOL`'s test with two threads or more, or to the inline path.
- `inl_run`: to the site's end when the height is zero, or to the trampoline's entry.
- `exit_run`: to the return.
-/

namespace ProverAsm.Layout.FnSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.FillTab (isAt retOk_of_isAt wordAt_of_bytesAt_n)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten)

@[expose] public section

/-- **A function's code around its site**: `hR` holds the height, `tramp` is the job's trampoline. -/
structure FnC extends SiteC where
  head : Nat
  inl : Nat
  hR : Reg64
  tramp : Label

namespace FnC

variable (C : FnC)

/-- `IN_TASK`'s address after `__tls_get_addr`'s return. -/
abbrev itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)

/-- At `__tls_get_addr`'s return: region 0 the frame, region 1 `IN_TASK`, region 2 `TOPOLOGY`. -/
def headS : SState := initRo [2] [C.fsz, 1, 20] [(.rsp, .ptr 0 0)] [(topologyLabel, 2)] [] [(itS, 1, 0)]

/-- The number of threads, as the code adds it. -/
abbrev thrU : Sym := .bin .add .W64 (.load 2 8 8) (.load 2 0 8)

/-- Fewer than two threads. -/
abbrev oneU : SBool := (SBool.cmp .ult .W64 thrU (.lit 1)).or (.cmp .eq .W64 thrU (.lit 1))

/-- Fewer than two tasks. -/
abbrev fewU : SBool := .cmp .ult .W64 (.reg C.nR) (.lit 2)

/-- The other exits' tests: a dispatch in a task, `TOPOLOGY` not set up. -/
abbrev headBad : List (SBool × Bool) :=
  [((SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not, true),
    ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not, true)]

/-- **A leaf of the head's walk.** -/
def headLeaf (lf : Leaf) : Bool :=
  isAt lf.stop && (((decide (lf.stop = .at C.start) && lf.conds.contains (oneU, false) ||
    decide (lf.stop = .at C.inl) && (lf.conds.contains (oneU, true) || lf.conds.contains (C.fewU, true))) &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rbp == some itS &&
    (C.nR :: C.hR :: C.envR.toList).all (fun r ↦ lf.S.reg r == some (.reg r)) && lf.S.mem.all
        (fun w ↦ w.r == 1) && writesIn [1] lf.S &&
    wroteAt 1 0 1 (.lit 1) lf.S.mem) || headBad.any fun c ↦ lf.conds.contains c)

/-- The slow paths that the head's walk ends at. -/
def headX (jt : List (Nat × Nat)) (a b : Nat) : List Nat := (jt.filter fun p ↦ decide (a ≤ p.1 ∧ p.1 < b)).map Prod.snd

def headOk : Bool :=
  match run C.code C.jt (C.start :: C.inl :: (headX C.jt C.head C.start).filter (C.start < ·)) C.head C.headS with
  | some lv => lv.all C.headLeaf
  | none => false

/-- At the inline path: region 0 the 8 bytes below the frame and the frame. -/
def inlS : SState := init [8 + C.fsz] [(.rsp, .ptr 0 8)]

/-- No row. -/
abbrev noRow : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg C.hR) (.reg C.hR)) (.lit 0)

/-- **A leaf of the inline path's walk.** -/
def inlLeaf (lf : Leaf) : Bool :=
  lf.S.reg .rbp == some (.reg .rbp) &&
    ((decide (lf.stop = .at C.fin) && lf.conds.contains (C.noRow, true) && lf.S.reg .rsp == some (.ptr 0 8) && decide
        (lf.S.mem = []) &&
      writesIn [] lf.S) ||
    (decide (lf.stop = .call C.tramp C.fin) && lf.conds.contains (C.noRow, false) && lf.S.reg .rdi == some (.ptr 0
        (8 + C.env : Nat)) &&
      lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.reg C.nR) && lf.S.reg .rsp == some (.ptr 0 0) &&
      decide (lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) && writesIn [0] lf.S))

def inlOk : Bool :=
  match run C.code C.jt [C.fin] C.inl C.inlS with
  | some lv => lv.all C.inlLeaf
  | none => false

/-- At the site's end: region 0 the frame, region 1 `IN_TASK` at RBP. -/
def exS : SState := initRo [0] [C.fsz, 1] [(.rsp, .ptr 0 0)] [] [] [(.reg .rbp, 1, 0)]

/-- The saved registers' slots, from the frame's bottom. -/
def saved : List (Reg64 × Nat) :=
  [(.rbx, C.fsz - 56), (.r12, C.fsz - 48), (.r13, C.fsz - 40), (.r14, C.fsz - 32), (.r15, C.fsz - 24), (.rbp,
      C.fsz - 16)]

/-- **A leaf of the exit's walk**: the return. -/
def exLeaf (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 0 (C.fsz - 8) 8)) && lf.S.reg .rsp == some (.ptr 0 C.fsz) &&
    C.saved.all (fun p ↦ lf.S.reg p.1 == some (.load 0 p.2 8)) && lf.S.mem.all (fun w ↦ w.r == 1) && writesIn
        [1] lf.S &&
    wroteAt 1 0 1 (.lit 0) lf.S.mem

def exOk : Bool :=
  match run C.code C.jt [] C.fin C.exS with
  | some lv => lv.all C.exLeaf
  | none => false

/-- **The checks on the function's code around the site.** -/
structure Ok : Prop where
  site : C.toSiteC.Ok
  head : C.headOk = true
  inl : C.inlOk = true
  ex : C.exOk = true
  size : 56 ≤ C.fsz
  rbp : C.regs = [(.rbp, .kept)]

end FnC

end

public section

variable {C : FnC}

section
variable [Host] {k : Nat} {F it : BitVec 64} {st : MachineState} {T : Nat}

/-- **The end of the head's walk**, from `s0`: `IN_TASK` set; the inline path only with one thread or with fewer than
two tasks. -/
structure HeadEnd (C : FnC) (k : Nat) (F it : BitVec 64) (T : Nat) (s0 : MachineData) (st : MachineState) : Prop where
  pc : (st.pc = Host.addrOf (k + C.start) ∧ 2 ≤ T) ∨
    (st.pc = Host.addrOf (k + C.inl) ∧ (T % 2 ^ 64 < 2 ∨ (reg s0 C.nR).toNat < 2))
  rsp : rspOf st.data = F
  rbp : reg st.data .rbp = it
  regs : ∀ r ∈ C.nR :: C.hR :: C.envR.toList, reg st.data r = reg s0 r
  df : st.data.df = false
  kept : Kept s0.dmem st.data.dmem
  off : ∀ q, ¬ InRange it 1 q → st.data.dmem.get? q = s0.dmem.get? q
  set : WordAt st.data.dmem it 1 1

/-- **The head**, from `__tls_get_addr`'s return: `IN_TASK` clear, `TOPOLOGY` set up. -/
theorem head_run (hC : C.Ok) (hp : Placed C.code k) (hpc : st.pc = Host.addrOf (k + C.head)) (hrsp : rspOf st.data = F)
    (hrax : reg st.data .rax + addrOf inTaskDtpoffLabel = it) (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem F C.fsz) (hfn : NoWrap F C.fsz) (hi : WordAt st.data.dmem it 1 0)
        (ht : TopologyAt T st.data.dmem)
    (htn : NoWrap (addrOf topologyLabel) 20) (h01 : Apart F C.fsz it 1) (h02 : Apart F C.fsz (addrOf topologyLabel) 20)
    (h12 : Apart it 1 (addrOf topologyLabel) 20) : Eventually (step1 Host.exe) (HeadEnd C k F it T st.data) st := by
  obtain ⟨perf, eff, hperf, heff, hTT, -⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts ht
  let env : Env := { Env.ofMachine st.data [(F, C.fsz), (it, 1), (addrOf topologyLabel, 20)] with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨hi.1, it.isLt⟩, ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped ht,
        htn⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact ProverX64V3Clmul.Trace.apart_symm h01
      · exact h12
  have hits : FnC.itS.eval env = it := by
    show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = it
    rw [ProverX64V3Clmul.Trace.add_apply]
    exact hrax
  have hm : Match env C.headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show rspOf st.data = F + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrsp
    · show FnC.itS.eval env = it + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hits
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (it + BitVec.ofNat 64 0) 1 0
    rw [BitVec.add_zero]; exact hi)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 := eval_load (ProverX64V3Clmul.Runtime.TopologyAt.once ht)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
    rw [BitVec.add_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff := eval_load heff
  have bad : ∀ c ∈ FnC.headBad, c.1.eval env ≠ c.2 := by
    intro c hc
    simp only [FnC.headBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [SBool.eval, Sym.eval, hL1]; decide
    · simp only [SBool.eval, Sym.eval, hL2]; decide
  have hx : FnC.thrU.eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
    rw [hLe, hLp, ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  have few : (FnC.oneU.eval env = true → T % 2 ^ 64 < 2) ∧ (C.fewU.eval env = true → (reg st.data C.nR).toNat < 2) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change (CmpOp.apply .ult .W64 (FnC.thrU.eval env) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (FnC.thrU.eval env)
        (BitVec.ofNat 64 1)) = true at h
      rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
        ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rw [hTT, Nat.add_comm perf eff]
      omega
    · change CmpOp.apply .ult .W64 (reg st.data C.nR) (BitVec.ofNat 64 2) = true at h
      have h' := h
      rw [show reg st.data C.nR = BitVec.ofNat 64 (reg st.data C.nR).toNat from by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
        ProverX64V3Clmul.Trace.ult_apply (BitVec.isLt _) (by decide)] at h'
      exact of_decide_eq_true h'
  have two : FnC.oneU.eval env = false → 2 ≤ T := fun h ↦ by
    change (CmpOp.apply .ult .W64 (FnC.thrU.eval env) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (FnC.thrU.eval env)
        (BitVec.ofNat 64 1)) = false at h
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)] at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    have := Nat.mod_le (eff + perf) (2 ^ 64)
    omega
  have hok := hC.head
  unfold FnC.headOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall := List.all_eq_true.mp hok
  have hisAt : ∀ lf ∈ lv, isAt lf.stop = true := fun lf hlf ↦ (Bool.and_eq_true_iff.mp (hall lf hlf)).1
  refine walk_cases hp hrun hwf (fun lf hlf ↦ retOk_of_isAt (hisAt lf hlf)) hpc hm fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall lf hlf)).2 with hx | hx
  swap
  · obtain ⟨c, hc, hcin⟩ := List.any_eq_true.1 hx
    exact absurd (mem_of_allOf hcs6 (List.contains_iff_mem.1 hcin)) (bad c hc)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨hst6, hsp6⟩, hbp6⟩, hkp6⟩, -⟩, hwi6⟩, w1⟩ := hx
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  refine .done _ ⟨?_, ?_, (hm6.regs _ _ hbp6).trans hits, fun r hr ↦ hm6.regs _ _ (beq_iff_eq.1
      (List.all_eq_true.mp hkp6 r hr)), hm6.df.trans hdf,
    hm6.kept_ro hwf, fun q hq ↦ get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ ?_, ?_⟩
  · rcases hst6 with ⟨h, hc⟩ | ⟨h, hc⟩
    · rw [h] at hpc6
      exact .inl ⟨hpc6, two (mem_of_allOf hcs6 (List.contains_iff_mem.1 hc))⟩
    · rw [h] at hpc6
      exact .inr ⟨hpc6, hc.imp (fun hc ↦ few.1 (mem_of_allOf hcs6 (List.contains_iff_mem.1 hc)))
        fun hc ↦ few.2 (mem_of_allOf hcs6 (List.contains_iff_mem.1 hc))⟩
  · refine (hm6.regs _ _ hsp6).trans ?_
    show F + BitVec.ofInt 64 0 = F
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    rw [hb1] at hb; cases hb; exact hq hin
  · have := wordAt_of_bytesAt_n (x := 1#64) (hm6.bytesAt_write hb1 (by decide) (wroteAt_get w1)) (by decide)
    rwa [BitVec.add_zero] at this

/-- **The end of the inline path's walk**, from `s0`: no row, or the trampoline's entry. -/
@[expose] def InlEnd (C : FnC) (k : Nat) (F : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop :=
  reg st.data .rbp = reg s0 .rbp ∧ st.data.df = false ∧
    ((st.pc = Host.addrOf (k + C.fin) ∧ (reg s0 C.hR).toNat = 0 ∧ rspOf st.data = F ∧ st.data.dmem = s0.dmem) ∨
      (st.pc = Kraken.label! C.tramp ∧ (reg s0 C.hR).toNat ≠ 0 ∧ retOf st.data = Host.addrOf (k + C.fin) ∧
          rspOf st.data = F - 8#64 ∧
        reg st.data .rdi = F + BitVec.ofNat 64 C.env ∧ reg st.data .rsi = 0#64 ∧ reg st.data .rdx = reg s0 C.nR ∧
        Kept s0.dmem st.data.dmem ∧ ∀ q, ¬ InRange (F - 8#64) 8 q → st.data.dmem.get? q = s0.dmem.get? q))

/-- **The inline path**, to the trampoline's entry. -/
theorem inl_run (hC : C.Ok) (hp : Placed C.code k) (hpc : st.pc = Host.addrOf (k + C.inl)) (hrsp : rspOf st.data = F)
    (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem (F - 8#64) (8 + C.fsz)) (hfn : NoWrap (F - 8#64) (8 + C.fsz)) :
    Eventually (step1 Host.exe) (InlEnd C k F st.data) st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 8 + C.fsz)] (fun _ ↦ 0) (Host.addrOf (k + C.fin)).toBitVec
  have hb0 : env.regions[0]? = some (F - 8#64, 8 + C.fsz) := rfl
  have e8 : F - 8#64 + 8#64 = F := BitVec.sub_add_cancel _ _
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have hr3 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm : Match env C.inlS st.data := by
    refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp]
    exact e8.symm
  have hz : C.noRow.eval env = decide ((reg st.data C.hR).toNat = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data C.hR) (reg st.data C.hR)) (BitVec.ofNat 64 0) = _
    generalize reg st.data C.hR = x
    simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩
  have hok := hC.inl
  unfold FnC.inlOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall := List.all_eq_true.mp hok
  refine walk_cases hp hrun hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st6 h6 ↦ ?_
  · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall lf hlf)).2 with hx | hx <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    · rw [hx.1.1.1.1]; trivial
    · rw [hx.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  obtain ⟨hbp, hx⟩ := Bool.and_eq_true_iff.mp (hall lf hlf)
  refine .done _ ⟨hm6.regs _ _ (beq_iff_eq.1 hbp), hm6.df.trans hdf, ?_⟩
  rcases Bool.or_eq_true_iff.mp hx with hx | hx <;> simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  · obtain ⟨⟨⟨⟨hs, hc⟩, hsp⟩, -⟩, hw⟩ := hx
    rw [hs] at hpc6
    have hc := mem_of_allOf hcs6 (List.contains_iff_mem.1 hc)
    rw [show (C.noRow, true).1 = C.noRow from rfl, hz] at hc
    refine .inl ⟨hpc6, of_decide_eq_true hc, (hm6.regs _ _ hsp).trans e8, Std.ExtHashMap.ext_getElem? fun q ↦ ?_⟩
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact get?_of_unwritten hm6 hwf hw fun r hr ↦ absurd hr List.not_mem_nil
  · obtain ⟨⟨⟨⟨⟨⟨⟨hs, hc⟩, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩, hw⟩ := hx
    rw [hs] at hpc6
    have hc := mem_of_allOf hcs6 (List.contains_iff_mem.1 hc)
    rw [show (C.noRow, false).1 = C.noRow from rfl, hz] at hc
    refine .inr ⟨hpc6.1, of_decide_eq_false hc, hpc6.2, ?_, ?_, hm6.regs _ _ hsi, hm6.regs _ _ hdx, hm6.kept_ro hwf,
        fun q hq ↦ ?_⟩
    · refine (hm6.regs _ _ hsp).trans ?_
      show F - 8#64 + BitVec.ofInt 64 0 = _
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    · refine (hm6.regs _ _ hdi).trans ?_
      show F - 8#64 + BitVec.ofInt 64 ((8 + C.env : Nat) : Int) = _
      rw [BitVec.ofInt_natCast, BitVec.ofNat_add, ← BitVec.add_assoc, show F - 8#64 + BitVec.ofNat 64 8 = F from e8]
    · by_cases hf : InRange (F - 8#64) (8 + C.fsz) q
      · obtain ⟨i, hi, rfl⟩ := inRange_split hf
        refine ProverX64V3Clmul.Mle.FillTab.region_byte hm6 hb0 hi (findWrite_none fun w hw' hr hin ↦ ?_)
        rw [hmem, List.mem_singleton] at hw'
        subst hw'
        exact hq (inRange_ofLt (by simpa using hin.2))
      · exact get?_of_unwritten hm6 hwf hw fun r hr b sz hb hin ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          rw [hb0] at hb; cases hb; exact hf hin

/-- **The return**, from the site's end at `s0`: the saved registers from the frame, `IN_TASK` clear. -/
structure ExitEnd (C : FnC) (F it : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 (C.fsz - 8)) 8))
  rsp : rspOf st.data = F + BitVec.ofNat 64 C.fsz
  regs : ∀ p ∈ C.saved, reg st.data p.1 = BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 p.2) 8)
  df : st.data.df = false
  kept : Kept s0.dmem st.data.dmem
  off : ∀ q, ¬ InRange it 1 q → st.data.dmem.get? q = s0.dmem.get? q
  clear : WordAt st.data.dmem it 1 0

/-- **The exit**: `IN_TASK` cleared, the frame dropped, the return. -/
theorem exit_run (hC : C.Ok) (hp : Placed C.code k) (hpc : st.pc = Host.addrOf (k + C.fin)) (hrsp : rspOf st.data = F)
    (hrbp : reg st.data .rbp = it) (hdf : st.data.df = false) (hfm : Mapped st.data.dmem F C.fsz) (hfn : NoWrap F C.fsz)
    (hi : (st.data.dmem.get? it).isSome) (h01 : Apart F C.fsz it 1) :
    Eventually (step1 Host.exe) (ExitEnd C F it st.data) st := by
  let env : Env := { Env.ofMachine st.data [(F, C.fsz), (it, 1)] with roRegions := [0] }
  have hb0 : env.regions[0]? = some (F, C.fsz) := rfl
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  have him : Mapped st.data.dmem it 1 := fun i hi1 ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact hi
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨him, it.isLt⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    obtain rfl : r' = 0 := by omega
    cases h1
    cases h2
    exact ProverX64V3Clmul.Trace.apart_symm h01
  have hm : Match env C.exS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf st.data = F + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrsp
    · show reg st.data .rbp = it + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrbp
  have hld : ∀ o, o + 8 ≤ C.fsz → env.load 0 o 8 = BitVec.ofNat 64 (wordOf st.data.dmem (F + BitVec.ofNat 64 o) 8) :=
      fun o ho ↦
    eval_load (by
      refine ⟨fun i hi ↦ ?_, rfl⟩
      show (st.data.dmem.get? (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome
      rw [add_ofNat_add]
      exact hfm _ (by omega))
  have hok := hC.ex
  unfold FnC.exOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall := List.all_eq_true.mp hok
  have hsz := hC.size
  refine walk_cases hp hrun hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st6 h6 ↦ ?_
  · have hx := hall lf hlf
    simp only [FnC.exLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    rw [hx.1.1.1.1.1]; trivial
  obtain ⟨hm6, -, hpc6⟩ := h6
  have hx := hall lf hlf
  simp only [FnC.exLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨hs, hsp⟩, hsv⟩, -⟩, hw⟩, w1⟩ := hx
  rw [hs] at hpc6
  refine .done _ ⟨?_, ?_, fun p hp' ↦ ?_, hm6.df.trans hdf, hm6.kept_ro hwf,
      fun q hq ↦ get?_of_unwritten hm6 hwf hw fun r hr b sz hb hin ↦ ?_, ?_⟩
  · refine Eq.trans hpc6 ?_
    show Int64.ofBitVec (env.load 0 (C.fsz - 8) 8) = _
    rw [hld _ (by omega)]
  · refine (hm6.regs _ _ hsp).trans ?_
    show F + BitVec.ofInt 64 (C.fsz : Int) = _
    rw [BitVec.ofInt_natCast]
  · refine (hm6.regs _ _ (beq_iff_eq.1 (List.all_eq_true.mp hsv p hp'))).trans (hld _ ?_)
    simp only [FnC.saved, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    rw [hb1] at hb; cases hb; exact hq hin
  · have := wordAt_of_bytesAt_n (x := 0#64) (hm6.bytesAt_write hb1 (by decide) (wroteAt_get w1)) (by decide)
    rwa [BitVec.add_zero] at this

end

end

#guard_axioms ProverAsm.Layout.FnSite.head_run
#guard_axioms ProverAsm.Layout.FnSite.inl_run
#guard_axioms ProverAsm.Layout.FnSite.exit_run

end ProverAsm.Layout.FnSite
