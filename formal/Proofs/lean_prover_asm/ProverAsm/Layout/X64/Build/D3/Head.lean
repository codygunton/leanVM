module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Runtime.BlocksSite
public import ProverAsm.Layout.X64.Build.Kit
public import ProverAsm.Layout.X64.Build.Fences

/-!
# The dispatch D3 of the build: its head and the inline call (x86-64)

- `head_run`, 1856 to 1892 or 2003: the environment of `witness::run`'s job goes into the frame, `IN_TASK` is set (its
`panic_fmt` is not
  reachable: it was clear), and `TOPOLOGY` (built) and the inputs choose the path: the dispatch only with two threads
  or
  more.
- `inl_visits`, 2003 to the trampoline's entry: `parallel::for_each` of the job, all tasks as one claim.
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Mle.FillTab (isAt retOk_of_isAt wordAt_of_bytesAt_n region_byte)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten)
open ProverAsm.Runtime.X64.DispSite (SiteC findWrite_none inW_spec)

@[expose] public section

/-- At the head's start: region 0 the frame's `2888` bytes, region 1 `IN_TASK`'s byte, region 2 `TOPOLOGY`'s 20. -/
def headS : SState := initRo [2] [2888, 1, 20] [(.rsp, .ptr 0 0), (.rax, .ptr 0 304)] [(topologyLabel, 2)] []
    [(.load 0 128 8, 1, 0)]

/-- The words that the head writes into the frame: `run`'s environment. -/
def headW : List Write :=
  [⟨0, 928, 8, .ptr 0 1344⟩, ⟨0, 1392, 8, .ptr 0 848⟩, ⟨0, 1384, 8, .ptr 0 320⟩, ⟨0, 1376, 8, .ptr 0 2192⟩,
      ⟨0, 1368, 8, .ptr 0 304⟩,
    ⟨0, 1360, 8, .reg .r12⟩, ⟨0, 1352, 8, .load 0 912 8⟩, ⟨0, 1344, 8, .ptr 0 816⟩,
        ⟨0, 2192, 8, .lit 18446744073709551615⟩,
    ⟨0, 816, 8, .reg .r15⟩, ⟨0, 336, 8, .lit 50⟩, ⟨0, 328, 8, .reg .rbp⟩, ⟨0, 320, 8, .load 0 1680 8⟩]

/-- The frame's bytes that the head writes (offset, size). -/
def headR : List (Nat × Nat) := [(320, 24), (816, 8), (928, 8), (1344, 56), (2192, 8)]

abbrev setU : SBool × Bool := (.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0)), true)
abbrev topoU : SBool × Bool := (.not (.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)), true)
abbrev twoU : SBool × Bool := (.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2), false)
abbrev oneU : SBool × Bool := (.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2), true)
abbrev fewU : SBool × Bool := (.cmp .ult .W64 (.reg .r12) (.lit 513), true)

def headRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .load 0 224 8),
      (.r15, .load 0 160 8)]

/-- **A leaf of the head's walk**: one of the two paths with the environment written, or a panic whose test cannot
hold.
-/
def headLeaf (lf : Leaf) : Bool :=
  isAt lf.stop && (((decide (lf.stop = .at 2003) && (lf.conds.contains oneU || lf.conds.contains fewU) || decide (lf.stop = .at 1892) && lf.conds.contains twoU) &&
    headRegs.all (fun p ↦ lf.S.reg p.1 == some p.2) && headW.all (fun w ↦ wroteAt w.r w.off w.n w.v lf.S.mem) &&
    wroteAt 1 0 1 (.lit 1) lf.S.mem && lf.S.mem.all (fun w ↦ w.r == 1 || w.r == 0 && SiteC.inW headR w) && writesIn
        [0, 1] lf.S) ||
    lf.conds.contains setU || lf.conds.contains topoU)

def headOk : Bool :=
  match run code jt [1892, 2003, 6913, 6920] 1856 headS with
  | some lv => lv.all headLeaf
  | none => false

/-- **After the head**, from the state `s0` at its start, with `TOPOLOGY`'s counts `perf` and `eff`. -/
structure HeadEnd [Host] (k : Nat) (F it : BitVec 64) (perf eff : Nat) (s0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 2003) ∧ ((perf + eff) % 2 ^ 64 < 2 ∨ (reg s0 .r12).toNat < 513) ∨ st.pc = Host.addrOf (k + 1892) ∧ 2 ≤ perf + eff
  rsp : rspOf st.data = F
  rbx : reg st.data .rbx = reg s0 .rbx
  r12 : reg st.data .r12 = reg s0 .r12
  r13 : reg st.data .r13 = reg s0 .r13
  r14 : reg st.data .r14 = BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 224) 8)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 160) 8)
  df : st.data.df = s0.df
  kept : Kept s0.dmem st.data.dmem
  task : WordAt st.data.dmem it 1 1
  off : ∀ q, q ≠ it → (∀ s ∈ headR, ¬ InRange (F + BitVec.ofNat 64 s.1) s.2 q) → st.data.dmem.get? q = s0.dmem.get? q
  data : WordAt st.data.dmem (F + 928#64) 8 (F + 1344#64).toNat
  pd : WordAt st.data.dmem (F + 1392#64) 8 (F + 848#64).toNat
  cp : WordAt st.data.dmem (F + 1384#64) 8 (F + 320#64).toNat
  sl : WordAt st.data.dmem (F + 1376#64) 8 (F + 2192#64).toNat
  dp : WordAt st.data.dmem (F + 1368#64) 8 (F + 304#64).toNat
  nInputs : WordAt st.data.dmem (F + 1360#64) 8 (reg s0 .r12).toNat
  inp : WordAt st.data.dmem (F + 1352#64) 8 (BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 912) 8)).toNat
  w : WordAt st.data.dmem (F + 1344#64) 8 (F + 816#64).toNat
  cap : WordAt st.data.dmem (F + 2192#64) 8 (2 ^ 64 - 1)
  written : WordAt st.data.dmem (F + 816#64) 8 (reg s0 .r15).toNat
  slots : WordAt st.data.dmem (F + 336#64) 8 50
  n : WordAt st.data.dmem (F + 328#64) 8 (reg s0 .rbp).toNat
  col : WordAt st.data.dmem (F + 320#64) 8 (BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 1680) 8)).toNat

/-- At the inline call's start: region 0 the frame's `2888` bytes and the `8` below it. -/
def inlS : SState := init [2896] [(.rsp, .ptr 0 8)]

def inlLeaf (lf : Leaf) : Bool :=
  decide (lf.stop = .call runTrampoline 2009) && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 936)
      &&
    lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.reg .rbx) &&
    [.r12, .r13, .r14, .r15].all (fun r ↦ lf.S.reg r == some (.reg r)) &&
    lf.S.mem.all (fun w ↦ w.r == 0 && SiteC.inW [(0, 8)] w) && writesIn [0] lf.S

/-- At the call itself (2008), the arguments set. -/
def inlMid (lf : Leaf) : Bool :=
  decide (lf.stop = .at 2008) && lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rdi == some (.ptr 0 936) &&
    lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.reg .rbx)

def inlOk : Bool :=
  match run code jt [2008] 2003 inlS with
  | some [mid] => inlMid mid && match run code jt [2009] 2008 mid.S with
    | some lv => lv.all inlLeaf
    | none => false
  | _ => false

/-- **At the inline call** (2008): the whole job as one claim of worker `0`. -/
structure InlAt [Host] (k : Nat) (F : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2008)
  rsp : rspOf st.data = F
  rdi : reg st.data .rdi = F + 928#64
  rsi : reg st.data .rsi = 0
  rdx : reg st.data .rdx = reg s0 .rbx

/-- **At the trampoline's entry**, from the state `s0` before the call's code. -/
structure InlEnd [Host] (k : Nat) (F : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! runTrampoline
  ret : retOf st.data = Host.addrOf (k + 2009)
  rsp : rspOf st.data = F - 8#64
  rdi : reg st.data .rdi = F + 928#64
  rsi : reg st.data .rsi = 0
  rdx : reg st.data .rdx = reg s0 .rbx
  regs : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st.data r = reg s0 r
  df : st.data.df = s0.df
  kept : Kept s0.dmem st.data.dmem
  same : SameOutside s0.dmem st.data.dmem (InRange (F - 8#64) 8)

end

theorem headOk_ok : headOk = true := by decide +kernel

theorem inlOk_ok : inlOk = true := by decide +kernel

public section

variable [Host] {k : Nat} {F it : BitVec 64}

/-- **The head**, with `IN_TASK` clear and `TOPOLOGY` built. -/
theorem head_run (hp : PlacedBut 2010 code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1856)) (hrsp : rspOf st.data =
    F)
    (hrax : reg st.data .rax = F + 304#64) (hfm : Mapped st.data.dmem F 2888) (hfn : NoWrap F 2888)
    (htn : NoWrap (addrOf topologyLabel) 20) (h01 : ¬ InRange F 2888 it) (h02 : Apart F 2888 (addrOf topologyLabel) 20)
    (h12 : ¬ InRange (addrOf topologyLabel) 20 it) (hit : WordAt st.data.dmem (F + BitVec.ofNat 64 128) 8 it.toNat)
    (h0 : WordAt st.data.dmem it 1 0) {perf eff : Nat} (hp0 : WordAt st.data.dmem (addrOf topologyLabel) 8 perf)
    (hp8 : WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff)
    (hp16 : WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0) :
    Eventually (step1 Host.exe) (HeadEnd k F it perf eff st.data) st := by
  let env : Env := { Env.ofMachine st.data [(F, 2888), (it, 1), (addrOf topologyLabel, 20)] with roRegions := [2] }
  have n1 : NoWrap it 1 := by unfold NoWrap; have := it.isLt; omega
  have a01 : Apart F 2888 it 1 := by
    unfold Apart
    rw [Sym.inRange_iff hfn] at h01
    have := it.isLt
    unfold NoWrap at hfn
    omega
  have a12 : Apart it 1 (addrOf topologyLabel) 20 := by
    unfold Apart
    rw [Sym.inRange_iff htn] at h12
    omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨h0.1, n1⟩, ⟨fun i hi ↦ ?_, htn⟩, trivial⟩ ?_
    · show (st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i)).isSome
      by_cases h8 : i < 8
      · exact hp0.1 i h8
      by_cases h16 : i < 16
      · have := hp8.1 (i - 8) (by omega)
        rwa [add_ofNat_add, show 8 + (i - 8) = i by omega] at this
      · have := hp16.1 (i - 16) (by omega)
        rwa [add_ofNat_add, show 16 + (i - 16) = i by omega] at this
    intro r r' b b' n n' hr hne g1 g2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp g1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp g2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases g1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases g2
      · exact a01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases g2
      · exact ProverX64V3Clmul.Trace.apart_symm a01
      · exact a12
  have hL128 : env.load 0 128 8 = it := by
    rw [eval_load (show WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 128) 8 _ from hit), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
  have hL10 : env.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (it + BitVec.ofNat 64 0) 1 0 by rw [BitVec.add_zero]; exact h0)
  have hL20 : env.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf by
        rw [BitVec.add_zero]; exact hp0)
  have hL28 : env.load 2 8 8 = BitVec.ofNat 64 eff := eval_load hp8
  have hL216 : env.load 2 16 4 = BitVec.ofNat 64 0 := eval_load hp16
  have hm : Match env headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrsp
    · exact hrax
    · show env.load 0 128 8 = it + BitVec.ofInt 64 0
      rw [hL128, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have bad : setU.1.eval env ≠ true ∧ topoU.1.eval env ≠ true := by
    constructor
    · simp only [SBool.eval, Sym.eval, hL10]; decide
    · simp only [SBool.eval, Sym.eval, hL216]; decide
  have hok := headOk_ok
  unfold headOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall := List.all_eq_true.mp hok
  have hisAt : ∀ lf ∈ lv, isAt lf.stop = true := fun lf hlf ↦ (Bool.and_eq_true_iff.mp (hall lf hlf)).1
  refine hp.walkFrom (by decide +kernel) hrun hwf (fun lf hlf ↦ retOk_of_isAt (hisAt lf hlf)) hpc hm fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  have hx := (Bool.and_eq_true_iff.mp (hall lf hlf)).2
  rcases Bool.or_eq_true_iff.mp hx with hx | hx
  swap
  · exact absurd (mem_of_allOf hcs6 (List.contains_iff_mem.1 hx)) bad.2
  rcases Bool.or_eq_true_iff.mp hx with hx | hx
  swap
  · exact absurd (mem_of_allOf hcs6 (List.contains_iff_mem.1 hx)) bad.1
  simp only [Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hst6, hrg6⟩, hw6⟩, wt6⟩, hmem6⟩, hwi6⟩ := hx
  have hb0 : env.regions[0]? = some (F, 2888) := rfl
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  have hmem6 := List.all_eq_true.mp hmem6
  have hrg : ∀ p ∈ headRegs, reg st6.data p.1 = p.2.eval env := fun p hp ↦
    hm6.regs _ _ (beq_iff_eq.1 (List.all_eq_true.mp hrg6 p hp))
  have hwv : ∀ w ∈ headW, WordAt st6.data.dmem (F + BitVec.ofNat 64 w.off) 8 (w.v.eval env).toNat := fun w hw ↦ by
    have hh := (by decide : ∀ w ∈ headW, w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 2888) w hw
    have h1 := List.all_eq_true.mp hw6 w hw
    rw [hh.1, hh.2.1] at h1
    exact wordAt_of_bytesAt_n (hm6.bytesAt_write hb0 hh.2.2 (wroteAt_get h1)) (w.v.eval env).isLt
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval env = F + BitVec.ofNat 64 o := fun o ↦ by
    show F + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  have hld : ∀ o : Nat, (Sym.load 0 o 8).eval env = BitVec.ofNat 64 (wordOf st.data.dmem (F + BitVec.ofNat 64 o) 8) :=
      fun o ↦
    ProverX64V3Clmul.Trace.load_eq_wordOf' env 0 o 8
  have pp : ∀ {c o : Nat}, (⟨0, c, 8, .ptr 0 (o : Int)⟩ : Write) ∈ headW →
      WordAt st6.data.dmem (F + BitVec.ofNat 64 c) 8 (F + BitVec.ofNat 64 o).toNat := fun hw ↦ by
    have := hwv _ hw
    rwa [hptr] at this
  refine .done _ ⟨?_, ?_, hrg (.rbx, .reg .rbx) (by simp [headRegs]), hrg (.r12, .reg .r12) (by simp [headRegs]),
      hrg (.r13, .reg .r13)
    (by simp [headRegs]),
    (hrg (.r14, .load 0 224 8) (by simp [headRegs])).trans (hld 224),
    (hrg (.r15, .load 0 160 8) (by simp [headRegs])).trans (hld 160), hm6.df,
      hm6.kept_ro hwf, ?_, fun q h1 h2 ↦ ?_,
    pp (c := 928) (o := 1344) (by decide), pp (c := 1392) (o := 848) (by decide), pp (c := 1384) (o := 320) (by decide),
    pp (c := 1376) (o := 2192) (by decide), pp (c := 1368) (o := 304) (by decide), hwv ⟨0, 1360, 8, .reg .r12⟩ (by
        decide), ?_,
    pp (c := 1344) (o := 816) (by decide), hwv ⟨0, 2192, 8, .lit 18446744073709551615⟩ (by decide),
        hwv ⟨0, 816, 8, .reg .r15⟩ (by decide),
    hwv ⟨0, 336, 8, .lit 50⟩ (by decide), hwv ⟨0, 328, 8, .reg .rbp⟩ (by decide), ?_⟩
  · rcases Bool.or_eq_true_iff.mp hst6 with hs | hs
    · obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp hs
      rw [of_decide_eq_true hs] at hpc6
      refine .inl ⟨hpc6, (Bool.or_eq_true_iff.mp hc).imp (fun hc ↦ ?_) fun hc ↦ ?_⟩
      · have h1 := mem_of_allOf hcs6 (List.contains_iff_mem.1 hc)
        simp only [SBool.eval, Sym.eval, hL20, hL28, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at h1
        have h2 : (BitVec.ofNat 64 eff + BitVec.ofNat 64 perf).toNat < 2 := by simpa [BitVec.ult] using h1
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
        omega
      · have h1 := mem_of_allOf hcs6 (List.contains_iff_mem.1 hc)
        simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h1
        have h2 : (env.regs .r12).toNat < 513 := by simpa [BitVec.ult] using h1
        exact h2
    · obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp hs
      rw [of_decide_eq_true hs] at hpc6
      refine .inr ⟨hpc6, ?_⟩
      have h1 := mem_of_allOf hcs6 (List.contains_iff_mem.1 hc)
      simp only [SBool.eval, Sym.eval, hL20, hL28, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at h1
      have h2 : ¬ (BitVec.ofNat 64 eff + BitVec.ofNat 64 perf).toNat < 2 := by simpa [BitVec.ult] using h1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
      omega
  · refine (hrg (.rsp, .ptr 0 0) (by simp [headRegs])).trans ?_
    show F + BitVec.ofInt 64 0 = F
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  · have := wordAt_of_bytesAt_n (x := 1#64) (n := 1) (hm6.bytesAt_write hb1 (by decide) (v := .lit 1) (wroteAt_get wt6))
      (by decide)
    rwa [BitVec.add_zero] at this
  · by_cases hf : InRange F 2888 q
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hf
      refine region_byte hm6 hb0 hi (findWrite_none fun w hw hr hin ↦ ?_)
      have := hmem6 w hw
      simp only [hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with h0 | ⟨-, h0⟩
      · cases h0
      · obtain ⟨s, hs, g1, g2⟩ := inW_spec h0
        refine h2 s hs ?_
        rw [show i = s.1 + (i - s.1) by omega, ← add_ofNat_add]
        exact inR _ (by omega)
    · exact get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb; cases hb; exact hf hin
        · rw [hb1] at hb; cases hb
          obtain ⟨j, hj, he⟩ := inRange_eq hin
          obtain rfl : j = 0 := by omega
          exact h1 (he.trans (BitVec.add_zero _))
  · have := hwv ⟨0, 1352, 8, .load 0 912 8⟩ (by decide)
    rw [hld 912] at this
    exact this
  · have := hwv ⟨0, 320, 8, .load 0 1680 8⟩ (by decide)
    rw [hld 1680] at this
    exact this

/-- **The inline call**, to the trampoline's entry, by the call. -/
theorem inl_visits (hp : PlacedBut 2010 code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2003)) (hrsp : rspOf st.data =
    F)
    (hfm : Mapped st.data.dmem (F - 8#64) 2896) (hfn : NoWrap (F - 8#64) 2896) :
    Eventually (step1 Host.exe) (fun v ↦ InlAt k F st.data v ∧ Eventually (step1 Host.exe) (InlEnd k F st.data) v) st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 2896)] (fun _ ↦ 0) (Host.addrOf (k + 2009)).toBitVec
  have hwf : env.WFRo := Env.WF.toWFRo (Env.wf_of ⟨⟨hfm, hfn⟩, trivial⟩ (List.pairwise_singleton _ _))
  have h88 : F - 8#64 + BitVec.ofNat 64 8 = F := BitVec.sub_add_cancel ..
  have hm : Match env inlS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 ((8 : Nat) : Int)
    rw [BitVec.ofInt_natCast, h88]
    exact hrsp
  have hok := inlOk_ok
  unfold inlOk at hok
  split at hok
  swap
  · cases hok
  rename_i mid hrun1
  obtain ⟨hmid, hok⟩ := Bool.and_eq_true_iff.mp hok
  simp only [inlMid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmid
  obtain ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩ := hmid
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall : ∀ lf ∈ lv, inlLeaf lf = true := List.all_eq_true.mp hok
  have hstop : ∀ lf ∈ lv, lf.stop = .call runTrampoline 2009 := fun lf hlf ↦ by
    have := hall lf hlf
    simp only [inlLeaf, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1.1.1
  have h936 : F - 8#64 + BitVec.ofInt 64 ((936 : Nat) : Int) = F + 928#64 := by
    rw [BitVec.ofInt_natCast]
    bv_omega
  refine hp.walkFrom (by decide +kernel) hrun1 hwf (fun lf hlf ↦ by rw [List.mem_singleton.1 hlf, m1]; trivial) hpc hm fun lf hlf st5 h5 ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨hm5, -, hpc5⟩ := h5
  rw [m1] at hpc5
  have hsp5 : rspOf st5.data = F := by
    refine (hm5.regs _ _ m2).trans ?_
    show F - 8#64 + BitVec.ofInt 64 ((8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, h88]
  refine .done _ ⟨⟨hpc5, hsp5, (hm5.regs _ _ m3).trans h936, hm5.regs _ _ m4, hm5.regs _ _ m5⟩, ?_⟩
  refine hp.walkFrom (by decide +kernel) hrun hwf (fun lf hlf ↦ by rw [hstop lf hlf]; exact rfl) hpc5 hm5 fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, -, hpc6⟩ := h6
  rw [hstop lf hlf] at hpc6
  have hx := hall lf hlf
  simp only [inlLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨-, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩, hmem6⟩, hwi6⟩ := hx
  have hb0 : env.regions[0]? = some (F - 8#64, 2896) := rfl
  have hsp : rspOf st6.data = F - 8#64 := (hm6.regs _ _ r1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  refine .done _ ⟨hpc6.1, hpc6.2, hsp, ?_, hm6.regs _ _ r3, hm6.regs _ _ r4, fun r hr ↦
      hm6.regs _ _ (beq_iff_eq.1 (List.all_eq_true.mp r5 r hr)),
    hm6.df,
    hm6.kept_ro hwf, fun q hq ↦ ?_⟩
  · refine (hm6.regs _ _ r2).trans ?_
    show F - 8#64 + BitVec.ofInt 64 ((936 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
    bv_omega
  · by_cases hf : InRange (F - 8#64) 2896 q
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hf
      refine region_byte hm6 hb0 hi (findWrite_none fun w hw hr hin ↦ ?_)
      have := List.all_eq_true.mp hmem6 w hw
      simp only [Bool.and_eq_true] at this
      obtain ⟨s, hs, g1, g2⟩ := inW_spec this.2
      obtain rfl := List.mem_singleton.1 hs
      simp only at g1 g2
      exact hq (inR _ (by omega))
    · exact get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hf hin

end

#guard_axioms head_run
#guard_axioms inl_visits

end ProverAsm.Layout.X64.Build.D3
