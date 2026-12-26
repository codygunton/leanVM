module

public import ProverX64V3Clmul.Ntt.Gathered.Unst
public import ProverX64V3Clmul.Ntt.Gathered.Stg
public import ProverX64V3Clmul.Ntt.Gathered.Placed
public import ProverX64V3Clmul.Ntt.Gathered.ScrExit
public import ProverX64V3Clmul.Ntt.Gathered.ScrJob
public meta import ProverX64V3Clmul.Ntt.Gathered.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s task closure: the end, and the contract

- `Ok.eff_win`, `Ok.eff_out`: the claim's effect (`gatheredEff`) is the claim's memory in the window once its tasks'
  cells are done (`DEnd`), and the entry's off it.
- `Ok.finish`: from the passes' end (`c1516`) the borrow ends, the registers come back and the closure returns.
- `Ok.claim_run`: a claim, from the entry to the return or a stop.
- `gathered_spec`: the closure meets `GatheredRunSpec` from its placement, its callees' contracts
  (`GatheredCallees`) and the linked jump table (`GatheredJtElf`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunClosure0
open ProverX64V3Clmul.Ntt.Deep (RunLayersSpecD)
open ProverX64V3Clmul.Ntt.Transform (gaV gaV_own gaV_not gaBatch gaInvR)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverAsm.Statement.RawVec (ReserveSpecFor)

set_option Elab.async false

@[expose] public section

sym_walk w1516 := run code jt cuts c1516.i c1516.S

/-- The borrow's end in a leaf: the flag's `8` bytes hold it plus `1`. -/
def freed (S : SState) : Bool :=
  writesWithin S [(5, 0, 8)] &&
    (List.range 8).all fun i ↦ findWrite 5 i S.mem == some (.bin .add .W64 (.load 5 0 8) (.lit 1), i)

/-- The return, with or without the fence: the entry's registers, the borrow ended, nothing else written. -/
theorem w1516_ok : (exitOk 560 c1516.toCut w1516.S0 (.var 16) [(5, 0, 8)] && freed w1516.S0) = true := by
  decide +kernel

theorem code_0 : RunClosure0.code[0]? = some
    (.label "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_") := by
  decide +kernel

/-- The trampoline `gatheredRunVtableLabel`'s vtable holds: the closure. -/
theorem vtEntry_eq [Kraken.Labels] : vtEntry gatheredRunVtableLabel = Kraken.label!
    "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_" := by
  unfold vtEntry
  congr 1

namespace GCtx

/-- **The claim done**, at the closure's return: what `GatheredRunSpec` asks of a claim. -/
def Done [Host] (x : GCtx) (s : MachineState) : Prop :=
  s.pc = retOf x.m0 ∧ rspOf s.data = rspOf x.m0 + 8#64 ∧
    ∃ σ' lines', ClaimPost x.S (gatheredEff x.gp x.srcM (gaBatch x.src) x.w) (CellSame (x.tbs 0) x.off) x.σ0 σ' x.T
      x.lines lines' x.c x.m0 s.data ∧ RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 s.data ∧
      JobHeap σ' x.T x.tbs x.off lines' (fun _ ↦ []) s.data.dmem ∧ NewLiveIn x.σ0 σ' x.T x.lines lines' []

section
variable [Host] {x : GCtx} (hx : x.Ok)
include hx

/-- The tasks of a claim, by the row: a done cell's owner is a task of the claim, another's is none. -/
theorem Ok.own_iff {i : Nat} (hi : i < x.gp.held) (l : Nat) :
    x.DEnd (x.gp.firstRow + i) l ↔ ∃ t, gatheredOwnOf x.gp (gaBatch x.src) (x.gp.firstRow + i) = some t ∧
      x.c.start ≤ t ∧ t < x.c.stop := by
  obtain ⟨h1, h2⟩ := hx.blk_of_row hi
  have ho : gatheredOwnOf x.gp (gaBatch x.src) (x.gp.firstRow + i) =
      some ((x.gp.firstRow + i) % x.gp.step / gaBatch x.src) := ite_eq_left ⟨h1, h2⟩
  rw [ho]
  unfold DEnd gaBatch
  cases x.src.staged <;> simp

/-- **The claim's effect in the window**: the claim's memory there, its tasks' cells done. -/
theorem Ok.eff_win {d : DataMem} (h : x.Win x.DEnd d) {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) :
    d.get? p = (gatheredEff x.gp x.srcM (gaBatch x.src) x.w x.c x.m0.dmem).get? p := by
  have hN : 8 * (x.gp.held * x.n) ≤ 2 ^ 64 := by
    have := hx.geo.noWrap _ (List.mem_cons_self ..)
    simp only [winRegion, NoWrap] at this
    omega
  obtain ⟨e, hu⟩ := inRange_base hp
  generalize (p - x.w).toNat = u at e hu
  have hn := hx.nPos
  have hr : u / 8 / x.n < x.gp.held := by
    rw [Nat.div_lt_iff_lt_mul hn]
    have : x.len = x.gp.held * x.n := rfl
    omega
  have hl : u / 8 % x.n < x.n := Nat.mod_lt _ hn
  have hd := Nat.div_add_mod (u / 8) x.n
  have ep : winAddr x.w x.n x.gp.firstRow (x.gp.firstRow + u / 8 / x.n) (u / 8 % x.n) + BitVec.ofNat 64 (u % 8) =
    p := by
    unfold winAddr
    rw [Nat.add_sub_cancel_left, off_add, ← e, Nat.mul_comm (u / 8 / x.n), hd, Nat.div_add_mod]
  have h8 : ∀ y : K, u % 8 < y.toBytes.length := fun y ↦ by
    simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]; omega
  have hE := bytesAt_writeWin (d := x.m0.dmem) (w := x.w)
    (f := gaV x.gp x.srcM (gaBatch x.src) x.w x.c x.m0.dmem) (firstRow := x.gp.firstRow) hN hr hl
  have hE' := hE (u % 8) (h8 _)
  rw [ep] at hE'
  refine Eq.trans ?_ hE'.symm
  obtain ⟨hD, hnD⟩ := h _ hr _ hl
  by_cases hc : x.DEnd (x.gp.firstRow + u / 8 / x.n) (u / 8 % x.n)
  · obtain ⟨t, ho, ht⟩ := (hx.own_iff hr _).mp hc
    have := hD hc (u % 8) (h8 _)
    rw [ep] at this
    rw [this, gaV_own _ hx.gpOk ho ht]
    rfl
  · have := hnD hc (u % 8) (h8 _)
    rw [ep] at this
    rw [this, gaV_not _ hx.gpOk fun ha ↦ hc ((hx.own_iff hr _).mpr ?_)]
    · rfl
    · obtain ⟨t, ho, ht⟩ := (Option.any_eq_true _ _).mp ha
      exact ⟨t, ho, of_decide_eq_true ht⟩

omit [Host] hx in
/-- **The claim's effect off the window**: the entry's memory. -/
theorem eff_out :
    SameOutside x.m0.dmem (gatheredEff x.gp x.srcM (gaBatch x.src) x.w x.c x.m0.dmem) (InRange x.w (8 * x.len)) := by
  intro p hp
  unfold gatheredEff writeWin
  by_cases hN : 8 * (x.gp.held * x.gp.numNtts) ≤ 2 ^ 64
  · rw [get?_writeBytes _ _ _ _ _ hN]
    exact ite_eq_right hp
  · refine absurd ?_ hp
    show (p - x.w).toNat < 8 * (x.gp.held * x.gp.numNtts)
    omega

variable {k : Nat} (hp : Placed code k)
include hp

/-- **The end** (`c1516`): the borrow ends and the closure returns, the claim done. -/
theorem Ok.finish {st : MachineState} (h : AtK k x c1516 x.P1516 st) :
    Eventually (step1 Host.exe) x.Done st := by
  obtain ⟨g, hA⟩ := h
  obtain ⟨hg, -, l, len, hrun, -⟩ := hA.p
  have fin : ∀ s : MachineState, Match (c1516.envAt k g st.data) w1516.S0 s.data →
      s.pc = Int64.ofBitVec ((Sym.var 16).eval (c1516.envAt k g st.data)) → x.Done s := fun s hm hpc ↦ by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp w1516_ok
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc h1
    have hr := hx.release rfl hg hrun hA.wf hm h3 fun i hi ↦
      eq_of_beq (List.all_eq_true.mp h4 i (List.mem_range.mpr hi))
    obtain ⟨σ', l', hd, hh, hst, hj, hn⟩ := hx.job_post hr (fun p hp ↦ hx.eff_win hr.win hp) eff_out
    exact ⟨e1, e2, σ', l', ⟨hd, e3, hr.df, hh⟩, hst, hj, hn⟩
  exact At2.walk hp hA w1516 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ (fin s hm hpc), fun s ⟨hm, _, hpc⟩ ↦ .done _ (fin s hm hpc), trivial⟩

/-- **A claim runs**: from the closure's entry to its return, the claim done; or a stop. -/
theorem Ok.claim_run {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.Sc tb) (hplt : PltJmp "__tls_get_addr")
    (htb : x.tbs 0 = tb) (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt x.Sc)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc) (hset : MemsetSpec x.Sc)
    (hrl : RunLayersSpecD x.Sr) (hfill : ProverX64V3Clmul.Ntt.Fill.FillSpec)
    (hSc : ProverX64V3Clmul.Ntt.Fill.fillStack ≤ x.Sc) (hI : Inner k x) (helf : GatheredJtElf) :
    Eventually (step1 Host.exe) (fun s ↦ x.Done s ∨
      AtStop s) ⟨x.m0, Host.addrOf k⟩ := by
  refine Eventually.bind (entry_c102 hx hp htls hplt htb hreg hres hset) fun s h ↦ ?_
  rcases h with ⟨g, h⟩ | h
  · refine Eventually.bind (p := fun s ↦ AtK k x c1516 x.P1516 s ∨ AtStop s) (Eventually.bind (hx.s102 hp h)
      fun s h ↦ ?_) fun s h ↦ ?_
    · rcases h with ⟨l, h⟩ | ⟨l, h⟩
      · exact hx.unstaged hp helf hrl hI _ _ s (Nat.add_sub_of_le (Nat.le_of_lt hx.claim.1)) h
      · exact hx.stagedRun hp hrl hfill hSc hI _ (Nat.zero_add _) h
    · rcases h with h | h
      · exact (hx.finish hp h).mono fun _ h ↦ .inl h
      · exact .done _ (.inr h)
  · exact .done _ (.inr h)

end

end GCtx

/-- **The closure's callees**, for a claim on `S` bytes of stack, `tb` worker `0`'s thread-local block: those called
from its frame (`512` bytes below the entry's RSP) in `Sc` bytes, `run_layers` in `Sr`, `memcpy` of `run_layers`'
closures in `S0`. -/
structure GatheredCallees [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off Sc Sr S0 Sw : Nat) : Prop where
  sc : Sc + 56 + 512 ≤ S
  sr : Sr + 560 ≤ S
  scMin : 1600 ≤ Sc
  s0 : S0 + 1464 ≤ Sc
  tls : TlsGetAddrSpec rt Sc tb
  plt : PltJmp "__tls_get_addr"
  reg : ProverX64V3Clmul.Runtime.Register.RegisterSpec rt Sc
  res : ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt Sc
  set : MemsetSpec Sc
  rl : RunLayersSpecD Sr
  fill : ProverX64V3Clmul.Ntt.Fill.FillSpec
  rlPlaced : RlPlaced
  rtc : RuntimeContracts rt S0 Sw tb cell off

/-- **`GatheredPass::run`'s task closure meets its contract** from its placement, its callees' contracts and the
linked executable's jump table. -/
theorem gathered_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S : Nat} {cell : BitVec 64}
    {tbs : Nat → BitVec 64} {off Sc Sr S0 Sw : Nat} (hc : GatheredCallees rt S cell (tbs 0) off Sc Sr S0 Sw)
    (helf : GatheredJtElf) : GatheredRunSpec rt S cell tbs off := by
  intro T gp src stream msg env pass win ntt basep w ev tb hok hn hsg hstep hal hdt hcxa batch job ro rs hgr hcg c
    hcl σ lines m hm
  let x : GCtx :=
    { gp := gp, src := src, stream := stream, msg := msg, env := env, pass := pass, win := win, ntt := ntt,
      basep := basep, w := w, ev := ev, tb := tb, rt := rt, S := S, Sc := Sc, Sr := Sr, T := T, tbs := tbs, off := off,
      cell := cell, c := c, σ0 := σ, lines := lines, m0 := m }
  have hx : x.Ok := ⟨hok, hn, hsg, hstep, hal, hdt, hcxa, by
    show GRunOk gp src stream (winRegion w gp.numNtts gp.held) (gaInvR gp src env pass win ntt basep ev tb)
    rw [show gaInvR gp src env pass win ntt basep ev tb = [(env, 32), (pass, 193), (win, windowHdrBytes), (basep, 8)] ++
      ro by simp only [ro, gaInvR, List.append_assoc]; rfl]
    exact hgr, hc.sc, hc.sr, hcl, hm, (hcg 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcl.2.2)).1⟩
  have hI : Inner k x := hx.inner_placed hp hc.rlPlaced hc.rtc hc.s0 hc.scMin
  show Eventually (step1 Host.exe) (fun s ↦ x.Done s ∨ AtStop s) { data := m, pc := vtEntry gatheredRunVtableLabel }
  rw [vtEntry_eq, show Kraken.label! _ = Host.addrOf (k + 0) from hp.label code_0]
  exact hx.claim_run hp hc.tls hc.plt rfl hc.reg hc.res hc.set hc.rl hc.fill
    (Nat.le_trans (by decide) hc.scMin) hI helf

end

#guard_axioms gathered_spec

end ProverX64V3Clmul.Ntt.Gathered
