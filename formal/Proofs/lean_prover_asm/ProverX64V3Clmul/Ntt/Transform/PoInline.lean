module

public import ProverX64V3Clmul.Ntt.Transform.PoPass
public import ProverX64V3Clmul.Ntt.Transform.GaCuts
public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverAsm.Runtime.Drain
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.GaCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch, the inline path: the call of the task closure

From directive 728 (`c728`, `Call.InlAt`) the call enters `GatheredPass::run`'s task closure, with every task as one
claim of worker `0`. This module has the call's walk and the job's inputs in memory at the closure's entry
(`Call.runInv`). The closure is not run.

**The premises** beside `Call.PubShared` are `Call.InlShared`: `IN_TASK`'s byte is in none of the job's inputs, and the
window's record is data memory up to its padding. `TransformPre` states neither. `inlShared_of_mem` gives `InlShared`
from `TransformPreOnce`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-! ## The call -/

sym_walk wIn := run AdditiveNttF64Transform.code jt [729] c728.i c728.S

/-- What the call writes: its return address. -/
def limRet : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The registers at the closure's entry. -/
theorem wIn_regs : wIn.S0.reg .rsp = some (.ptr 0 0) ∧ wIn.S0.reg .rdi = some (.ptr 0 216) ∧
    wIn.S0.reg .rsi = some (.lit 0) ∧ wIn.S0.reg .rdx = some (.var 87) ∧ writesWithin wIn.S0 limRet = true := by
  decide +kernel

section
variable [Kraken.Labels]

/-- The job's trampoline is the closure. -/
theorem runEntry_eq : vtEntry gatheredRunVtableLabel =
    Kraken.label! "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_" := by
  unfold vtEntry
  rw [show (transformVtables.lookup gatheredRunVtableLabel).getD "" =
    "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_" from by decide +kernel]

/-! ## The job -/

/-- The job's inputs outside the frame: the window's record and words, the message, the NTT's table, the tables. -/
def Call.inRs (c : Call) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(c.a.win, windowBytes), (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))] ++
    ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables))

/-- What holds of each of the inputs' regions holds of all. -/
theorem Call.inRs_cases {c : Call} {ev tb : BitVec 64} {P : BitVec 64 × Nat → Prop} (hwin : P (c.a.win, windowBytes))
    (hw : P (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))) (hmsg : P (c.a.msgPtr, 8 * c.a.msg.length))
    (hn : P (reg c.m0 .rsi, nttBytes)) (hev : P (ev, 8 * (nttEvals c.a.N).length)) (htb : P (tb, tableBytes * c.a.N))
    (ht : ∀ t ∈ transformTables, P (addrOf t.1, t.2.length)) : ∀ r ∈ c.inRs ev tb, P r := by
  intro r hr
  simp only [Call.inRs, nttRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl | (rfl | rfl | rfl) | hr
  · exact hwin
  · exact hw
  · exact hmsg
  · exact hn
  · exact hev
  · exact htb
  · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
    exact ht t h

/-- The job's bytes. -/
def Call.runRs (c : Call) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(c.fr 216, 32), (c.fr 328, 193), (c.a.win, windowBytes), (c.fr 88, 8),
      winRegion c.a.w c.a.numNtts c.a.windowRows] ++
    nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables ++ [(c.a.msgPtr, 8 * c.a.msg.length)]

/-- The job's invariant: its environment and its inputs are in memory. -/
def Call.runInv (c : Call) (ev tb : BitVec 64) (stream : Bool) (d : DataMem) : Prop :=
  GEnvAt d (c.fr 216) (c.fr 328) c.a.win (reg c.m0 .rsi) (c.fr 88) c.a.w c.passGp c.passSrc stream ∧
    NttAt d (reg c.m0 .rsi) ev tb c.a.N ∧ (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
    KsAt d c.a.msgPtr c.a.msg ∧ c.a.msg.toArray.size = c.a.msg.length

/-- **What the job needs of the caller's memory** and `TransformPre` does not say: `IN_TASK`'s byte `it` is in none of
the inputs, and the window's record is data memory, its padding too. -/
structure Call.InlShared (c : Call) (it : BitVec 64) : Prop where
  far : ∀ ev tb, NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N → ∀ q, InRegions (c.inRs ev tb) q → q ≠ it
  win : Mapped c.m0.dmem c.a.win windowBytes

end

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **The pass's window is whole blocks.** -/
theorem Pre.passGp_ok (hp : Pre c) : c.passGp.Ok := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, h1, hsN, -, hrows, hmod, -⟩ := hp.pre
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.N := planDeepStart_le hsN
  have hG : c.passG ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start := Nat.min_le_left _ _
  have hw : 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows := by
    rcases hrows with h | ⟨h, -⟩
    · rw [h]
      exact Nat.pow_dvd_pow 2 (by omega)
    · rw [h]
      exact Nat.pow_dvd_pow 2 (by omega)
  refine ⟨?_, ?_, hw⟩
  · show c.a.start + c.passG ≤ c.a.N
    omega
  · show 2 ^ (c.a.N - c.a.start) ∣ c.a.firstRow
    exact Nat.dvd_trans hw (Nat.dvd_of_mod_eq_zero hmod)

/-! ## The inputs at the entry -/

/-- A byte of one of the precondition's regions is off the stack, none of the runtime's and in no GOT slot. -/
theorem region_off (hp : Pre c) {rs ts : List (BitVec 64 × Nat)} (hR : RegionsRo c.σ c.m0 c.S rs ts)
    {r : BitVec 64 × Nat} (hr : r ∈ rs ++ ts) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 := by
  obtain ⟨hos, hno, hgot⟩ := hR.entry hr
  refine ⟨Fragment.not_scratchRet_of_offStack hp.stackOk hos hq, fun ho => ?_, fun l hl i hi hin => ?_⟩
  · obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hos.1 hq
    rw [e] at ho
    exact hno i hi ho
  · refine hgot l hl i hi ?_
    rw [BarFix.one hin]
    exact hq

/-- **The job's inputs at `transform`'s entry**: the table, the read-only tables and the message in place, and each byte
of the inputs off the stack, none of the runtime's, in no GOT slot, in no worker's scratch, not in the source's record,
and none of `IN_TASK`'s, data memory. -/
theorem Pre.inputs (hp : Pre c) (hin : c.InlShared it) : ∃ ev tb, NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧
    (∀ t ∈ transformTables, BytesAt c.m0.dmem (addrOf t.1) t.2) ∧ KsAt c.m0.dmem c.a.msgPtr c.a.msg ∧
    ∀ q, InRegions (c.inRs ev tb) q → ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧
      ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRange (reg c.m0 .r8) 32 q ∧ q ≠ it ∧ (c.m0.dmem.get? q).isSome := by
  obtain ⟨hall, -⟩ := hp.entry_facts
  have mN := (hall (reg c.m0 .rsi, 48) (by simp)).2
  obtain ⟨-, -, -, -, -, -, -, -, hTab, -, ev, tb, hntt, -, hwin, -, -, -, -, -, -, -, hr8, -, -, -, -, hks, -, -, -,
    -, -, -, -, -, -, hR, hSP, -⟩ := hp.pre
  have hnt : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N := hntt
  obtain ⟨⟨-, hev⟩, -, htb⟩ := hntt
  have hbt : ∀ t ∈ transformTables, BytesAt c.m0.dmem (addrOf t.1) t.2 := fun t ht => (hTab t ht).1.1
  refine ⟨ev, tb, hnt, hbt, hks, fun q hq => ?_⟩
  obtain ⟨r, hr, hq⟩ := hq
  have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
      [(reg c.m0 .rdi, 48), (c.a.win, windowBytes), (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))] ++
        ((c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
          tableRegions transformTables))) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  -- the source's record is apart from the regions before it and after it
  have hs : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb =
      [(reg c.m0 .rdi, 48), (c.a.win, windowBytes), (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))] ++
        (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: nttRegions (reg c.m0 .rsi) ev tb c.a.N) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  obtain ⟨hpw3, hpw2⟩ := regionsRo_split hR hs
  have hrs : r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables := by
    rw [hl]
    exact (List.mem_append.mp hr).elim (fun h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hsrs : (c.a.src, 32) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
    List.mem_append_left _ (by simp [TransformArgs.regions])
  have hap : Apart r.1 r.2 c.a.src 32 := by
    rcases List.mem_append.mp hr with h | h
    · exact hpw3 r (List.mem_cons_of_mem _ h)
    · exact apart_symm (hpw2 r (by rw [List.cons_append]; exact h))
  obtain ⟨h1, h2, h3⟩ := region_off hp hR hrs hq
  have hnw : NoWrap r.1 r.2 := (hR.entry hrs).1.1
  refine ⟨h1, h2, h3, fun hs => hSP q hs ⟨r, hrs, hq⟩, fun hsrc => ?_, hin.far ev tb hnt q ⟨r, hr, hq⟩,
    BarFix.mapped ?_ hq⟩
  · rw [hr8] at hsrc
    exact Fragment.not_apart hnw (hR.entry hsrs).1.1 hq hsrc hap
  · -- data memory
    have hb : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt c.m0.dmem a bs → Mapped c.m0.dmem a bs.length :=
      fun h i hi => by
        rw [h i hi]
        rfl
    refine Call.inRs_cases (P := fun r => Mapped c.m0.dmem r.1 r.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ r hr
    · exact hin.win
    · exact hwin.2.2.2.2.2.2.2
    · have h := hb hks.2
      rw [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes] at h
      exact h
    · exact mN
    · have h := hb hev.2
      rw [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes] at h
      exact h
    · have h := hb htb.2
      rw [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes, ProverAsm.Commit.X64.RunLayers.length_nttTables] at h
      exact fun i hi => h i (by simp only [tableBytes] at hi; omega)
    · exact fun t ht => hb (hbt t ht)

/-! ## The job's bytes -/

omit [Host] in
/-- A slot of the frame from offset `88` on is in the frame, above the closure's return address. -/
theorem fr_slot (hnw : NoWrap c.fbase 632) {o n : Nat} (h : 88 ≤ o ∧ 0 < n ∧ o + n ≤ 632)
    {q : BitVec 64} (hq : InRange (c.fr o) n q) : InRange c.fbase 632 q ∧ c.fbase.toNat + 88 ≤ q.toNat := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hnw
  have hq1 : InRange (c.fbase + BitVec.ofNat 64 o) n q := hq
  rw [po_in h.2.1 (by omega)] at hq1
  exact ⟨(NativeRustcX64.Sym.inRange_iff hB).mpr ⟨by omega, by omega⟩, by omega⟩

/-- A byte that the runtime did not own at the entry, data memory there, in no GOT slot and no scratch, is off the
runtime's state `σ`, which owns only what it owned and what was unmapped. -/
theorem offRt_of {σ : RtState} (hown : ∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p) {q : BitVec 64} (h1 : ¬ c.σ.own q)
    (h2 : (c.m0.dmem.get? q).isSome) (h3 : GotApart q 1) (h4 : ¬ InRegions (c.sc.regions c.T) q) :
    OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := by
  refine ⟨fun ho => (hown q ho).elim h1 (not_none_of_some h2), h3, fun i hi hc => h4 ?_⟩
  rcases hc with hc | hc
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hc⟩

/-- A byte of the call's stack is off the runtime's state. -/
theorem stk_offRt (hp : Pre c) (hs : c.PubShared it) {σ : RtState}
    (hown : ∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) :
    OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := by
  refine offRt_of hown (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq) (fun l hl i hi hin => ?_) fun h => hs.scr q h hq
  refine hp.pre.2.2.1.2.2.2.2.2 l hl i hi ?_
  rw [BarFix.one hin]
  exact hq

/-! ## The environment across the call -/

/-- **The environment is as before the call**, which writes its return address only. -/
theorem genv_ret (hp : Pre c) {d d' : DataMem} {stream : Bool}
    (h : GEnvAt d (c.fr 216) (c.fr 328) c.a.win (reg c.m0 .rsi) (c.fr 88) c.a.w c.passGp c.passSrc stream)
    (hs : SameOutside d d' (InRange c.fbase 8))
    (hw : WindowAt d' c.a.win c.a.w (c.passGp.held * c.passGp.numNtts) c.passGp.numNtts c.passGp.firstRow) :
    GEnvAt d' (c.fr 216) (c.fr 328) c.a.win (reg c.m0 .rsi) (c.fr 88) c.a.w c.passGp c.passSrc stream := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have byte : ∀ {o i : Nat}, 8 ≤ o ∧ o + i < 632 →
      d'.get? (c.fr o + BitVec.ofNat 64 i) = d.get? (c.fr o + BitVec.ofNat 64 i) := fun {o i} ho => by
    refine hs _ fun hin => ?_
    have hin1 : InRange c.fbase 8 (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := hin
    rw [po_off, NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hin1
    omega
  have key : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → UsizeAt d (c.fr o) v → UsizeAt d' (c.fr o) v := fun ho hu =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => byte ⟨ho.1, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  rw [Call.fr_off] at h2 h3 h4 h7
  refine ⟨key (by decide) h1, ?_, ?_, ?_, key (by decide) h5, fun w hm => ?_, ?_, hw⟩
  · rw [Call.fr_off]
    exact key (by decide) h2
  · rw [Call.fr_off]
    exact key (by decide) h3
  · rw [Call.fr_off]
    exact key (by decide) h4
  · have h := h6 w hm
    have ho := gpass_off c stream w hm
    rw [Call.fr_off] at h ⊢
    exact key (by omega) h
  · rw [Call.fr_off]
    intro i hi
    have hi1 : i < 1 := hi
    exact (byte (by omega)).trans (h7 i hi)

/-- **From directive 728 to the closure's entry**: the return address 729, RSP the frame's base, RDI the environment,
RSI `0`, RDX the task count; memory changed in the return address only. -/
theorem Call.InlAt.enter (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c728 (c.InlAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun e => e.pc = c.passJob.entry ∧ retOf e.data = Host.addrOf (k + 729) ∧
      rspOf e.data = c.fbase ∧ reg e.data .rdi = c.fr 216 ∧ reg e.data .rsi = 0 ∧
      (reg e.data .rdx).toNat = c.passStep / 8 ∧ e.data.df = false ∧ Kept s.data.dmem e.data.dmem ∧
      SameOutside s.data.dmem e.data.dmem (InRange c.fbase 8)) s := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have r0 : (c728.envAt k g s.data).regions[0]? = some (g 17, fsz + 8) :=
    regions_at (A := c728) (r := 0) (j := 17) (n := fsz + 8) rfl
  have b0 : (c728.envAt k g s.data).base 0 = c.fbase := (Env.base_eq r0).trans h17
  obtain ⟨w0, w1, w2, w3, hw⟩ := wIn_regs
  refine At2.walk (cuts := [729]) (jt := jt) hk hA wIn ⟨rfl, trivial⟩ ⟨fun e ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hsp : rspOf e.data = (c728.envAt k g s.data).base 0 + BitVec.ofInt 64 0 := hm.regs .rsp _ w0
  have hdi : reg e.data .rdi = (c728.envAt k g s.data).base 0 + BitVec.ofInt 64 216 := hm.regs .rdi _ w1
  have hsi : reg e.data .rsi = BitVec.ofNat 64 0 := hm.regs .rsi _ w2
  have hdx : reg e.data .rdx = g 87 := hm.regs .rdx _ w3
  refine ⟨hpc.1.trans runEntry_eq.symm, hpc.2, ?_, ?_, hsi, by rw [hdx]; exact hA.p.1.2.2.2.2.1,
    hm.df.trans hA.p.1.1.df, hm.kept_ro hA.wf, ?_⟩
  · rw [hsp, b0, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · rw [hdi, b0]
    rfl
  · refine (hm.sameOutside_within hA.wf hw).mono fun a ⟨x, hx, b, sz, hb, h1, h2⟩ => ?_
    simp only [limRet, List.mem_singleton] at hx
    subst hx
    have hb1 : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb1
    rw [h17] at h1 h2
    exact inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2

/-! ## The precondition -/

/-- **The job's invariant at the closure's entry.** -/
theorem Call.DAt.runInv {g : Nat → BitVec 64} {d d' : MachineData} (hD : c.DAt Sc it g d') (hp : Pre c)
    (hit : c.ItOk it) (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q)
    (hSc : Sc + 624 ≤ c.S) (hk : KeptOff c.σ.own c.m0.dmem d'.dmem) {ev tb : BitVec 64} {stream : Bool}
    (henv : GEnvAt d.dmem (c.fr 216) (c.fr 328) c.a.win (reg c.m0 .rsi) (c.fr 88) c.a.w c.passGp c.passSrc stream)
    (hs : SameOutside d.dmem d'.dmem (InRange c.fbase 8)) (hntt : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (htab : ∀ t ∈ transformTables, BytesAt c.m0.dmem (addrOf t.1) t.2) (hks : KsAt c.m0.dmem c.a.msgPtr c.a.msg)
    (hsame : ∀ q, InRegions (c.inRs ev tb) q → d'.dmem.get? q = c.m0.dmem.get? q) :
    c.runInv ev tb stream d'.dmem := by
  have rest : ∀ {x : BitVec 64 × Nat}, x ∈ (c.a.msgPtr, 8 * c.a.msg.length) ::
      (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables) → ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (x.1 + BitVec.ofNat 64 i) := fun h i hi =>
    hsame _ ⟨_, List.mem_append_right _ h, ProverAsm.Runtime.inRange_ofLt hi⟩
  refine ⟨genv_ret hp henv hs (hD.window hp hit harg hSc hk), hntt.agree fun r hr => ?_, fun t ht => ?_,
    ⟨hks.1, hks.2.agree ?_⟩, by simp⟩
  · exact rest (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
  · exact (htab t ht).agree (rest (x := (addrOf t.1, t.2.length))
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
  · rw [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes]
    exact rest (x := (c.a.msgPtr, 8 * c.a.msg.length)) List.mem_cons_self

end

end

#guard_axioms Pre.passGp_ok

end ProverX64V3Clmul.Ntt.Transform
