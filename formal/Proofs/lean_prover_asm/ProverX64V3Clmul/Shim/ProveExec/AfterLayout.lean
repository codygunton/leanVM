module

public import ProverX64V3Clmul.Shim.ProveExec.LayoutStep
public import ProverX64V3Clmul.Shim.ProveExec.G1e.Run
public import ProverAsm.Layout.X64.Frag.Spec
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `cpu::prove_execution` after the `layout_of` fragment (B2.7)

`g1_form`: from the fragment's start (69), with no unconstrained read, the function

- returns `WitnessOutOfRange` with its postcondition (`ProveExecutionPost`), the layout over the verifier's window: the
  fragment's `Err` exit (112), the layout's drop and the drop tail (`g1e_run`);
- reaches `build`'s start (118) at the cut `c118` with the facts `P118`;
- or reaches a stop entry.

`layoutOf0` is the model's layout at the lengths that the entry's memory holds (the program's, the run's memory's and
its tables' rows). That its `mu` is the one of the run's model is the premise `hC` of `g1_form`: OPEN, producer the
model (`ProgramRepr`, `ExecRepr` and the callees `logBytecode`, `logMemLen`, `rowCounts`, `layoutOf`).
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Form
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverX64V3Clmul.DropGlue (LayoutDropSpec)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Shim.ProveExec.G0
open ProverAsm.Contract.Bus.Callees (LayoutIn LayoutBlocks LayoutOfSpec)
open ProverX64V3Clmul.Shim.ProveExec.G1e (P112 c112 layoutAddr g1e_run)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept)

@[expose] public section

/-- **The model's layout at the lengths the entry's memory holds.** -/
def layoutOf0 (m0 : MachineData) : ProverAsm.Model.Layout.LayoutRs :=
  ProverAsm.Model.Layout.layoutOf (wordOf m0.dmem (off (reg m0 .rsi) 16) 8).log2
    (wordOf m0.dmem (off (reg m0 .rdx) 24) 8).log2
    (Vector.ofFn fun t : Fin 6 ↦ wordOf m0.dmem (off (reg m0 .rdx) (80 + 32 * t.val)) 8)

/-- **`build`'s start** (118): R12 the program, R13 the rate, RBX `keccak_blocks`' `Vec`, R14 the result. -/
def c118 : Cut2 :=
  mk 118 [(.r12, .var Reg64.rsi.idx), (.r13, .var Reg64.r9.idx), (.rbx, .ptr 3 0), (.r14, .ptr 1 0)] dRes

private theorem c69_r15 : c69.S.reg .r15 = some (.var 20) := by decide +kernel

/-- **The facts at `build`'s start**: DF clear, the hole left alone; RBP the program's length's `log2`, that length at
`112(%rsp)` and the public input's address at `472(%rsp)`; the program's and the memory's lengths powers of two; the
runtime at `σ1`, which has the entry's blocks and the layout's `lb`, those handed out since the entry; the layout at
`2432(%rsp)` in them, its `mu` in the verifier's window; the given blocks `fr` with the entry's bytes. -/
def P118 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (fr : List HeapBlock)
    (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧
    reg d .rbp = BitVec.ofNat 64 (wordOf m0.dmem (off (reg m0 .rsi) 16) 8).log2 ∧
    SlotsAt [(frameAt d 112, 8, wordOf m0.dmem (off (reg m0 .rsi) 16) 8), (frameAt d 472, 8, (reg m0 .r8).toNat)]
      d.dmem ∧
    wordOf m0.dmem (off (reg m0 .rsi) 16) 8 = 2 ^ (wordOf m0.dmem (off (reg m0 .rsi) 16) 8).log2 ∧
    wordOf m0.dmem (off (reg m0 .rdx) 24) 8 = 2 ^ (wordOf m0.dmem (off (reg m0 .rdx) 24) 8).log2 ∧
    (layoutOf0 m0).shape.mu ≤ LeanVM.Parameters.Whir.maxLogStack ∧
    (∀ b ∈ fr, ∀ i < b.2, d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i)) ∧
    ∃ σ1 lb, RtAt rt σ0 m0 fr σ1 d ∧ (∀ b ∈ σ0.live, b ∈ σ1.live) ∧ (∀ b ∈ σ1.live, b ∈ σ0.live ∨ b ∈ lb) ∧
      lb.Nodup ∧ (∀ b ∈ lb, b ∈ σ1.live ∧ b ∉ σ0.live ∧ ∀ i < b.2,
        (σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)) ∧
        ¬ scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
      LayoutIn d.dmem (layoutAddr m0) lb (layoutOf0 m0)

section
variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ0 σ' : RtState} {m0 d d' : MachineData} {fr : List HeapBlock}

/-- **The runtime after the fragment**, from the entry: the layout's blocks new, the entry's still live. -/
theorem runtime69 (h : Hyp rt S Sc σ0 m0 fr) (hk : Kept m0.dmem d.dmem) {W : BitVec 64 → Prop} {a : BitVec 64}
    {L : ProverAsm.Model.Layout.LayoutRs} {lb : List HeapBlock} (hfr : FragRt rt (Sc + 8) σ0 σ' W d d')
    (hng : NoGift σ0 σ' d) (hl : LayoutBlocks (Sc + 8) σ0 σ' d d' d'.dmem a L lb) :
    RtAt rt σ0 m0 fr σ' d' ∧ (∀ b ∈ σ0.live, b ∈ σ'.live) ∧ (∀ b ∈ σ'.live, b ∈ σ0.live ∨ b ∈ lb) ∧
      lb.Nodup ∧ (∀ b ∈ lb, b ∈ σ'.live ∧ b ∉ σ0.live ∧ ∀ i < b.2,
        (σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)) ∧
        ¬ scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) := by
  obtain ⟨hnd, hfresh, -, hnew⟩ := hl
  obtain ⟨-, ⟨hinv, hla, hgs⟩, hkl, -⟩ := hfr
  refine ⟨⟨hinv, hla, hgs, fun p hp ↦ ?_⟩, hkl, hnew, hnd, fun b hb ↦ ?_⟩
  · rcases hng p hp with hx | hx
    · exact .inl hx
    · exact .inr (.inl (unm_of_kept hk hx))
  · obtain ⟨-, ⟨-, -, hby⟩, hlv, hnl⟩ := hfresh b hb
    refine ⟨hlv, hnl, fun i hi ↦ ?_⟩
    have hs : σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) := by
      rcases (hby i hi).1 with hx | hx | hx
      · exact .inl hx
      · exact .inr (unm_of_kept hk hx)
      · exact hx.elim
    exact ⟨hs, not_stack h hs⟩

/-- A given block's byte is the entry's at 69. -/
theorem given_entry (h : Hyp rt S Sc σ0 m0 fr) (hso : SameOutside m0.dmem d.dmem (InRange (base m0) frameSize))
    {b : HeapBlock} (hb : b ∈ fr) {i : Nat} (hi : i < b.2) :
    d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
  hso _ fun hin ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    exact h.frStack _ (by rw [e]; exact scratchRet_frame h.rt h.hS0 (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))
      ⟨b, hb, inRange_add hi⟩

/-- A word off the stack is the entry's at 69. -/
theorem word_entry (h : Hyp rt S Sc σ0 m0 fr) (hso : SameOutside m0.dmem d.dmem (InRange (base m0) frameSize))
    {a : BitVec 64} (ha : ∀ i < 8, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) :
    wordOf d.dmem a 8 = wordOf m0.dmem a 8 :=
  wordOf_congr fun i hi ↦ hso _ fun hin ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    exact ha i hi (by rw [e]; exact scratchRet_frame h.rt h.hS0 (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat}
  {σ : RtState} {E : PoolEnv} {dt : Option GPowHdr} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {ρ : Nat}
  {m0 d : MachineData} {k : Nat}

/-- **The words the fragment reads are the entry's.** -/
theorem lengths69 (H : PrePool PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    (hd : At69 m0 d) (hso : SameOutside m0.dmem d.dmem (InRange (base m0) frameSize)) :
    proveLayoutOfLoc.progLen d = wordOf m0.dmem (off (reg m0 .rsi) 16) 8 ∧
      proveLayoutOfLoc.memLen d = wordOf m0.dmem (off (reg m0 .rdx) 24) 8 ∧
      proveLayoutOfLoc.layoutRs d = layoutOf0 m0 := by
  have h := hyp_of_pre H hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hobj, -⟩ := H
  have hex : execAt d = reg m0 .rdx := by
    unfold ProverAsm.Contract.Layout.execAt
    rw [hd.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw : ∀ q ∈ objs m0 ++ [(reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ o, o + 8 ≤ q.2 →
      wordOf d.dmem (off q.1 o) 8 = wordOf m0.dmem (off q.1 o) 8 := fun q hq o ho ↦
    word_entry h hso fun i hi ↦ by
      rw [show off q.1 o + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 (o + i) from addr_add _ _ _]
      exact ((hobj q hq).2.2 _ (by omega)).2
  have hrsi : ((reg m0 .rsi, 216) : BitVec 64 × Nat) ∈ objs m0 ++ [(reg m0 .rsi, 216), (reg m0 .r8, 48)] := by
    simp
  have hrdx : ((reg m0 .rdx, 296) : BitVec 64 × Nat) ∈ objs m0 ++ [(reg m0 .rsi, 216), (reg m0 .r8, 48)] := by
    simp [objs]
  have h1 : proveLayoutOfLoc.progLen d = wordOf m0.dmem (off (reg m0 .rsi) 16) 8 := by
    show wordOf d.dmem (off (reg d .rsi) 16) 8 = _
    rw [hd.rsi]
    exact hw _ hrsi 16 (show 16 + 8 ≤ 216 by decide)
  have h2 : proveLayoutOfLoc.memLen d = wordOf m0.dmem (off (reg m0 .rdx) 24) 8 := by
    show wordOf d.dmem (off (execAt d) 24) 8 = _
    rw [hex]
    exact hw _ hrdx 24 (show 24 + 8 ≤ 296 by decide)
  have h3 : proveLayoutOfLoc.rows d =
      Vector.ofFn fun t : Fin 6 ↦ wordOf m0.dmem (off (reg m0 .rdx) (80 + 32 * t.val)) 8 := by
    show (Vector.ofFn fun t : Fin 6 ↦ wordOf d.dmem (rowCountAt d t.val) 8) = _
    refine congrArg Vector.ofFn (funext fun t ↦ ?_)
    show wordOf d.dmem (off (execAt d) (80 + 32 * t.val)) 8 = _
    rw [hex]
    exact hw _ hrdx _ (by show 80 + 32 * t.val + 8 ≤ 296; have := t.isLt; omega)
  refine ⟨h1, h2, ?_⟩
  unfold ProverAsm.Contract.Layout.LayoutOfLoc.layoutRs layoutOf0
  rw [h1, h2, h3]

omit [Host] in
/-- The registers at the `Ok` exit. -/
theorem okRegs69 {d d' : MachineData} (h : RegsAt proveLayoutOfLoc.okRegs d d') :
    reg d' .r12 = reg d .rsi ∧ reg d' .r13 = reg d .r9 ∧ reg d' .rbx = reg d .rcx ∧ reg d' .r14 = reg d .r14 :=
  ⟨h (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc]), h (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc]),
    h (.rbx, fun m ↦ reg m .rcx) (by simp [proveLayoutOfLoc]),
    h (.r14, fun m ↦ reg m .r14) (by simp [proveLayoutOfLoc])⟩

omit [Host] in
/-- The registers at the `Err` exit. -/
theorem errRegs69 {d d' : MachineData} (h : RegsAt proveLayoutOfLoc.errRegs d d') :
    reg d' .rdi = proveLayoutOfLoc.layout d ∧ reg d' .rbx = reg d .rcx ∧ reg d' .r14 = reg d .r14 ∧
      reg d' .r15 = reg d .r15 :=
  ⟨h (.rdi, fun m ↦ frameAt m 2432) (by simp [proveLayoutOfLoc]),
    h (.rbx, fun m ↦ reg m .rcx) (by simp [proveLayoutOfLoc]),
    h (.r14, fun m ↦ reg m .r14) (by simp [proveLayoutOfLoc]),
    h (.r15, fun m ↦ reg m .r15) (by simp [proveLayoutOfLoc])⟩

/-- The addresses the cuts after the fragment name: the layout's, the result's, `keccak_blocks`'. -/
theorem evals69 {O : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 frameSize O NoH c69 P g st) (i ret : Nat) (regs : List (Reg64 × Sym))
    (d' : MachineData) :
    (Sym.ptr 0 2440).eval ((mk i regs dRes ret).envAt k g d') = layoutAddr m0 ∧
      (Sym.ptr 1 0).eval ((mk i regs dRes ret).envAt k g d') = reg m0 .rdi ∧
      (Sym.ptr 3 0).eval ((mk i regs dRes ret).envAt k g d') = reg m0 .rcx := by
  have he : (c69.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : ((mk i regs dRes ret).envAt k g d').regions = frameRs m0 := he
  have b0 : ((mk i regs dRes ret).envAt k g d').base 0 = base m0 :=
    Env.base_eq (n := frameSize + 8) (by rw [he']; rfl)
  have b1 : ((mk i regs dRes ret).envAt k g d').base 1 = reg m0 .rdi := Env.base_eq (n := 296) (by rw [he']; rfl)
  have b3 : ((mk i regs dRes ret).envAt k g d').base 3 = reg m0 .rcx := Env.base_eq (n := 24) (by rw [he']; rfl)
  refine ⟨?_, ?_, ?_⟩
  · show ((mk i regs dRes ret).envAt k g d').base 0 + BitVec.ofInt 64 2440 = _
    rw [b0]
    rfl
  · show ((mk i regs dRes ret).envAt k g d').base 1 + BitVec.ofInt 64 0 = _
    rw [b1]
    exact BitVec.add_zero _
  · show ((mk i regs dRes ret).envAt k g d').base 3 + BitVec.ofInt 64 0 = _
    rw [b3]
    exact BitVec.add_zero _

/-- **From the `layout_of` fragment's start**: the return with `WitnessOutOfRange`, `build`'s start, or a stop. -/
theorem g1_form (hp : Placed code k) (C : Callees (EntryTypes Trace Block))
    (H : PrePool PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    (hV : lineVocab.Laws) (hW : lineVocab.Swaps) (hN : Need69 m0) (hu : e.unconstrainedReads = [])
    (hC : (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu =
      (layoutOf0 m0).shape.mu)
    (hfree : FreeSpec rt Sc) (hdt : DropTraceSpecH rt Sc) (hdl : LayoutDropSpec rt Sc)
    (hlo : LayoutOfSpec rt Sc)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ S m0 (ebl ++ kbl)) NoH c69 (P69 rt σ m0 (ebl ++ kbl)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        Form.ProveExecutionPost lineVocab C rt S σ E dt x program e ks ebl kbl ρ m0 st'.data) ∨
      (∃ g', At2 k m0 frameSize (Out σ S m0 (ebl ++ kbl)) NoH c118 (P118 rt S σ m0 (ebl ++ kbl)) g' st') ∨
      AtStop st') st := by
  have h := hyp_of_pre H hS
  obtain ⟨hg20, hdf, hhole, hrt1, hso⟩ := hA.p
  have hk : Kept m0.dmem st.data.dmem := hA.kept
  have hd := at69_of hA
  obtain ⟨hlen1, hlen2, hL⟩ := lengths69 H hS hd hso
  have hpre := frag69_pre H hS hN hd hdf hk hrt1 hso
  have hrun := ProverAsm.Layout.X64.Frag.layoutOfFrag_spec hp rt (Sc + 8) Sc (Nat.le_refl _) hlo σ 0 0
    (addrOf topologyLabel) 0 ⟨fun _ ↦ 0, 0, fun _ ↦ (0, 0)⟩ st.data hpre
  have hst : (⟨st.data, Host.addrOf (k + 69)⟩ : MachineState) = st := by
    rw [show Host.addrOf (k + 69) = st.pc from hA.pc.symm]
  rw [hst] at hrun
  have hrdi : proveLayoutOfLoc.result st.data = reg m0 .rdi := hd.r14
  have hlay : proveLayoutOfLoc.layout st.data = layoutAddr m0 := by
    show off (rspOf st.data) 2432 = _
    unfold off
    rw [hd.rsp, addr_add]
    rfl
  refine Eventually.bind hrun fun s hs ↦ ?_
  rcases hs with ⟨hpc, hq⟩ | ⟨hpc, hq⟩ | hs
  · -- `Ok`: `build`'s start
    obtain ⟨σ', lb, hfr, hng, hregs, hslots, hp1, hp2, hleft, hmu, hhk, hdf'⟩ := hq
    have hW' : ∀ a, InRegions (proveLayoutOfLoc.frame st.data) a →
        InRegions (proveLayoutOfLoc.frame st.data) a ∨ InRange (reg m0 .rdi) 16 a := fun _ ha ↦ .inl ha
    have hrsp' : rspOf s.data = rspOf st.data := hfr.1
    obtain ⟨o12, o13, obx, o14⟩ := okRegs69 hregs
    obtain ⟨r1, r2, r3, r4, r5⟩ := runtime69 h hk hfr hng hleft
    have howned := hleft.2.2.1
    rw [hlay, hL] at howned
    rw [hlen1] at hp1
    rw [hlen2] at hp2
    rw [hL] at hmu
    have hbp : reg s.data .rbp = BitVec.ofNat 64 (wordOf m0.dmem (off (reg m0 .rsi) 16) 8).log2 := by
      rw [← hlen1]
      exact hregs (.rbp, _) (List.mem_cons_self ..)
    have hsl : SlotsAt [(frameAt s.data 112, 8, wordOf m0.dmem (off (reg m0 .rsi) 16) 8),
        (frameAt s.data 472, 8, (reg m0 .r8).toNat)] s.data.dmem := by
      unfold ProverAsm.Statement.Commit.X64.frameAt
      rw [hrsp', ← hlen1, ← hd.r8]
      exact hslots
    have hgiv : ∀ b ∈ ebl ++ kbl, ∀ i < b.2,
        s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
      (given69 h hd.rsp hW' hfr hk hb hi).trans (given_entry h hso hb hi)
    have hB := at2_across69 (i := 118) (ret := 0) (P' := P118 rt S σ m0 (ebl ++ kbl)) (g := g) h hA hd.rsp hW' hfr
      (regs := [(.r12, .var Reg64.rsi.idx), (.r13, .var Reg64.r9.idx), (.rbx, .ptr 3 0), (.r14, .ptr 1 0)])
      (fun p hpm ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
        rcases hpm with rfl | rfl | rfl | rfl
        · exact o12.trans (hd.rsi.trans (hA.fixed.regs .rsi).symm)
        · exact o13.trans (hd.r9.trans (hA.fixed.regs .r9).symm)
        · exact (obx.trans hd.rcx).trans (evals69 hA _ _ _ _).2.2.symm
        · exact (o14.trans hd.r14).trans (evals69 hA _ _ _ _).2.1.symm)
      ⟨hdf', hhole.trans hhk, hbp, hsl, hp1, hp2, hmu, hgiv, σ', lb, r1, r2, r3, r4, r5, howned⟩
    refine .done _ (.inr (.inl ⟨g, ?_⟩))
    rw [show s = ⟨s.data, Host.addrOf (k + 118)⟩ by rw [← hpc]]
    exact hB
  · -- `Err`: the layout's drop, the drop tail, the return
    obtain ⟨σ', lb, hfr, hng, hregs, -, -, hleft, hmu, htag, hval, hhk, hdf'⟩ := hq
    have hW' : ∀ a, (InRegions (proveLayoutOfLoc.frame st.data) a ∨ InRange (proveLayoutOfLoc.result st.data) 16 a) →
        InRegions (proveLayoutOfLoc.frame st.data) a ∨ InRange (reg m0 .rdi) 16 a := fun _ ha ↦ by
      rwa [hrdi] at ha
    obtain ⟨r1, r2, r3, r4, r5⟩ := runtime69 h hk hfr hng hleft
    have howned := hleft.2.2.1
    rw [hlay, hL] at howned
    rw [hL] at hmu hval
    rw [hrdi] at htag hval
    obtain ⟨pl, hpl, hul, hF, hnd, -⟩ := planOf_pre H
    have hul0 : pl.ulen = 0 := by rw [hul, hu]; rfl
    have hR : ResW m0 [witnessOutOfRangeTag, (layoutOf0 m0).shape.mu] s.data.dmem := fun j hj ↦ by
      match j, hj with
      | 0, _ =>
        have h0 : UsizeAt s.data.dmem (off (reg m0 .rdi) 0) witnessOutOfRangeTag := by
          rw [show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _]
          exact htag
        exact wordOf_usizeAt h0
      | 1, _ => exact wordOf_usizeAt hval
    have hgiv : ∀ b ∈ ebl ++ kbl, ∀ i < b.2,
        s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
      (given69 h hd.rsp hW' hfr hk hb hi).trans (given_entry h hso hb hi)
    obtain ⟨edi, ebx, e14, e15⟩ := errRegs69 hregs
    have hr15 : reg st.data .r15 = g 20 := hA.m.regs .r15 (.var 20) c69_r15
    have hB := at2_across69 (i := 112) (ret := 113)
      (P' := P112 rt S σ m0 (ebl ++ kbl) (Fof pl (BitVec.ofNat 64 pl.ulen) (trOf m0))
        (ResW m0 [witnessOutOfRangeTag, (layoutOf0 m0).shape.mu]) (BitVec.ofNat 64 pl.ulen)
        (rem25 pl (BitVec.ofNat 64 pl.ulen) (trOf m0) g) (layoutOf0 m0)) (g := g) h hA hd.rsp hW' hfr
      (regs := [(.rdi, .ptr 0 2440), (.rbx, .ptr 3 0), (.r14, .ptr 1 0), (.r15, .var 20)])
      (fun p hpm ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
        rcases hpm with rfl | rfl | rfl | rfl
        · exact (edi.trans hlay).trans (evals69 hA _ _ _ _).1.symm
        · exact (ebx.trans hd.rcx).trans (evals69 hA _ _ _ _).2.2.symm
        · exact (e14.trans hd.r14).trans (evals69 hA _ _ _ _).2.1.symm
        · exact e15.trans hr15)
      ⟨by rw [hg20, hul0], hdf', hhole.trans hhk, hR, σ', lb, r1, fun b hb _ ↦ r2 b hb, r3, fun b hb ↦
        ⟨r2 b (h.frLive b (hF b (rem25_sub b hb))), hgiv b (hF b (rem25_sub b hb))⟩, r4, r5, howned⟩
    have hB' : At2 k m0 frameSize (Out σ S m0 (ebl ++ kbl)) NoH c112
        (P112 rt S σ m0 (ebl ++ kbl) (Fof pl (BitVec.ofNat 64 pl.ulen) (trOf m0))
          (ResW m0 [witnessOutOfRangeTag, (layoutOf0 m0).shape.mu]) (BitVec.ofNat 64 pl.ulen)
          (rem25 pl (BitVec.ofNat 64 pl.ulen) (trOf m0) g) (layoutOf0 m0)) g s := by
      rw [show s = ⟨s.data, Host.addrOf (k + 112)⟩ by rw [← hpc]]
      exact hB
    refine .mono (g1e_run hp h hfree hdt hdl hpl (resW_framed h (by simp)) hF hnd hB') fun s' hT ↦
      .inl ⟨hT.1, hT.2.1, post_outOfRange C hV hW H hS hu (by rw [hC]; exact hmu) hT hF⟩
  · exact .done _ (.inr (.inr hs))

end

end

#guard_axioms g1_form

end ProverX64V3Clmul.Shim.ProveExec
