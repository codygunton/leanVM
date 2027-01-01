module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcBlock
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcOut
public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: its two calls of `run_layers`

- `first_layers`: from 547 to the call for the window's first block, which transforms the stage and has no source.
- `other_layers`: from 590 to the call for another block, which transforms the scratch from the stage.
- `layers_back`: from a call's return (565 or 610) to the copy with `memcpy` (635 or 654), or past the division of a
  streamed copy (584 or 718, 629 or 764).

The code pushes six words below the frame for a call, so region 0 of these walks starts 48 bytes below the frame.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- **At a call of `run_layers`** for the block `bl`: on `n` words at `buf`, from the source at
`src`, 0 for none. The call returns to the directive `back`. -/
structure AtCallW [Host] (k back : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (buf src : BitVec 64)
    (n bl : Nat) (s : MachineState) : Prop where
  pc : s.pc = Kraken.Labels.label! layersL
  ret : retOf s.data = Host.addrOf (k + back)
  rsp : rspOf s.data = fr m0 0 - 48#64
  df : s.data.df = false
  rdi : reg s.data .rdi = y.ntt
  rsi : reg s.data .rsi = buf
  rdx : reg s.data .rdx = BitVec.ofNat 64 n
  rcx : reg s.data .rcx = src
  r9 : reg s.data .r9 = BitVec.ofNat 64 (y.gp.layer + y.gp.g)
  args : ∀ w ∈ [(8, y.gp.numNtts), (16, y.gp.layer), (24, y.gp.layer), (32, bl), (40, 0)],
    WordAt s.data.dmem (fr m0 0 - 48#64 + BitVec.ofNat 64 w.1) 8 w.2

/-- **A call for a source that is copied**: the registers that the copy reads, and what the way to the call writes. -/
structure AtLayersCall [Host] (k back : Nat) {e : Bool} (y : GJob (.copy e)) (m0 : MachineData) (buf src : BitVec 64) (n bl : Nat)
    (st s : MachineState) : Prop extends AtCallW k back y m0 buf src n bl s where
  r12 : reg s.data .r12 = reg st.data .r12
  r13 : reg s.data .r13 = reg st.data .r13
  r14 : reg s.data .r14 = reg st.data .r14
  r15 : reg s.data .r15 = BitVec.ofNat 64 y.gp.numNtts
  rbx : reg s.data .rbx = BitVec.ofNat 64 y.gp.step
  kept : Kept st.data.dmem s.data.dmem
  same : SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0 - 48#64) 48)

/-- The environment around a call: the frame from 48 bytes below, and the pass. -/
def envOW {κ : SrcKind} (y : GJob κ) (m0 d : MachineData) (ro : List Nat) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fr m0 0 - 48#64, 568), (y.pass, 193)] (ret := ret) with roRegions := ro }

/-- **What the code after a call keeps**: the registers at the copies. `I` is the rows' stride in words. -/
structure AfterLayers (m0 : MachineData) (d d' : MachineData) (I : Nat) : Prop where
  rsp : reg d' .rsp = fr m0 8
  rbx : reg d' .rbx = BitVec.ofNat 64 I
  r12 : reg d' .r12 = reg d .r12
  r13 : reg d' .r13 = reg d .r13
  r14 : reg d' .r14 = reg d .r14
  df : d'.df = false
  mem : ∀ q, d'.dmem.get? q = d.dmem.get? q

end

public section

/-- A number below `2 ^ 61` with none of the bits that the code tests is below `2 ^ 32`. -/
theorem mask_lt {x : Nat} (h : x &&& 2305843004918726656 = 0) (hx : x < 2 ^ 61) : x < 2 ^ 32 := by
  refine Nat.lt_pow_two_of_testBit x fun i hi => ?_
  by_cases h61 : i < 61
  · have h1 := congrArg (Nat.testBit · i) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at h1
    have h2 : Nat.testBit 2305843004918726656 i = true :=
      (by decide : ∀ i < 61, 32 ≤ i → Nat.testBit 2305843004918726656 i = true) i h61 hi
    rwa [h2, Bool.and_true] at h1
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

section
variable [Host] {k N : Nat} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- The environment around a call is well formed. -/
theorem envOW_wf {κ : SrcKind} {y : GJob κ} {d : MachineData} {ro : List Nat} {ret : BitVec 64} (hro : 1 ∈ ro)
    (h0 : StackOk m0 N) (hN : 560 ≤ N) (hst : ∀ q, scratchRet m0 N q → (d.dmem.get? q).isSome)
    (E : WinReads y m0 N d.dmem Rd) : (envOW y m0 d ro ret).WFRo := by
  have e := dn_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  refine Env.wf_of_ro ⟨⟨fun i hi => hst _ (dn_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)), ?_⟩, E.pass, trivial⟩
    fun r r' x x' m m' hr hne g1 g2 => ?_
  · unfold NoWrap
    rw [e]
    omega
  · have h3 : r < 2 := (List.getElem?_eq_some_iff.mp g1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp g2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd hro hr
    · cases g1
      cases g2
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
        (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).1 (dn_in h0 hN hin)

/-- The accesses around a call. -/
theorem envOW_acc {κ : SrcKind} {y : GJob κ} {d : MachineData} {ro : List Nat} {ret : BitVec 64} (hro : 1 ∈ ro)
    (h0 : StackOk m0 N) (hN : 560 ≤ N) (E : WinReads y m0 N d.dmem Rd) (hRd : ∀ q, scratchRet m0 N q → Rd q)
    (hWr : ∀ q, scratchRet m0 N q → Wr q) :
    (∀ (r : Nat) (a : BitVec 64) (n : Nat), (envOW y m0 d ro ret).regions[r]? = some (a, n) → ∀ i < n,
      Rd (a + BitVec.ofNat 64 i)) ∧
    ∀ (r : Nat) (a : BitVec 64) (n : Nat), (envOW y m0 d ro ret).regions[r]? = some (a, n) →
      r ∉ (envOW y m0 d ro ret).roRegions → ∀ i < n, Wr (a + BitVec.ofNat 64 i) := by
  refine ⟨fun r a n hb i hi => ?_, fun r a n hb hr i hi => ?_⟩
  · rcases r with _ | _ | r
    · cases hb
      exact hRd _ (dn_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2
    · simp [envOW, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact hWr _ (dn_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · exact absurd hro hr
    · simp [envOW, Env.ofMachine] at hb

omit [Host] in
/-- A word of the frame, as the code reads it around a call. -/
theorem envOW_load [Kraken.Labels] {κ : SrcKind} {y : GJob κ} {d : MachineData} {ro : List Nat} {ret : BitVec 64}
    {o v : Nat} (h : WordAt d.dmem (fr m0 o) 8 v) : (envOW y m0 d ro ret).load 0 (48 + o) 8 = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Trace.eval_load (by
    show WordAt d.dmem (fr m0 0 - 48#64 + BitVec.ofNat 64 (48 + o)) 8 v
    rw [dn_add]
    exact h)

/-- **What both calls share**, from the walk's leaf. -/
theorem layers_leaf {e : Bool} {y : GJob (.copy e)} {cell : BitVec 64} {line : BitVec 64 × Nat} {len t bl i back : Nat}
    {st s : MachineState} {S : SState} {buf src : BitVec 64} {n : Nat} {esi edx ecx : Sym} (h0 : StackOk m0 N)
    (hN : 560 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome) (hI : y.Inv st.data.dmem)
    (E : WinReads y m0 N st.data.dmem Rd) (hbl : bl < 2 ^ 64) (A : AtLayersW k i y m0 cell line len t bl st)
    (hs : slotsOk 568 [(0, 8)] layerArgsW S = true)
    (hr : regsOk ((.rsi, esi) :: (.rdx, edx) :: (.rcx, ecx) :: layerRegsW) S = true)
    (hm : Match (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec) S s.data)
    (hsi : esi.eval (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec) = buf)
    (hdx : edx.eval (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec) = BitVec.ofNat 64 n)
    (hcx : ecx.eval (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec) = src)
    (hpc : s.pc = Kraken.Labels.label! layersL) (hret : retOf s.data = Host.addrOf (k + back)) :
    AtLayersCall k back y m0 buf src n bl st s := by
  obtain ⟨gs, gw, gm⟩ := slots_get hs
  simp only [layerRegsW, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hr
  obtain ⟨⟨-, -, -, -, -, hw, -⟩, -⟩ := hI
  have w : ∀ (i o v : Nat), (gpassWords y.gp y.src y.stream)[i]? = some (o, v) →
      (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec).load 1 o 8 = BitVec.ofNat 64 v ∧ v < 2 ^ 64 :=
    fun i o v hi => by
      have h : WordAt st.data.dmem (y.pass + BitVec.ofNat 64 o) 8 v :=
        ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))
      exact ⟨ProverX64V3Clmul.Trace.eval_load h, ProverX64V3Clmul.Trace.lt_of_wordAt h⟩
  have wL := w 4 80 y.gp.layer rfl
  have wg := w 5 88 y.gp.g rfl
  have wn := w 6 96 y.gp.numNtts rfl
  have wp := w 11 136 y.gp.step rfl
  have ww := w 12 144 y.gp.numNtts (by cases e <;> rfl)
  have hwf := envOW_wf (ro := [1]) (ret := (Host.addrOf (k + back)).toBitVec) List.mem_cons_self h0 hN hst E
  have hb0 : (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec).regions[0]? =
    some (fr m0 0 - 48#64, 568) := rfl
  -- an argument on the stack
  have arg : ∀ {o v : Nat} {e : Sym}, (o, e) ∈ layerArgsW → o + 8 ≤ 568 →
      e.eval (envOW y m0 st.data [1] (Host.addrOf (k + back)).toBitVec) = BitVec.ofNat 64 v → v < 2 ^ 64 →
      WordAt s.data.dmem (fr m0 0 - 48#64 + BitVec.ofNat 64 o) 8 v := fun {o v e} hi ho he hv => by
    have h := wrote_word hm hb0 ho (gs (o, e) hi) he
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  refine ⟨⟨hpc, hret, (hm.regs .rsp _ g4).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), hm.df.trans A.task.df,
    (hm.regs .rdi _ g10).trans A.r12, (hm.regs .rsi _ g1).trans hsi, (hm.regs .rdx _ g2).trans hdx,
    (hm.regs .rcx _ g3).trans hcx, (hm.regs .r9 _ g11).trans (add_ev (a := .load 1 80 8) (b := .load 1 88 8) wL.1 wg.1),
    fun u hu => ?_⟩, hm.regs .r12 _ g7, hm.regs .r13 _ g8, hm.regs .r14 _ g9, (hm.regs .r15 _ g5).trans wn.1,
    (hm.regs .rbx _ g6).trans wp.1, hm.kept_ro hwf, fun q hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact arg (o := 8) (e := .load 1 144 8) (by simp [layerArgsW]) (by decide) ww.1 ww.2
    · exact arg (o := 16) (e := .load 1 80 8) (by simp [layerArgsW]) (by decide) wL.1 wL.2
    · exact arg (o := 24) (e := .load 1 80 8) (by simp [layerArgsW]) (by decide) wL.1 wL.2
    · exact arg (o := 32) (e := .reg .r11) (by simp [layerArgsW]) (by decide) A.r11 hbl
    · exact arg (o := 40) (e := .lit 0) (by simp [layerArgsW]) (by decide) rfl (by decide)
  · by_cases hin : InRange (fr m0 0 - 48#64) 568 q
    · rw [← BarFix.at_off (fr m0 0 - 48#64) q] at hq ⊢
      refine keep_byte hm hb0 gm hin fun ab hab h' => hq ?_
      refine ProverAsm.Runtime.inRange_ofLt ?_
      simp only [layerArgsW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h' <;> omega
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr x n hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin hin'

/-- The state of the walks to a call. -/
theorem envOW_match {e : Bool} {y : GJob (.copy e)} {cell : BitVec 64} {line : BitVec 64 × Nat} {len t bl i : Nat}
    {st : MachineState} {ret : BitVec 64} (A : AtLayersW k i y m0 cell line len t bl st) :
    Match (envOW y m0 st.data [1] ret) sOther st.data := by
  refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
  · show reg st.data .rsp = fr m0 0 - 48#64 + BitVec.ofInt 64 56
    rw [show reg st.data .rsp = _ from A.task.rsp]
    exact (dn_add m0 8).symm
  · show reg st.data .r15 = y.pass + BitVec.ofInt 64 0
    rw [A.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]

variable {e : Bool} {y : GJob (.copy e)} {cell : BitVec 64} {line : BitVec 64 × Nat} {len t bl : Nat} {st : MachineState}

/-- **To the call for the window's first block**: on the stage, with no source. -/
theorem first_layers (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h0 : StackOk m0 N)
    (hN : 560 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome) (hI : y.Inv st.data.dmem)
    (E : WinReads y m0 N st.data.dmem Rd) (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q)
    (hbl : bl < 2 ^ 64) (A : AtLayersW k 547 y m0 cell line len t bl st) :
    Eventually (step1Acc Rd Wr Host.exe) (AtLayersCall k 565 y m0 line.1 0#64 y.stageLen bl st) st := by
  obtain ⟨S, hw, hs, hr⟩ := wWFirst_run
  obtain ⟨hR, hW⟩ := envOW_acc (ro := [1]) (ret := (Host.addrOf (k + 565)).toBitVec) (Wr := Wr) List.mem_cons_self h0
    hN E hRd hWr
  have word : ∀ (o : Nat) (v : BitVec 64), (o, v) ∈ winWords y m0 cell line →
      (envOW y m0 st.data [1] (Host.addrOf (k + 565)).toBitVec).load 0 (48 + o) 8 = v := fun o v h =>
    (envOW_load (A.task.loop.words (o, v) h)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  refine walk_thenAcc hk hw (envOW_wf List.mem_cons_self h0 hN hst E) ⟨rfl, trivial⟩ hR hW A.pc (envOW_match A)
    ⟨fun s ⟨hm, _, hp⟩ => .done _ ?_, trivial⟩
  exact layers_leaf h0 hN hst hI E hbl A hs hr hm (word 56 line.1 (by simp [winWords]))
    (word 80 (BitVec.ofNat 64 y.stageLen) (by simp [winWords])) rfl hp.1 hp.2

/-- **To the call for another block**: on the scratch, from the stage, whose words are in R8. -/
theorem other_layers (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h0 : StackOk m0 N)
    (hN : 560 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome) (hI : y.Inv st.data.dmem)
    (E : WinReads y m0 N st.data.dmem Rd) (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q)
    (hbl : bl < 2 ^ 64) (A : AtLayersW k 590 y m0 cell line len t bl st) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s =>
      AtLayersCall k 610 y m0 (line.1 + BitVec.ofNat 64 (8 * y.stageLen)) line.1 y.scrLen bl st s ∧
      reg s.data .r8 = BitVec.ofNat 64 y.stageLen) st := by
  obtain ⟨S, hw, hs, hr⟩ := wWOther_run
  obtain ⟨hR, hW⟩ := envOW_acc (ro := [1]) (ret := (Host.addrOf (k + 610)).toBitVec) (Wr := Wr) List.mem_cons_self h0
    hN E hRd hWr
  have word : ∀ (o : Nat) (v : BitVec 64), (o, v) ∈ winWords y m0 cell line →
      (envOW y m0 st.data [1] (Host.addrOf (k + 610)).toBitVec).load 0 (48 + o) 8 = v := fun o v h =>
    (envOW_load (A.task.loop.words (o, v) h)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have w56 := word 56 line.1 (by simp [winWords])
  have w72 := word 72 (line.1 + BitVec.ofNat 64 (8 * y.stageLen)) (by simp [winWords])
  have w80 := word 80 (BitVec.ofNat 64 y.stageLen) (by simp [winWords])
  have w104 := word 104 (BitVec.ofNat 64 y.scrLen) (by simp [winWords])
  -- the registers, without R8
  have hr' : regsOk ((.rsi, .load 0 120 8) :: (.rdx, .load 0 152 8) :: (.rcx, .load 0 104 8) :: layerRegsW) S =
      true ∧ S.reg .r8 = some (.load 0 128 8) := by
    simp only [regsOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    exact ⟨⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2⟩, hr.2.2.2.1⟩
  refine walk_thenAcc hk hw (envOW_wf List.mem_cons_self h0 hN hst E) ⟨rfl, trivial⟩ hR hW A.pc (envOW_match A)
    ⟨fun s ⟨hm, _, hp⟩ => .done _ ?_, trivial⟩
  exact ⟨layers_leaf h0 hN hst hI E hbl A hs hr'.1 hm w72 w104 w56 hp.1 hp.2, (hm.regs .r8 _ hr'.2).trans w80⟩

/-! ## After the layers -/

/-- The walk from a return of `run_layers`: `oa`, `on` the offsets of the group's alignment word and of its number of
lines, `e0` the start of the copy with `memcpy`, `d64`, `d32` the divisions. -/
@[expose] def BackWalk (i0 oa on e0 d64 d32 : Nat) : Prop :=
  ∃ S0 S1 S2 S3 S4, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW i0 sBackW =
      some [⟨[(cPlainW, true)], S0, .at e0⟩, ⟨[(cOffW (48 + oa), true), (cPlainW, false)], S1, .at 1532⟩,
        ⟨[(cNoLinesW, true), (cOffW (48 + oa), false), (cPlainW, false)], S2, .at 1558⟩,
        ⟨[(cSmallW (48 + on), true), (cNoLinesW, false), (cOffW (48 + oa), false), (cPlainW, false)], S3, .at d32⟩,
        ⟨[(cSmallW (48 + on), false), (cNoLinesW, false), (cOffW (48 + oa), false), (cPlainW, false)], S4,
          .at d64⟩] ∧
    (S0.mem = [] ∧ regsOk backRegsW S0 = true) ∧
    (S3.mem = [] ∧ regsOk (lineRegsW (48 + on) (.un .trunc .W32 (.load 0 (48 + on) 8))) S3 = true) ∧
    S4.mem = [] ∧ regsOk (lineRegsW (48 + on) (.load 0 (48 + on) 8)) S4 = true

omit [Host] in
theorem back_first : BackWalk 565 256 248 635 583 717 := wWFirstBack_run

omit [Host] in
theorem back_other : BackWalk 610 192 184 654 628 763 := wWOtherBack_run

/-- **From a return of `run_layers`**, with the rows' stride `step` in RBX and a row's words in R15. The group has `R`
rows of `n` words.

- A window without the stream byte: to the copy with `memcpy`.
- A window with it: past the division of the group's `L * R` lines by a row's `L`. -/
theorem layers_back {i0 oa on e0 d64 d32 n L R I : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hw : BackWalk i0 oa on e0 d64 d32)
    (hdv : ProverX64V3Clmul.Ntt.RunClosure0.code[d64]? = some (divDir .W64 .rcx) ∧
      ProverX64V3Clmul.Ntt.RunClosure0.code[d32]? = some (divDir .W32 .rcx)) (h0 : StackOk m0 N) (hN : 560 ≤ N)
    (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome) (E : WinReads y m0 N st.data.dmem Rd)
    (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q)
    (hstrm : st.data.dmem.get? (fr m0 23) = some (if y.stream then 1 else 0))
    (hpass : WordAt st.data.dmem (fr m0 32) 8 y.pass.toNat)
    (hn : WordAt st.data.dmem (y.pass + BitVec.ofNat 64 144) 8 n)
    (hal : y.stream = true → WordAt st.data.dmem (fr m0 oa) 8 0 ∧ WordAt st.data.dmem (fr m0 on) 8 (L * R) ∧
      n = 8 * L ∧ 0 < L ∧ 0 < R ∧ L * R < 2 ^ 61)
    (hpc : st.pc = Host.addrOf (k + i0)) (hsp : rspOf st.data = fr m0 0 - 48#64 + 8#64)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 I) (h15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (hdf : st.data.df = false) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => AfterLayers m0 st.data s.data (I * n) ∧
      (y.stream = false → s.pc = Host.addrOf (k + e0)) ∧
      (y.stream = true → (∃ i ∈ [d64, d32], s.pc = Host.addrOf (k + (i + 1))) ∧
        reg s.data .rsi = BitVec.ofNat 64 (L * R) ∧ reg s.data .rdx = 0#64 ∧
        reg s.data .rcx = BitVec.ofNat 64 L)) st := by
  obtain ⟨S0, S1, S2, S3, S4, hw, ⟨z0, r0⟩, ⟨z3, r3⟩, z4, r4⟩ := hw
  simp only [backRegsW, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at r0
  simp only [lineRegsW, backRegsW, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at r3 r4
  have hwf := envOW_wf (ro := [0, 1]) (ret := 0#64) (List.mem_cons_of_mem _ List.mem_cons_self) h0 hN hst E
  obtain ⟨hR, hW⟩ := envOW_acc (ro := [0, 1]) (ret := 0#64) (Wr := Wr) (List.mem_cons_of_mem _ List.mem_cons_self) h0
    hN E hRd hWr
  have hn64 := ProverX64V3Clmul.Trace.lt_of_wordAt hn
  have hm0 : Match (envOW y m0 st.data [0, 1] 0#64) sBackW st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show (envOW y m0 st.data [0, 1] 0#64).load 0 (48 + 32) 8 = y.pass + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    exact (envOW_load hpass).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  -- the stream byte
  have vs : (envOW y m0 st.data [0, 1] 0#64).load 0 (48 + 23) 1 = BitVec.ofNat 64 (if y.stream then 1 else 0) := by
    refine ProverX64V3Clmul.Trace.eval_load (wordAt_of_digits (by split <;> decide) fun j hj => ?_)
    obtain rfl : j = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show st.data.dmem.get? (fr m0 0 - 48#64 + BitVec.ofNat 64 (48 + 23)) = _
    rw [dn_add, hstrm]
    cases y.stream <;> rfl
  have t1 : cPlainW.eval (envOW y m0 st.data [0, 1] 0#64) = !y.stream := by
    show (low .W8 ((envOW y m0 st.data [0, 1] 0#64).load 0 (48 + 23) 1) == low .W8 (BitVec.ofNat 64 0)) = _
    rw [vs]
    cases y.stream <;> decide
  -- the registers that all leaves have
  have fin : ∀ {S' : SState} {s : MachineState}, Match (envOW y m0 st.data [0, 1] 0#64) S' s.data → S'.mem = [] →
      (S'.reg .rsp = some (.ptr 0 56) ∧ S'.reg .rbx = some (.bin .mul .W64 (.reg .rbx) (.reg .r15)) ∧
        S'.reg .r12 = some (.reg .r12) ∧ S'.reg .r13 = some (.reg .r13) ∧ S'.reg .r14 = some (.reg .r14)) →
      AfterLayers m0 st.data s.data (I * n) := fun {S' s} hm hz ⟨g1, g2, g3, g4, g5⟩ =>
    ⟨(hm.regs .rsp _ g1).trans (dn_add m0 8),
      (hm.regs .rbx _ g2).trans (mul_ev (a := .reg .rbx) (b := .reg .r15) hbx h15), hm.regs .r12 _ g3,
      hm.regs .r13 _ g4, hm.regs .r14 _ g5, hm.df.trans hdf,
      fun q => congrArg (fun d : DataMem => d.get? q) (hm.dmem_eq_ro hwf hz)⟩
  have strm : ∀ {b : Bool}, cPlainW.eval (envOW y m0 st.data [0, 1] 0#64) = b → y.stream = !b := fun h => by
    rw [← h, t1, Bool.not_not]
  -- the values of a window with the stream byte
  have vals : y.stream = true → (cOffW (48 + oa)).eval (envOW y m0 st.data [0, 1] 0#64) = false ∧
      linesW.eval (envOW y m0 st.data [0, 1] 0#64) = BitVec.ofNat 64 L ∧
      (envOW y m0 st.data [0, 1] 0#64).load 0 (48 + on) 8 = BitVec.ofNat 64 (L * R) ∧ L < 2 ^ 61 := fun h => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hal h
    have hL : L * 1 ≤ L * R := Nat.mul_le_mul_left L a5
    refine ⟨?_, ?_, envOW_load a2, by omega⟩
    · show (!(low .W64 ((envOW y m0 st.data [0, 1] 0#64).load 0 (48 + oa) 8) == low .W64 (BitVec.ofNat 64 0))) = false
      rw [envOW_load a1]
      decide
    · have hv : (Sym.load 1 144 8).eval (envOW y m0 st.data [0, 1] 0#64) = BitVec.ofNat 64 n :=
        ProverX64V3Clmul.Trace.eval_load hn
      refine (shr3_eval hv hn64).trans ?_
      rw [a3, Nat.mul_div_cancel_left L (by decide)]
  -- past a division
  have go : ∀ {w' : Width} {i : Nat} {S' : SState} {ax : Sym} {s1 : MachineState}, (w' = .W32 ∨ w' = .W64) →
      i ∈ [d64, d32] → ProverX64V3Clmul.Ntt.RunClosure0.code[i]? = some (divDir w' .rcx) → L * R < 2 ^ w'.bits →
      L < 2 ^ w'.bits → y.stream = true → Match (envOW y m0 st.data [0, 1] 0#64) S' s1.data → S'.mem = [] →
      (S'.reg .rax = some ax ∧ S'.reg .rdx = some (.lit 0) ∧ S'.reg .rcx = some linesW ∧
        S'.reg .rsi = some (.load 0 (48 + on) 8) ∧ S'.reg .rsp = some (.ptr 0 56) ∧
        S'.reg .rbx = some (.bin .mul .W64 (.reg .rbx) (.reg .r15)) ∧ S'.reg .r12 = some (.reg .r12) ∧
        S'.reg .r13 = some (.reg .r13) ∧ S'.reg .r14 = some (.reg .r14)) →
      ax.eval (envOW y m0 st.data [0, 1] 0#64) = BitVec.ofNat 64 (L * R) → s1.pc = Host.addrOf (k + i) →
      Eventually (step1Acc Rd Wr Host.exe) (fun s => AfterLayers m0 st.data s.data (I * n) ∧
        (y.stream = false → s.pc = Host.addrOf (k + e0)) ∧
        (y.stream = true → (∃ i ∈ [d64, d32], s.pc = Host.addrOf (k + (i + 1))) ∧
          reg s.data .rsi = BitVec.ofNat 64 (L * R) ∧ reg s.data .rdx = 0#64 ∧
          reg s.data .rcx = BitVec.ofNat 64 L)) s1 := by
    intro w' i S' ax s1 hw' hi hc h1 h2 hy hm hz ⟨g1, g2, g3, g4, g5⟩ hax hpc1
    obtain ⟨-, v2, v3, -⟩ := vals hy
    obtain ⟨-, -, -, a4, -, -⟩ := hal hy
    have F := fin hm hz g5
    refine (div_reg hk hw' hc a4 h1 h2 hpc1 ((hm.regs .rax _ g1).trans hax) (hm.regs .rdx _ g2)
      ((hm.regs .rcx _ g3).trans v2)).monoR fun s2 ⟨hpc2, _, hdx, hkeep, hdf2, hd⟩ => ?_
    refine ⟨⟨(hkeep _ (by decide) (by decide)).trans F.rsp, (hkeep _ (by decide) (by decide)).trans F.rbx,
      (hkeep _ (by decide) (by decide)).trans F.r12, (hkeep _ (by decide) (by decide)).trans F.r13,
      (hkeep _ (by decide) (by decide)).trans F.r14, hdf2.trans F.df, fun q => (hd q).trans (F.mem q)⟩,
      fun h => absurd (h.symm.trans hy) Bool.false_ne_true, fun _ => ⟨⟨i, hi, hpc2⟩,
        (hkeep _ (by decide) (by decide)).trans ((hm.regs .rsi _ g4).trans v3), ?_,
        (hkeep _ (by decide) (by decide)).trans ((hm.regs .rcx _ g3).trans v2)⟩⟩
    rw [hdx, Nat.mul_mod_right]
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hR hW hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro s ⟨hm, hcs, hpc'⟩
    have hy : y.stream = false := strm hcs.1
    exact .done _ ⟨fin hm z0 r0, fun _ => hpc', fun h => absurd (hy.symm.trans h) Bool.false_ne_true⟩
  · rintro s ⟨-, hcs, -⟩
    exact absurd ((vals (strm hcs.2.1)).1.symm.trans hcs.1) Bool.false_ne_true
  · rintro s ⟨-, hcs, -⟩
    exfalso
    have hy : y.stream = true := strm hcs.2.2.1
    obtain ⟨-, v2, -, v4⟩ := vals hy
    obtain ⟨-, -, -, a4, -, -⟩ := hal hy
    have h : (low .W64 (linesW.eval (envOW y m0 st.data [0, 1] 0#64)) == low .W64 (BitVec.ofNat 64 0)) = true := hcs.1
    rw [v2, low_W64, low_W64, beq_iff_eq] at h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    omega
  · rintro s ⟨hm, hcs, hpc'⟩
    have hy : y.stream = true := strm hcs.2.2.2.1
    obtain ⟨-, v2, v3, v4⟩ := vals hy
    obtain ⟨-, -, -, -, -, a6⟩ := hal hy
    have h : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .or .W64 ((envOW y m0 st.data [0, 1] 0#64).load 0
      (48 + on) 8) (linesW.eval (envOW y m0 st.data [0, 1] 0#64))) (BitVec.ofNat 64 2305843004918726656)) ==
        low .W64 (BitVec.ofNat 64 0)) = true := hcs.1
    rw [v3, v2] at h
    simp only [BinOp.apply, low_W64, ext_W64] at h
    rw [beq_iff_eq] at h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L * R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2305843004918726656 < 2 ^ 64 by decide), Nat.zero_mod] at h1
    have h2 := mask_lt h1 (Nat.or_lt_two_pow a6 v4)
    have l1 : L * R < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or h2
    have l2 : L < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or h2
    refine go (.inl rfl) (by simp) hdv.2 l1 l2 hy hm z3 r3 ?_ hpc'
    show UnOp.apply .trunc .W32 ((envOW y m0 st.data [0, 1] 0#64).load 0 (48 + on) 8) = _
    rw [v3]
    exact ProverAsm.Commit.X64.Absorb.trunc32_apply l1
  · rintro s ⟨hm, hcs, hpc'⟩
    have hy : y.stream = true := strm hcs.2.2.2.1
    obtain ⟨-, -, v3, v4⟩ := vals hy
    obtain ⟨-, -, -, -, -, a6⟩ := hal hy
    have p1 : L * R < 2 ^ 64 := by omega
    have p2 : L < 2 ^ 64 := by omega
    exact go (.inr rfl) (by simp) hdv.1 p1 p2 hy hm z4 r4 v3 hpc'

end

end

#guard_axioms first_layers
#guard_axioms other_layers
#guard_axioms layers_back

end ProverX64V3Clmul.Ntt.GatheredRun
