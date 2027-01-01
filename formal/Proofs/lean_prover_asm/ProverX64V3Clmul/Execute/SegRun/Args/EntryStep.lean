module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Args.Edge
public import ProverX64V3Clmul.Execute.SegRun.Args.Entry
import Elf.X64.Sym.Cfg.RtPost
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Contract
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Prediction::args` (x86-64): the entry's step

- `ent_short`: the entry's capacity test passes, so `capacity_overflow` is not reached;
- `rehash_pre`: hashbrown's empty table in the frame, as `reserve_rehash` takes it (`TablePre`), and the bytes that it takes of the run (`rehash_in`);
- `rehash_eff`, `rehash_rt`: what the call did, and the runtime after it, the table's block live;
- `entry_step`: from the entry an allocation failure, the result with no arguments, or `reserve_rehash(n)`'s return.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Fr (not_own_clean)
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion BlocksLive NotOwned)
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverAsm.Runtime.HashTable (RawTable TablePre TablePost RawTableAtBy)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)

public section

variable {c : Call}

section
variable [Kraken.Labels] (he : Entry c)
include he

/-- **The empty table in the frame**, as `reserve_rehash` takes it. -/
theorem rehash_pre {d : MachineData} (hrt : RtNow c c.σ [] d) (hd : rspOf d = c.base) (hk : c.fr.Keeps d)
    (hdf : d.df = false) (hdi : reg d .rdi = c.base + 40#64)
    (hw : ∀ q < 4, WordAt d.dmem (c.base + BitVec.ofNat 64 (40 + 8 * q)) 8
      (if q = 0 then (addrOf emptyGroupLabel).toNat else 0))
    (hc : ∀ q ∈ argsConsts, ∀ i < 16, d.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i)) {n : Nat} (hsi : (reg d .rsi).toNat = n) :
    TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = n) c.rt c.S c.σ (addrOf emptyGroupLabel)
      emptyTbl (fun _ => none) d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF : argsFrame = 224 := rfl
  have hS : frameSize = 224 := rfl
  have m0 : argsConsts[0] ∈ argsConsts := List.getElem_mem ..
  have m4 : argsConsts[4] ∈ argsConsts := List.getElem_mem ..
  obtain ⟨g1, g2, g3, -⟩ := he.consts _ m0
  obtain ⟨p1, p2, p3, -⟩ := he.consts _ m4
  have fg := he.area_frame g1 (by decide)
  have fp := he.area_frame p1 (by decide)
  have hb40 : (c.base + 40#64).toNat = c.base.toNat + 40 := toNat_add_ofNat _ 40 (by omega)
  have hbs : (rspOf d - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [hd, he.base_sub, h3]; omega
  -- a constant is off the callee's stack
  have off : ∀ q ∈ argsConsts, Apart (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) (addrOf q.1) 16 := fun q hq => by
    refine apart_of_bytes (by omega) (by decide) fun i hi hr => (he.consts q hq).1.2.2.1 i hi ?_
    unfold scratchRet
    rw [inRange_iff (by omega), hbs] at hr
    rw [inRange_iff (by rw [h3]; omega), h3]
    omega
  have hdr : ∀ i < 32, ∃ j < frameSize + 8, c.base + 40#64 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 j :=
    fun i hi => ⟨40 + i, by omega, addr_add c.base 40 i⟩
  have hnwH : NoWrap (c.base + 40#64) 32 := by unfold NoWrap; omega
  have inH : ∀ {p}, InRange (c.base + 40#64) 32 p → ∃ j < frameSize + 8, p = c.base + BitVec.ofNat 64 j := fun h => by
    rw [inRange_iff hnwH] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact hdr i hi
  unfold Apart at fg fp
  refine ⟨(by call_rule hdf), Fr.Ok.rtPre_call (f := c.fr) he.rt hrt.toRtNow hd hk, ⟨?_, ?_, ?_, ?_, g3, fun j hj => ?_, fun i _ hf => ?_⟩, emptyTbl_rep,
    (fun _ h => nomatch h), fun q hq => ?_, ⟨fun r hr => ?_, ?_⟩, fun p hp => ?_, fun l hl i hi h => ?_, hsi⟩
  · rw [hdi]; exact hw 0 (by decide)
  · rw [hdi, BitVec.add_assoc]; exact hw 1 (by decide)
  · rw [hdi, BitVec.add_assoc]; exact hw 2 (by decide)
  · rw [hdi, BitVec.add_assoc]; exact hw 3 (by decide)
  · have hj16 : j < 16 := hj
    refine (hc _ m0 j hj16).trans ((g2 j (by simpa [argsConsts] using hj16)).trans ?_)
    show some ((List.replicate 16 HashTable.ctrlEmpty)[j]'(by simpa using hj16)) = some HashTable.ctrlEmpty
    rw [List.getElem_replicate]
  · exact absurd hf (by simp [emptyTbl, RawTable.Full, HashTable.ctrlEmpty])
  · rw [seedsPools, List.mem_singleton] at hq
    subst hq
    exact ⟨fun i hi => (hc _ m4 i (by simpa using hi)).trans (p2 i hi), p3⟩
  · rw [hdi] at hr
    simp only [HashTable.regions, emptyTbl, ↓reduceIte, HashTable.poolRegions, seedsPools, List.map_cons, List.map_nil,
      List.length_replicate, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hnwH
    · show NoWrap (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8)
      unfold NoWrap; omega
    · exact g1.2.1
    · exact p1.2.1
  · rw [hdi]
    simp only [HashTable.regions, emptyTbl, ↓reduceIte, HashTable.poolRegions, seedsPools, List.map_cons, List.map_nil,
      List.length_replicate, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true, stackRegion]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨off _ m0, off _ m4⟩, he.groupPool⟩
    · unfold Apart; omega
    · unfold Apart
      simp only [argsConsts, List.getElem_cons_zero] at fg
      omega
    · unfold Apart
      replace fp : c.base.toNat + (frameSize + 8) ≤ (Kraken.label! seedsPoolLabel).toBitVec.toNat ∨
        (Kraken.label! seedsPoolLabel).toBitVec.toNat + 16 ≤ c.base.toNat := fp
      omega
  · obtain ⟨r, hr, hp⟩ := hp
    simp only [HashTable.poolRegions, seedsPools, List.map_cons, List.map_nil, List.length_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hdi] at hp
      obtain ⟨j, hj, rfl⟩ := inH hp
      exact not_own_clean hrt.own he.frame_clean hj
    · replace hp : InRange (addrOf argsConsts[4].1) 16 p := hp
      have hnw := p1.2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hp
      obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
      exact p1.2.2.2 i hi
  · rw [hdi] at h
    obtain ⟨j, hj, h5⟩ := inH h
    exact (he.safe_frame hrt.own hj).2 ⟨l, hl, i, hi, h5.symm⟩

omit [Kraken.Labels] he in
/-- An allocated table's block, as `ArgsPost` names it. -/
theorem block_eq {ctrl : BitVec 64} {m b : Nat} (h3 : 3 ≤ m) (hb : m + 1 = 2 ^ b) :
    HashTable.block 40 ctrl m = [cellTableBlock ctrl m] := by
  obtain ⟨n, hn⟩ : ∃ n, m + 1 = 4 * n := by
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 2 := ⟨b - 2, by
      by_contra h
      have : b < 2 := by omega
      interval_cases b <;> omega⟩
    exact ⟨2 ^ a, by rw [hb, Nat.pow_add]; omega⟩
  have : HashTable.ctrlOff 40 (m + 1) = 40 * (m + 1) := by unfold HashTable.ctrlOff; omega
  rw [HashTable.block, ite_eq_right (by omega), this, cellTableBlock]

end

variable [Host] {k : Nat}

/-! ## The call -/

/-- **What `reserve_rehash` did**: the header its own range, the rest of its writes outer memory. -/
theorem rehash_eff (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 0) entry (Pe0 c) g st) {S : SState} {d1 d2 : MachineData}
    (hm : Match (entry.envAt k g st.data) S d1) (hrt : RtNow c c.σ [] d1) (hd : rspOf d1 = c.base) {σ' : RtState}
    (hpost : RtPost c.rt c.S c.σ σ' (InRange (c.base + 40#64) 32) d1 d2)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (entry.envAt k g st.data) (Out c) c.m0 B g' p hdrLim (c.fr.rtFoot c.σ d1 fun _ ↦ False) d1 d2 c.fr.rel := by
  refine Fr.callEff_gift he.rt hrt.toRtNow hd (hA.kept.trans (hm.kept_ro hA.wf)) hpost (fun a h1 => ?_)
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi => ?_
  · obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
    have hF : argsFrame = 224 := rfl
    have hS : frameSize = 224 := rfl
    have e40 : (c.base + 40#64).toNat = c.base.toNat + 40 := toNat_add_ofNat _ 40 (by omega)
    rw [inRange_iff (by omega), e40] at h1
    exact ⟨_, List.mem_singleton_self _, _, _, region0 (more := []) rfl hA, h1.1, by
      show a.toNat < c.base.toNat + 72; omega⟩
  · have hr7 : r < 7 := regions_lt (B := entry.toCut) hr
    have hcl := base_clean he (more := []) rfl rfl hA hr7 hr
    exact ⟨not_own_clean hrt.own hcl hi, Fr.Ok.not_scratch_clean (f := c.fr) he.rt hd hcl hi⟩

omit [Host] in
/-- A word read back. -/
theorem word_of {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : word d a = BitVec.ofNat 64 v := by
  have h1 : WordAt d a 8 (word d a).toNat := wordAt_of_digits (BitVec.isLt _) fun i hi => by
    rw [get?_of_word h.1 hi, Sym.byteOf, Nat.pow_mul]
  rw [← h.2, h1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- hashbrown's empty table, in a memory that kept the constants. -/
theorem emptyTbl_at (he : Entry c) {d : MachineData} (hc : ∀ q ∈ argsConsts, ∀ i < 16,
    d.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i)) :
    TblAt d.dmem (addrOf emptyGroupLabel) emptyTbl := by
  have m0 : argsConsts[0] ∈ argsConsts := List.getElem_mem ..
  obtain ⟨-, g2, g3, -⟩ := he.consts _ m0
  refine ⟨g3, fun j hj => ?_, fun i _ hf => absurd hf (by simp [emptyTbl, RawTable.Full, HashTable.ctrlEmpty])⟩
  have hj16 : j < 16 := hj
  refine (hc _ m0 j hj16).trans ((g2 j (by simpa [argsConsts] using hj16)).trans ?_)
  show some ((List.replicate 16 HashTable.ctrlEmpty)[j]'(by simpa using hj16)) = some HashTable.ctrlEmpty
  rw [List.getElem_replicate]

variable {g : Nat → BitVec 64} {st : MachineState}

/-- The runtime after a leaf that wrote the frame. -/
theorem ent_writes (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st)
    {S : SState} {d : MachineData} (hm : Match (entry.envAt k g st.data) S d) (hW : writesWithin S lim0 = true) :
    RtNow c c.σ [] d := by
  have hd : st.data = c.m0 := hA.p
  exact RtNow.leaf7 he (more := []) rfl hA (hd ▸ he.rtNow) hm hW lim0_ok

/-- The frame's writes are on the function's stack. -/
theorem inLim_scratch (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtC k c H B P g st) {a : BitVec 64}
    (h : InLim (B.envAt k g st.data) lim0 a) : scratch c.m0 (c.S + argsFrame) a := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  have hF : argsFrame = 224 := rfl
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton.mp hq'] at hb h1 h2
  rw [show ((0, 0, frameSize) : Nat × Nat × Nat).1 = 0 from rfl, region0 hrs hA] at hb
  cases hb
  refine (ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr ?_
  simp only [frameSize] at r4 h1 h2
  omega

/-- The constants are kept. -/
theorem ent_const (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st)
    {S : SState} {d : MachineData} (hm : Match (entry.envAt k g st.data) S d) (hW : writesWithin S lim0 = true) :
    ∀ q ∈ argsConsts, ∀ i < 16, d.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i) := by
  have hd : st.data = c.m0 := hA.p
  have hEm : (entry.envAt k g st.data).mem0 = c.m0.dmem := congrArg MachineData.dmem hd
  have h0 : (entry.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) := region0 (more := []) rfl hA
  intro q hq i hi
  have hcl := he.const_clean hq
  have hf := he.area_frame (he.consts q hq).1 (by decide)
  rw [← hEm]
  refine hm.sameOutside_within hA.wf hW _ fun ⟨q', hq', b, sz, hb, h1, h2⟩ => ?_
  rw [List.mem_singleton.mp hq'] at hb h1 h2
  rw [show ((0, 0, frameSize) : Nat × Nat × Nat).1 = 0 from rfl, h0] at hb
  cases hb
  have hnw := hcl.1
  unfold NoWrap at hnw
  unfold Apart at hf
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  simp only at h1 h2
  omega

/-- What the prediction's words give. -/
theorem ent_args (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st) :
    (Sym.load 2 64 8).eval (entry.envAt k g st.data) = c.ha.ptr ∧
    (Sym.load 2 72 8).eval (entry.envAt k g st.data) = BitVec.ofNat 64 c.nArgs ∧
    fpS.eval (entry.envAt k g st.data) = BitVec.ofNat 64 (fp32 c.p c.kk) :=
  have hd : st.data = c.m0 := hA.p
  base_ent he (Env.base_eq ((env_base (more := []) (r := 2) rfl (BaseG.of (more := []) rfl rfl hA)
    (by decide)).trans rfl)) (congrArg MachineData.dmem hd) (hA.fixed.regs .rdx)

theorem nArgs_lt (he : Entry c) : c.nArgs < 2 ^ 59 := by
  have h1 := args_noWrap he
  have h2 : argBytes = 48 := rfl
  rw [h2] at h1
  omega

/-- The test of the count. -/
theorem ent_zero (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st) :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.load 2 72 8) (.load 2 72 8)) (.lit 0))).eval (entry.envAt k g st.data) =
      !decide (c.nArgs = 0) := by
  have hnlt := nArgs_lt he
  set E := entry.envAt k g st.data with hE
  have e23 : (Sym.load 2 72 8).eval E = BitVec.ofNat 64 c.nArgs := (ent_args he hA).2.1
  show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 2 72 8).eval E) ((Sym.load 2 72 8).eval E))
    (BitVec.ofNat 64 0)) = _
  rw [e23]
  congr 1
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega)]
  rfl

/-- **What a leaf of the entry wrote** is what the call may write. -/
theorem ent_same (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st) {S : SState} {d : MachineData}
    (hm : Match (entry.envAt k g st.data) S d) (hW : writesWithin S lim0 = true) :
    SameOutside c.m0.dmem d.dmem (CallW c.σ (c.S + argsFrame) c.m0 (InRange c.out 32)) := fun q hq => by
  have hd : st.data = c.m0 := hA.p
  have hEm : (entry.envAt k g st.data).mem0 = c.m0.dmem := congrArg MachineData.dmem hd
  rw [← hEm]
  refine hm.sameOutside_within hA.wf hW q fun h => hq ?_
  exact .inr (.inl (inLim_scratch he (more := []) rfl hA h))

/-- **The bytes that the callee takes** of the run. -/
theorem rehash_in (he : Entry c) (hr : c.ρ.Acc) {d : MachineData} (hd : rspOf d = c.base) (hk : c.fr.Keeps d)
    (hs : SameOutside c.m0.dmem d.dmem (CallW c.σ (c.S + argsFrame) c.m0 (InRange c.out 32))) (hdi : reg d .rdi = c.base + 40#64) :
    SeedsIn c.ρ c.S c.σ d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF : argsFrame = 224 := rfl
  have hS : frameSize = 224 := rfl
  have hfr : ∀ q, InRange (c.base + 40#64) 32 q → scratch c.m0 (c.S + argsFrame) q := fun q hq => by
    have e : (c.base + 40#64).toNat = c.base.toNat + 40 := toNat_add_ofNat _ 40 (by omega)
    rw [inRange_iff (by omega), e] at hq
    exact (ProverX64V3Clmul.KeccakGkr.scratch_iff h1).mpr (by omega)
  refine ⟨fun q hq => he.stkE q (Fr.Ok.scratch_sub (f := c.fr) he.rt hd hq), fun d' q hq => ?_, he.thaw.call hs fun q hq => ?_⟩
  · rw [hdi] at hq
    refine hr.stk d' q (he.stkE q ?_)
    have h := (ProverX64V3Clmul.KeccakGkr.scratch_iff h1).mp (hfr q hq)
    unfold scratchRet
    rw [inRange_iff (by omega), h3]
    omega
  · rcases hq with h | h | h | h
    · exact .inl h
    · refine .inr (.inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff h1).mpr ?_))
      unfold scratch at h
      rw [hd, he.base_sub, inRange_iff (by omega), h3] at h
      omega
    · rw [hdi] at h; exact .inr (.inl (hfr q h))
    · exact (Fr.Keeps.heapish hk h).imp id fun h => .inr (.inr h)

/-- **`reserve_rehash(n)`**, on to its return. -/
theorem entry_call (he : Entry c) (hr : c.ρ.Acc) (hre : SeedsReserveFor c.ρ (HoleKept c.m0) c.rt c.S)
    (hA : AtC k c (heap c 0) entry (Pe0 c) g st)
    {st1 : MachineState} (hm : Match (entry.envAt k g st.data) wEnt.S0 st1.data)
    (hpc : Stop.Ok (entry.envAt k g st.data) k st1 (.call seedsRehashLabel 46)) (hpos : 0 < c.nArgs) :
    Goal k c 0 g st1 := by
  obtain ⟨hok, hcv, hsp, hdi, hsi, -⟩ := ok_ent
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  obtain ⟨e22, e23, e24⟩ := ent_args he hA
  have hnlt := nArgs_lt he
  have hd : st.data = c.m0 := hA.p
  have hdf : (entry.envAt k g st.data).df = false := (congrArg MachineData.df hd).trans he.df
  have h0 : (entry.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) := region0 (more := []) rfl hA
  set E := entry.envAt k g st.data with hE
  have hW := callOk2_within hok
  have hrt1 := ent_writes he hA hm hW
  have hb : rspOf st1.data = c.base := by
    rw [rsp_of (more := []) rfl hA hm hsp]; exact BitVec.add_zero _
  have hk1 : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hrdi : reg st1.data .rdi = c.base + 40#64 := by
    exact (hm.regs .rdi _ hdi).trans (eval_ptr h0 40)
  have hrsi : (reg st1.data .rsi).toNat = c.nArgs := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hsi, e23, ofNat_toNat_lt (by omega)]
  have hword : ∀ q < 4, WordAt st1.data.dmem (c.base + BitVec.ofNat 64 (40 + 8 * q)) 8
      (if q = 0 then (addrOf emptyGroupLabel).toNat else 0) := fun q hq =>
    wordAt_of_digits (by split; exact BitVec.isLt _; decide) fun i hi => by
      rw [addr_add, hm.mem 0 _ _ h0 _ (by simp only [frameSize]; omega), memByte, ent_mem q hq i hi]
      show some (Sym.byteOf ((if q = 0 then Sym.label emptyGroupLabel else .lit 0).eval E) i) = _
      rw [Sym.byteOf, Nat.pow_mul]
      interval_cases q <;> rfl
  have hPc := rehash_pre he hrt1 hb hk1 (hm.df.trans hdf) hrdi hword (ent_const he hA hm hW) hrsi
  refine Eventually.monoR (At2.callSR (Stp := c.ρ.Stp) (B := rehashed) (P' := Pr c) (H' := heap c 1)
    (Qc := fun m m' => TablePost 40 seedEntryAt foldHash c.nArgs c.rt c.S c.σ (addrOf emptyGroupLabel) emptyTbl
      (fun _ => none) m m' ∧ HoleKept m m') hA hm hpc
    (hre c.nArgs c.σ (addrOf emptyGroupLabel) emptyTbl (fun _ => none) rfl hpos he.nArgs_le) ⟨hPc, rehash_in he hr hb hk1 (ent_same he hA hm hW) hrdi, hrt1.hole⟩ rfl
    (σ := σPred) (res := []) (resM := hdrRes) (p := 7) (lim := lim0) (clim := hdrLim) (cp := [])
    (Rc := c.fr.rtFoot c.σ st1.data fun _ ↦ False) hok fun st2 ⟨⟨hdf2, σ', ctrl, t, hpost, hown, hat, hrep, hadd, _,
      hlive, hmov, _, _⟩, hh⟩ => ?_) fun st2 h => h.elim (fun h => .inr ⟨1, _, h, by
        show (c.nArgs + 1) * itW < (c.nArgs + 2) * itW
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)⟩) fun h => .inl (.inr h)
  -- the table has room, so a block
  have h3 : 3 ≤ t.mask := hrep.small.resolve_left fun h0 => by
    have := (hrep.empty h0).2.1
    omega
  obtain ⟨b, hb2⟩ := hrep.pow2
  have hblk := block_eq (ctrl := ctrl) h3 hb2
  have hold : HashTable.block 40 (addrOf emptyGroupLabel) emptyTbl.mask = [] := rfl
  rw [hblk, hold] at hmov hlive
  have hH : Handed c.S c.σ σ' (fun _ ↦ False) st1.data st2.data (cellTableBlock ctrl t.mask).1
      (cellTableBlock ctrl t.mask).2 := by
    rcases hmov with h | h
    · exact absurd h (List.cons_ne_nil _ _)
    · obtain ⟨m1, m2, m3⟩ := h _ (List.mem_singleton_self _)
      exact ⟨m1, m2, fun i hi => ⟨(m3 i hi).1.imp id fun h => h.imp id fun ⟨_, h, _⟩ => (nomatch h), (m3 i hi).2⟩⟩
  have hown' : ∀ p, σ'.own p → c.σ.own p ∨ (st1.data.dmem.get? p).isNone := fun p hp => by
    rcases hown p hp with h | h | ⟨_, h, _⟩
    · exact .inl h
    · exact .inr h
    · rw [hold] at h; exact nomatch h
  rw [show reg st1.data .rdi = c.base + 40#64 from hrdi] at hat hpost
  have hno : (fun p ↦ InRegions (HashTable.block 40 (addrOf emptyGroupLabel) emptyTbl.mask) p) = fun _ ↦ False :=
    funext fun p ↦ propext ⟨fun ⟨_, h, _⟩ => (nomatch (hold ▸ h)), False.elim⟩
  have hpost : RtPost c.rt c.S c.σ σ' (InRange (c.base + 40#64) 32) st1.data st2.data := by
    refine ⟨?_, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1.mono fun a h => ?_, fun p hp => ?_, hpost.2.2.2.2.2⟩
    · have h := hpost.1
      rwa [show InRegions (HashTable.block 40 (addrOf emptyGroupLabel) emptyTbl.mask) = fun _ ↦ False from hno] at h
    · exact h.imp_right (.imp_right (.imp_left fun h => h.elim id fun ⟨_, h, _⟩ => nomatch (hold ▸ h)))
    · exact (hown' p hp).imp_right .inl
  have hrt2 : RtNow c σ' [cellTableBlock ctrl t.mask] st2.data :=
    ⟨Fr.RtNow.alloc_of he.rt hrt1.toRtNow hk1 hpost hown' hH hlive hh, hlive⟩
  have hE0 : E.base 0 = c.base := Env.base_eq h0
  have g34 : gC σPred [] hdrRes E st2.data 34 = ctrl := by
    show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 40) = _
    rw [hE0]
    exact (word_of hat.ptr).trans (ofNat_toNat' _).symm
  have g35 : gC σPred [] hdrRes E st2.data 35 = BitVec.ofNat 64 t.mask := by
    show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 48) = _
    rw [hE0]
    exact word_of (by have := hat.mask; rwa [BitVec.add_assoc] at this)
  have g36 : gC σPred [] hdrRes E st2.data 36 = BitVec.ofNat 64 t.growth := by
    show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 56) = _
    rw [hE0]
    exact word_of (by have := hat.growth; rwa [BitVec.add_assoc] at this)
  have g37 : gC σPred [] hdrRes E st2.data 37 = BitVec.ofNat 64 t.items := by
    show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 64) = _
    rw [hE0]
    exact word_of (by have := hat.items; rwa [BitVec.add_assoc] at this)
  have hbg' : BaseG c (gC σPred [] hdrRes E st2.data) := by
    refine hbg.keep fun j hj => ?_
    have h1 : ([] : List (Reg64 × Nat)).find? (fun q => q.2 == j) = none := rfl
    have h2 : hdrRes.find? (fun q => q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq => by
      simp only [hdrRes, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [beq_iff_eq]
      rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega
    have h3 : σPred.lookup j = none := lookup_lt (m := 22) (by decide) hj
    simp only [gC, h1, h2, sv, h3, Option.getD_none]
    rfl
  refine ⟨rehash_eff he hA hm hrt1 hb hpost,
    (fun _ h => nomatch h), fresh2_none (by decide), (fun _ h => nomatch h),
    align_ok he (env_r0 (more := []) rfl hbg') (env_base (more := []) rfl hbg' (by decide))
      (env_base (more := []) rfl hbg' (by decide)) (env_base (more := []) rfl hbg' (by decide)),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    ⟨hdf2, e22, e23, e24⟩, hpos, t, σ', g35, g36, g37, ?_, by rw [seedsUpTo_zero]; exact hrep, Nat.zero_le _, hadd, h3,
    by rw [g34]; exact hrt2⟩
  rw [g34]
  exact ⟨hat.align, hat.ctrlBytes, hat.elems⟩

/-- **No arguments**: the empty table is the result. -/
theorem entry_empty (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st)
    {st1 : MachineState} (hm : Match (entry.envAt k g st.data) wEnt.S1 st1.data)
    (hpc : st1.pc = Host.addrOf (k + finish.i)) (hn0 : c.nArgs = 0) : Goal k c 0 g st1 := by
  obtain ⟨-, -, -, -, -, -, hokE, -, -⟩ := ok_ent
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  obtain ⟨e22, e23, e24⟩ := ent_args he hA
  have hd : st.data = c.m0 := hA.p
  have hdf : (entry.envAt k g st.data).df = false := (congrArg MachineData.df hd).trans he.df
  have hW := edgeOk2_within hokE
  have hrt1 := ent_writes he hA hm hW
  have hT := emptyTbl_at he (ent_const he hA hm hW)
  have hR : emptyTbl.Rep foldHash (seedsUpTo c.p c.kk c.nArgs) := by
    rw [hn0, seedsUpTo_zero]; exact emptyTbl_rep
  have hB := blkEdge (B := finish) (mB := []) (j' := 15) he (mA := []) rfl rfl (fun _ _ => Iff.rfl)
    (fun r h1 h2 => by simp at h2; omega) (by decide) rfl hA hbg hm hpc hokE (by decide) lim0_ok hrt1
    (fun _ h => nomatch h) (.inr (.inl (Nat.zero_le _))) (fun _ h => nomatch h) (fun _ h => .inl h) (P' := Pe c)
    ⟨⟨hm.df.trans hdf, e22, e23, e24⟩, emptyTbl, c.σ, rfl, rfl, rfl, hT, hR, .inl ⟨hn0, rfl, rfl, hrt1⟩⟩
  refine .done _ (.inr ⟨15, _, hB, ?_⟩)
  exact Nat.mul_pos (Nat.succ_pos _) (by decide)

/-- The shorter of the predicted cursors and their steps, the capacity that the entry tests. -/
@[expose] def shortS : Sym := .ite (.cmp .ult .W64 (.load 2 48 8) (.load 2 16 8)) (.load 2 48 8) (.load 2 16 8)

/-- **The entry's capacity test passes** (`ArgsPre.cursors`): `capacity_overflow` is not reached. -/
theorem ent_short (he : Entry c) (hA : AtC k c (heap c 0) entry (Pe0 c) g st) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 shortS (.lit 60)) (.lit 0)).eval (entry.envAt k g st.data) = true := by
  set E := entry.envAt k g st.data with hE
  have hb : E.base 2 = c.pr := Env.base_eq ((env_base (more := []) (r := 2) rfl (BaseG.of (more := []) rfl rfl hA) (by decide)).trans rfl)
  have hm : E.mem0 = c.m0.dmem := congrArg MachineData.dmem hA.p
  have w : ∀ {o v : Nat}, WordAt c.m0.dmem (c.pr + BitVec.ofNat 64 o) 8 v → (Sym.load 2 o 8).eval E = BitVec.ofNat 64 v := fun h ↦ by
    show E.load 2 _ 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hm, h.2]
  have h1 : WordAt c.m0.dmem (c.pr + BitVec.ofNat 64 48) 8 c.p.dcur.length := by
    have := he.pred.dcurs.2.2.1
    rwa [BitVec.add_assoc] at this
  have h2 : WordAt c.m0.dmem (c.pr + BitVec.ofNat 64 16) 8 c.p.at2.cursors.length := he.pred.cursors.2.2.1
  have hv : (shortS.eval E).toNat < 2 ^ 60 := by
    show ((if CmpOp.apply .ult .W64 ((Sym.load 2 48 8).eval E) ((Sym.load 2 16 8).eval E) then (Sym.load 2 48 8).eval E
      else (Sym.load 2 16 8).eval E) : BitVec 64).toNat < _
    rw [w h1, w h2]
    have hs := he.cursors
    have b1 : c.p.dcur.length < 2 ^ 64 := h1.2 ▸ (wordOf_lt_pow _ _ 8).trans_eq (by norm_num)
    have b2 : c.p.at2.cursors.length < 2 ^ 64 := h2.2 ▸ (wordOf_lt_pow _ _ 8).trans_eq (by norm_num)
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rw [ofNat_toNat_lt b1, ofNat_toNat_lt b2]
    by_cases hlt : c.p.dcur.length < c.p.at2.cursors.length
    · rw [decide_eq_true hlt, ite_eq_left rfl, ofNat_toNat_lt b1]; omega
    · rw [decide_eq_false hlt, ite_eq_right Bool.false_ne_true, ofNat_toNat_lt b2]; omega
  show CmpOp.apply .eq .W64 ((Sym.bin .shr .W64 shortS (.lit 60)).eval E) (BitVec.ofNat 64 0) = true
  have h3 : (Sym.bin .shr .W64 shortS (.lit 60)).eval E = 0#64 := by
    show BinOp.apply .shr .W64 (shortS.eval E) (BitVec.ofNat 64 60) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    show ((shortS.eval E) >>> 60).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hv]
  rw [h3]
  simp only [CmpOp.apply, low_W64, beq_self_eq_true]

/-- **The entry's step.** -/
theorem entry_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) (hre : SeedsReserveFor c.ρ (HoleKept c.m0) c.rt c.S)
    (hA : AtC k c (heap c 0) entry (Pe0 c) g st) : Goal k c 0 g st := by
  have hz := ent_zero he hA
  refine At2.walkA hr hp hA (in_base he hr rfl rfl (BaseG.of (more := []) rfl rfl hA)) wEnt ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · refine entry_call he hr hre hA hm hpc (Nat.pos_of_ne_zero ?_)
    have h1 : (!decide (c.nArgs = 0)) = true := hz.symm.trans hc.1
    rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h1
  · refine entry_empty he hA hm hpc ?_
    have h1 : (!decide (c.nArgs = 0)) = false := hz.symm.trans hc.1
    rwa [Bool.not_eq_false', decide_eq_true_iff] at h1
  · exact absurd ((ent_short he hA).symm.trans hc.1) (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Args
