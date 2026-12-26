module

public import ProverX64V3Clmul.Execute.SegRun.Args.Edge
public import ProverX64V3Clmul.Execute.SegRun.Args.Entry
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Prediction::args` (x86-64): the entry's step

- `stop14`: `capacity_overflow`'s call reaches a stop;
- `rehash_pre`: hashbrown's empty table in the frame, as `reserve_rehash` takes it (`TablePre`);
- `rehash_eff`, `rehash_rt`: what the call did, and the runtime after it, the table's block live;
- `entry_step`: from the entry a stop, the result with no arguments, or `reserve_rehash(n)`'s return.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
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

/-- The runtime at the entry. -/
theorem Entry.rtNow : RtNow c c.σ [] c.m0 :=
  ⟨⟨he.rt.2.1, he.rt.2.2.1, he.rt.2.2.2.2.1⟩, fun _ h => .inl h, .refl _, (fun _ h => nomatch h),
    HoleKept.refl _, rfl, rfl⟩

/-- **The empty table in the frame**, as `reserve_rehash` takes it. -/
theorem rehash_pre {d : MachineData} (hrt : RtNow c c.σ [] d) (hd : rspOf d = c.base) (hk : Kept c.m0.dmem d.dmem)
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
  refine ⟨hdf, he.rtPre_call hrt hd hk, ⟨?_, ?_, ?_, ?_, g3, fun j hj => ?_, fun i _ hf => ?_⟩, emptyTbl_rep,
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

/-! ## `capacity_overflow` -/

variable [Host] {k : Nat}

/-- **`capacity_overflow`'s call**: from a state at directive 14 whose 8 bytes below RSP are data memory, a stop. -/
theorem stop14 (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 14))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have := (rspOf st.data).isLt
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_cases hp wStop14 hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · simp only [List.mem_singleton] at hlf; subst hlf; rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · simp only [List.mem_singleton] at hlf
    subst hlf
    exact .done _ ⟨_, by simp [stopEntries], hh.2.2.1⟩

/-! ## The call -/

/-- What the call may write apart from the header: what the runtime owns, its scratch stack, and unmapped memory. -/
def callFoot (c : Call) (d : MachineData) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ scratch d c.S a ∨ (d.dmem.get? a).isNone

/-- **What `reserve_rehash` did**: the header its own range, the rest of its writes outer memory. -/
theorem rehash_eff (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st) {S : SState} {d1 d2 : MachineData}
    (hm : Match (entry.envAt k g st.data) S d1) (hrt : RtNow c c.σ [] d1) (hd : rspOf d1 = c.base) {σ' : RtState}
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → InRange (c.base + 40#64) 32 a) (hpost : RtPost c.rt c.S c.σ σ' G d1 d2)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (entry.envAt k g st.data) (Out c) c.m0 B g' p hdrLim (callFoot c d1) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
      have hF : argsFrame = 224 := rfl
      have hS : frameSize = 224 := rfl
      have e40 : (c.base + 40#64).toNat = c.base.toNat + 40 := toNat_add_ofNat _ 40 (by omega)
      have h1 := hG a h
      rw [inRange_iff (by omega), e40] at h1
      exact .inl ⟨_, List.mem_singleton_self _, _, _, region0 (more := []) rfl hA, h1.1, by
        show a.toNat < c.base.toNat + 72; omega⟩
    · exact .inr (.inl (.inr (.inr h)))
  rc a h := by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (he.scratch_out hd h)
    · exact .inr (unm_of_kept (hA.kept.trans (hm.kept_ro hA.wf)) h)
  apart r b n hr i hi h := by
    have hr7 : r < 7 := by
      have := regions_lt (B := entry.toCut) hr
      exact this
    have hcl := base_clean he (more := []) rfl rfl hA hr7 hr
    rcases h with h | h | h
    · exact not_own_clean hrt.own hcl hi h
    · exact he.not_scratch_clean hd hcl hi h
    · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **The runtime after the call**: the table's block live. -/
theorem rehash_rt (he : Entry c) {d1 d2 : MachineData} (hrt : RtNow c c.σ [] d1)
    (hk : Kept c.m0.dmem d1.dmem) {σ' : RtState} {G : BitVec 64 → Prop} (hpost : RtPost c.rt c.S c.σ σ' G d1 d2)
    (hown : ∀ p, σ'.own p → c.σ.own p ∨ (d1.dmem.get? p).isNone) {q : BitVec 64 × Nat}
    (hlive : σ'.live.Perm (q :: c.σ.live)) (hH : Handed c.S c.σ σ' (fun _ ↦ False) d1 d2 q.1 q.2) (hh : HoleKept d1 d2) :
    RtNow c σ' [q] d2 := by
  have hown' : ∀ p, σ'.own p → Heapish c p := fun p hp => (hown p hp).imp id fun h => unm_of_kept hk h
  refine ⟨hpost.rtAt, hown', hlive, fun b hb => ?_, hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  rw [List.mem_singleton.mp hb]
  refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
  obtain ⟨ho, hno, -⟩ := hH.2.2 i hi
  have h1 : Heapish c (q.1 + BitVec.ofNat 64 i) := by
    rcases ho with h | h | h
    · exact .inl h
    · exact .inr (unm_of_kept hk h)
    · exact h.elim
  exact ⟨h1.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish h1⟩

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
theorem ent_writes (he : Entry c) (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st)
    {S : SState} {d : MachineData} (hm : Match (entry.envAt k g st.data) S d) (hW : writesWithin S lim0 = true) :
    RtNow c c.σ [] d := by
  have hd : st.data = c.m0 := hA.p
  exact RtNow.leaf7 he (more := []) rfl hA (hd ▸ he.rtNow) hm hW lim0_ok

/-- The constants are kept. -/
theorem ent_const (he : Entry c) (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st)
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
theorem ent_args (he : Entry c) (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st) :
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
theorem ent_zero (he : Entry c) (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st) :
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

/-- **`reserve_rehash(n)`**, on to its return. -/
theorem entry_call (he : Entry c) (hre : SeedsRehashSpec c.rt c.S)
    (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st)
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
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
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
  refine (At2.callS (Stp := AtStop) (B := rehashed) (P' := Pr c) (H' := heap c 1)
    (Qc := fun m m' => TablePost 40 seedEntryAt foldHash c.nArgs c.rt c.S c.σ (addrOf emptyGroupLabel) emptyTbl
      (fun _ => none) m m' ∧ HoleKept m m') hA hm hpc
    (hre c.nArgs c.σ (addrOf emptyGroupLabel) emptyTbl (fun _ => none)) hPc rfl
    (σ := σPred) (res := []) (resM := hdrRes) (p := 7) (lim := lim0) (clim := hdrLim) (cp := [])
    (Rc := callFoot c st1.data) hok fun st2 ⟨⟨hdf2, σ', ctrl, t, hpost, hown, hat, hrep, hadd, _,
      hlive, hmov, _, _⟩, hh⟩ => ?_).mono fun st2 h => h.elim (fun h => .inr ⟨1, _, h, by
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
  have hrt2 := rehash_rt he hrt1 hk1 hpost hown' hlive hH hh
  rw [show reg st1.data .rdi = c.base + 40#64 from hrdi] at hat hpost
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
  refine ⟨rehash_eff he hA hm hrt1 hb (fun a h => h.elim id fun ⟨_, h, _⟩ => by rw [hold] at h; exact nomatch h) hpost,
    (fun _ h => nomatch h), fresh2_none (by decide), (fun _ h => nomatch h),
    align_ok he (env_r0 (more := []) rfl hbg') (env_base (more := []) rfl hbg' (by decide))
      (env_base (more := []) rfl hbg' (by decide)) (env_base (more := []) rfl hbg' (by decide)),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    ⟨hdf2, e22, e23, e24⟩, hpos, t, σ', g35, g36, g37, ?_, by rw [seedsUpTo_zero]; exact hrep, Nat.zero_le _, hadd, h3,
    by rw [g34]; exact hrt2⟩
  rw [g34]
  exact ⟨hat.align, hat.ctrlBytes, hat.elems⟩

/-- **No arguments**: the empty table is the result. -/
theorem entry_empty (he : Entry c) (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st)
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

/-- **The count too large**: `capacity_overflow`. -/
theorem entry_over (he : Entry c) (hp : Placed code k) (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st)
    {st' : MachineState} (hm : Match (entry.envAt k g st.data) wEnt.S2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 14)) : Goal k c 0 g st' := by
  obtain ⟨-, -, -, -, -, -, -, -, hsp2⟩ := ok_ent
  have h0 : (entry.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) := region0 (more := []) rfl hA
  have hnw := he.frame_clean.1
  unfold NoWrap at hnw
  have hr := rsp_of (more := []) rfl hA hm hsp2
  have hb8 : (c.base + BitVec.ofNat 64 8).toNat = c.base.toNat + 8 :=
    toNat_add_ofNat _ 8 (by simp only [frameSize] at hnw; omega)
  refine (stop14 hp hpc (by rw [hr, hb8]; omega) fun i hi => ?_).mono fun _ h => .inl (.inr h)
  rw [hr, show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by simp only [frameSize]; omega))

/-- **The entry's step.** -/
theorem entry_step (he : Entry c) (hp : Placed code k) (hre : SeedsRehashSpec c.rt c.S)
    (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) g st) : Goal k c 0 g st := by
  have hz := ent_zero he hA
  refine At2.walk hp hA wEnt ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · refine entry_call he hre hA hm hpc (Nat.pos_of_ne_zero ?_)
    have h1 : (!decide (c.nArgs = 0)) = true := hz.symm.trans hc.1
    rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h1
  · refine entry_empty he hA hm hpc ?_
    have h1 : (!decide (c.nArgs = 0)) = false := hz.symm.trans hc.1
    rwa [Bool.not_eq_false', decide_eq_true_iff] at h1
  · exact entry_over he hp hA hm hpc

end

end ProverX64V3Clmul.Execute.SegRun.Args
