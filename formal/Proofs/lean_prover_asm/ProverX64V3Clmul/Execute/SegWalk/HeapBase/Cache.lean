module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Index

/-!
# `heap_base::<Segment>` (x86-64): the segment's cache's probe

From `.LBB538_30` (`150`), the key `p` not in the shared index, RCX `Fold`'s multiplier: no items
go to `GPow::find` (`193`, `find_tail`); else `GLog.table_probe` over the groups (`164`), a group's
matching bytes (`171`) and the lowest's bucket (`178`), in the environments `cacheE` (the probe's
regions from `3`). The key in the cache returns `Ok` or `NotAGPower` (`heapBase_cache`); a miss
goes to `GPow::find` (`cache_find`).

- `OnesX`, `CacheI`: XMM1 all ones; the probe's invariant, kept by its quiet leaves (`keepX`);
- `Body0.cacheWords`: the cache's control bytes, mask and item count in the segment;
- `Body0.emptyOff`, `Body0.cacheGrpOff`, `Body0.cacheBktOff`: a static empty group, a group and a
  full bucket as further regions;
- `cacheAt_none_of_empty`: a cache without items has no exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverAsm.Runtime.HashTable (RawTable h2)
open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL onesL byteV_grpL)
open ProverX64V3Clmul.Pool.Fixups (vbyte)
open LeanVM.Parameters
open ProverAsm.Model.Execute (inK maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)

@[expose] public section

/-- **The cache's probe's environments** at `m`: its regions `ex` from `3`, all read-only. -/
abbrev cacheE (c : Ctx) (m : MachineData) (ex : List (BitVec 64 × Nat)) : Env :=
  henv c.F c.sa c.out m ex (exRo ex.length)

/-- XMM1 all ones (its low two lanes, the rest zero). -/
def OnesX [Host] (m : MachineData) : Prop := ∀ env, VecOk env onesL (m.zmms.get512 .mm1)

/-- **In the cache's probe**: a body state of `observe`'s machine in the tables `h1`, R13 the
key's lane, RDI the `GPow`, XMM1 all ones. -/
structure CacheI [Host] (c : Ctx) (p : K) (σ1 : RtState) (h1 : SegHdrs)
    (tb1 : Option GPowHdr) (m : MachineData) : Prop where
  body : Body c σ1 h1 (obsS c.s c.cell) tb1 m
  r13 : reg m .r13 = p.lane.toBitVec
  rdi : reg m .rdi = c.ga
  ones : OnesX m

end

public section

section
variable [Host]

/-- `onesL`'s lanes are literals: the same in every environment. -/
theorem onesL_eval (env env' : Env) (j : Nat) :
    (vlaneAt onesL j).eval env = (vlaneAt onesL j).eval env' := by
  rcases j with _ | _ | j <;> rfl

theorem OnesX.of {env : Env} {m : MachineData} (h : VecOk env onesL (m.zmms.get512 .mm1)) :
    OnesX m := fun env' j hj ↦ (h j hj).trans (onesL_eval env env' j)

/-- **XMM1 all ones** may be added to a body state's state at the walk's start. -/
theorem _root_.NativeRustcX64.Sym.Match.onesX {F sa out : BitVec 64} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {m : MachineData}
    (hm : Match (henv F sa out m rs ro vars ret) S m) (ho : OnesX m) :
    Match (henv F sa out m rs ro vars ret) (onesX S) m :=
  ((((hm.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
    (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)).withVReg .mm1 (ho _)

end

/-- **A cache without items** has no exponent. -/
theorem cacheAt_none_of_empty {d : DataMem} {a : BitVec 64} {cx : CacheHdr} {cache : K → Option Nat}
    (hca : CacheAt d a cx cache) (h0 : cx.t.items = 0) (x : K) : cache x = none := by
  obtain ⟨mp, hr, hmp⟩ := hca.2
  rcases hv : mp x.lane with _ | v
  · have := hmp x.lane
    rw [hv] at this
    exact this.symm
  · obtain ⟨n, hn, j, hj, hf, -, -⟩ := hr.reach _ _ hv
    have hc := hr.items
    rw [h0, RawTable.count] at hc
    have hmem : (cx.t.probeAt (foldHash64 x.lane) n + j) &&& cx.t.mask ∈
        (List.range (cx.t.mask + 1)).filter fun i ↦ decide (cx.t.Full i) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le Nat.and_le_right),
        decide_eq_true hf⟩
    rw [List.eq_nil_of_length_eq_zero hc.symm] at hmem
    cases hmem

variable [Host] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

omit [Host] in
theorem keepX_iff {S : SState} : keepX S = true ↔ keepC S = true ∧ S.vreg .mm1 = some onesL := by
  simp only [keepX, Bool.and_eq_true, beq_iff_eq]

/-- **A quiet leaf of the cache's probe keeps `CacheI`.** -/
theorem CacheI.keep (P : c.Pre) {p : K} {m' : MachineData} (A : CacheI c p σ1 h1 tb1 m)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {rt0 : BitVec 64} {S : SState}
    (hwf : (henv c.F c.sa c.out m rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out m rs ro (fun _ ↦ 0) rt0) S m') (h : keepX S = true) :
    CacheI c p σ1 h1 tb1 m' := by
  obtain ⟨hc, hx⟩ := keepX_iff.1 h
  obtain ⟨hq, h12, hdi, h13⟩ := keepC_iff.1 hc
  exact ⟨A.body.quiet P hwf hm hq (henv_reg_ptr hm henv_base1 h12), (hm.regs _ _ h13).trans A.r13,
    (hm.regs _ _ hdi).trans A.rdi, OnesX.of (hm.vregs _ _ hx)⟩

/-- **The cache's words** in the segment: its control bytes' pointer (`192`), its mask (`200`),
its item count (`216`). -/
theorem Body0.cacheWords (B : Body0 c σ1 h1 s1 tb1 m) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {rt0 : BitVec 64} :
    let env := henv c.F c.sa c.out m rs ro (fun _ ↦ 0) rt0
    env.load 1 192 8 = h1.cx.ctrl ∧ env.load 1 200 8 = BitVec.ofNat 64 h1.cx.t.mask ∧
      env.load 1 216 8 = BitVec.ofNat 64 h1.cx.t.items := by
  intro env
  have hca := B.on.held.full.cache
  have e200 : c.sa + 192#64 + 8#64 = c.sa + BitVec.ofNat 64 200 := by rw [BitVec.add_assoc]; rfl
  have e216 : c.sa + 192#64 + 24#64 = c.sa + BitVec.ofNat 64 216 := by rw [BitVec.add_assoc]; rfl
  have h200 := hca.1.mask
  have h216 := hca.1.items
  rw [e200] at h200
  rw [e216] at h216
  refine ⟨?_, LoopEnv.load_of_wordAt henv_base1 h200, LoopEnv.load_of_wordAt henv_base1 h216⟩
  rw [LoopEnv.load_of_wordAt (o := 192) henv_base1 hca.1.ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A static empty group** of the tables: a further region at a body state. -/
theorem Body0.emptyOff (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 m) {e : BitVec 64}
    (he : e ∈ emptyCtrls h1) : Off c.E c.F c.sa c.out m.dmem e 16 := by
  obtain ⟨hnw, hmp, -, -, hap, -⟩ := B.on.held.empty e he
  have he0 := B.step.empty e he
  have hst := P.call.emptyStack e he0
  have hF := P.F_toNat
  have hW0 := P.W0_toNat
  have hT := P.T80'
  have hS80 : c.S = c.T + 80 := rfl
  refine ⟨hmp, hnw, ?_, apart_symm' (hap _ List.mem_cons_self), P.outEmpty e he0,
    fun _ hi ↦ P.acc.seg.empty e he0 _ _ (ProverAsm.Runtime.inRange_at _ hi)⟩
  show Apart c.F frameBytes e 16
  change Apart e 16 c.W0 (c.S + 8) at hst
  unfold Apart at *; unfold frameBytes; rw [hW0] at hst; rw [hF]; omega

/-- **The cache's group at `pos`**: a further region at a body state. -/
theorem Body0.cacheGrpOff (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 m) {pos : Nat}
    (hpos : pos ≤ h1.cx.t.mask) : Off c.E c.F c.sa c.out m.dmem (h1.cx.ctrl + BitVec.ofNat 64 pos) 16 := by
  by_cases hm : h1.cx.t.mask = 0
  · have hc : h1.cx.ctrl ∈ emptyCtrls h1 := by simp [emptyCtrls, hm]
    rw [show pos = 0 by omega, BitVec.add_zero]
    exact B.emptyOff P hc
  · have hb : (h1.cx.ctrl - BitVec.ofNat 64 (16 * (h1.cx.t.mask + 1)),
        16 * (h1.cx.t.mask + 1) + h1.cx.t.mask + 1 + 16) ∈ h1.blocks := by
      rw [blocks_cache]
      simp [cacheBlock, HashTable.block, hm, ctrlOff_of_dvd (show 16 % 16 = 0 from rfl)]
    have := B.off P (r := (h1.cx.ctrl - BitVec.ofNat 64 (16 * (h1.cx.t.mask + 1)),
        16 * (h1.cx.t.mask + 1) + h1.cx.t.mask + 1 + 16)) (by simp [segRegions, hb])
      (o := 16 * (h1.cx.t.mask + 1) + pos) (n := 16)
      (by show 16 * (h1.cx.t.mask + 1) + pos + 16 ≤
          16 * (h1.cx.t.mask + 1) + h1.cx.t.mask + 1 + 16; omega) (by decide) fun _ hq ↦ (B.blockE P hb hq).1
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this

/-- A full bucket's table has more than one bucket. -/
theorem Body0.cacheMask (B : Body0 c σ1 h1 s1 tb1 m) {Ib : Nat} (hI : Ib ≤ h1.cx.t.mask)
    (hf : h1.cx.t.Full Ib) : h1.cx.t.mask ≠ 0 := by
  obtain ⟨mp, hrep, -⟩ := B.on.held.full.cache.2
  intro h0
  have := (hrep.empty h0).2.2 0 (by decide)
  rw [show Ib = 0 by omega] at hf
  unfold RawTable.Full at hf
  rw [this] at hf
  exact absurd hf (by decide)

/-- **The cache's full bucket `Ib`**: a further region at a body state. -/
theorem Body0.cacheBktOff (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 m) {Ib : Nat}
    (hI : Ib ≤ h1.cx.t.mask) (hf : h1.cx.t.Full Ib) :
    Off c.E c.F c.sa c.out m.dmem (HashTable.bucketAt h1.cx.ctrl 16 Ib) 16 := by
  have hm := B.cacheMask hI hf
  have hb : (h1.cx.ctrl - BitVec.ofNat 64 (16 * (h1.cx.t.mask + 1)),
      16 * (h1.cx.t.mask + 1) + h1.cx.t.mask + 1 + 16) ∈ h1.blocks := by
    rw [blocks_cache]
    simp [cacheBlock, HashTable.block, hm, ctrlOff_of_dvd (show 16 % 16 = 0 from rfl)]
  have hbk : HashTable.bucketAt h1.cx.ctrl 16 Ib =
      h1.cx.ctrl - BitVec.ofNat 64 (16 * (h1.cx.t.mask + 1)) +
        BitVec.ofNat 64 (16 * (h1.cx.t.mask - Ib)) := by
    unfold HashTable.bucketAt
    rw [show 16 * (h1.cx.t.mask + 1) = 16 * (h1.cx.t.mask - Ib) + 16 * (Ib + 1) by
      rw [← Nat.mul_add]; congr 1; omega, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (16 * (h1.cx.t.mask - Ib)) = a
    generalize BitVec.ofNat 64 (16 * (Ib + 1)) = b
    bv_omega
  rw [hbk]
  exact B.off P (r := (h1.cx.ctrl - BitVec.ofNat 64 (16 * (h1.cx.t.mask + 1)),
      16 * (h1.cx.t.mask + 1) + h1.cx.t.mask + 1 + 16)) (by simp [segRegions, hb])
    (o := 16 * (h1.cx.t.mask - Ib)) (n := 16)
    (by show 16 * (h1.cx.t.mask - Ib) + 16 ≤ 16 * (h1.cx.t.mask + 1) + h1.cx.t.mask + 1 + 16
        omega) (by decide) fun _ hq ↦ (B.blockE P hb hq).1

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **The cache's probe's environments** (`GLog.CacheEnvs`) at the body states of `CacheI`. -/
theorem cache_envs (P : c.Pre) {p : K} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} :
    GLog.CacheEnvs c.E (cacheE c) (CacheI c p σ1 h1 tb1) .rax .rdx .rcx h1.cx grpS bitS bktS := by
  refine ⟨fun m I ↦ ?_, fun m pos I hpos hc hand ↦ ?_, fun m Ib I hI hf h9 ↦ ?_⟩
  · -- No region of its own.
    obtain ⟨hm, hwf⟩ := I.body.match_plain P 0
    exact ⟨[], henv_in0 (I.body.base P), hwf, hm.onesX I.ones⟩
  · -- A group.
    have B := I.body
    set env := cacheE c m [(h1.cx.ctrl + BitVec.ofNat 64 pos, 16)] with henvDef
    have hb3 : env.base 3 = h1.cx.ctrl + BitVec.ofNat 64 pos := henv_base (r := 0) rfl
    refine ⟨[(h1.cx.ctrl + BitVec.ofNat 64 pos, 16)], henv_in1 (B.base P) (B.cacheGrpOff P hpos), wf1 (B.base P) (B.cacheGrpOff P hpos),
      (match_body (ro := [3]) (sizes := [16]) (k := [])
        (al := [(mkAdd64 (.reg .rcx) (.bin .and .W64 (.reg .rax) (.reg .rdx)), 3, 0)])
        (by simp [RegionsOk]) trivial (B.rspF P) B.sa B.out ⟨?_, trivial⟩).onesX I.ones,
      fun j hj ↦ ?_⟩
    · show (mkAdd64 (.reg .rcx) (.bin .and .W64 (.reg .rax) (.reg .rdx))).eval env =
        env.base 3 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show reg m .rcx + BinOp.apply .and .W64 (reg m .rax) (reg m .rdx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hc, hand]
    · rw [byteV_grpL 3 hj, hb3, show env.mem0 = m.dmem from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, B.on.held.full.cache.1.ctrlBytes (pos + j)
          (by show pos + j < h1.cx.t.mask + 16; omega)]
      rfl
  · -- A full bucket.
    have B := I.body
    set env := cacheE c m [(HashTable.bucketAt h1.cx.ctrl 16 Ib, 16)] with henvDef
    have hb3 : env.base 3 = HashTable.bucketAt h1.cx.ctrl 16 Ib := henv_base (r := 0) rfl
    obtain ⟨hkw, hvw⟩ := GLog.enc64_words (B.on.held.full.cache.1.elems Ib hI hf)
    refine ⟨[(HashTable.bucketAt h1.cx.ctrl 16 Ib, 16)], henv_in1 (B.base P) (B.cacheBktOff P hI hf), wf1 (B.base P) (B.cacheBktOff P hI hf),
      (match_body (ro := [3]) (sizes := [16]) (k := []) (al := [(.reg .r9, 3, 16)])
        (by simp [RegionsOk]) trivial (B.rspF P) B.sa B.out ⟨?_, trivial⟩).onesX I.ones, ?_, ?_⟩
    · show reg m .r9 = env.base 3 + BitVec.ofInt 64 16
      rw [h9, hb3]
      unfold HashTable.bucketAt
      rw [show 16 * (Ib + 1) = 16 * Ib + 16 by omega, BitVec.ofNat_add,
        show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
      generalize BitVec.ofNat 64 (16 * Ib) = a
      bv_omega
    · rw [LoopEnv.load_of_wordAt (o := 0) hb3 (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hkw)]
      show BitVec.ofNat 64 (h1.cx.t.key Ib).toBitVec.toNat = _
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact LoopEnv.load_of_wordAt (o := 8) hb3 hvw

/-- **The cache's probe and `GPow::find`**, from `150`: `IdxI`, the key `p` not in the shared
index. -/
theorem cache_find (hp : Placed code k) (P : c.Pre) (hF : FindE c.E c.rt c.T) (hI : CacheInsertE c.E c.rt c.T) {p : K} {st : MachineState}
    (A : IdxI c p st.data) (hlook : SharedGPowTable.lookup (obsS c.s c.cell).mem.g p = none)
    (hpc : st.pc = Host.addrOf (k + 150)) : Eventually c.E.tr (Goal c) st := by
  obtain ⟨⟨⟨σ1, h1, tb1, B⟩, hk, h13, hdi⟩, hrcx⟩ := A
  set s1 := obsS c.s c.cell with hs1
  have hca := B.on.held.full.cache
  set env0 := henv c.F c.sa c.out st.data [] [] (fun _ ↦ 0) 0 with henv0
  have hwf0 : env0.WFRo := (B.match_plain P 0).2
  have hm0 : Match env0 cacheS st.data :=
    match_body (sizes := []) (k := [(.rcx, .lit 11400714819323198485)]) trivial ⟨hrcx, trivial⟩
      (B.rspF P) B.sa B.out trivial
  obtain ⟨w192, w200, w216⟩ := B.cacheWords (rs := []) (ro := []) (rt0 := 0)
  obtain ⟨kc0, kc1, rax1, rcx1, rdx1, rsi1, x01, x11⟩ := wCache_leaf
  have hy : (Sym.reg .r13).eval env0 = p.lane.toBitVec := h13
  refine walk_in P.acc.ok hp wCache_run hwf0 (henv_in0 (B.base P)) ⟨trivial, trivial, trivial⟩ hpc hm0
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- No items: `GPow::find`.
    have hc' : noItems.eval env0 = true := hc.1
    have hlt := LoopEnv.lt_of_wordAt hca.1.items
    rw [show noItems.eval env0 = CmpOp.apply .eq .W64 (env0.load 1 216 8) (BitVec.ofNat 64 0)
      from rfl, w216, LoopEnv.eq_eval (lt_of_lt_of_eq hlt (by norm_num)) (by decide)] at hc'
    obtain ⟨hq, h12, hdi', h13'⟩ := keepC_iff.1 kc0
    exact find_tail hp P hF hI
      ⟨⟨σ1, h1, tb1, B.quiet P hwf0 hm1 hq (henv_reg_ptr hm1 henv_base1 h12)⟩, hk,
        (hm1.regs _ _ h13').trans h13, (hm1.regs _ _ hdi').trans hdi, hlook,
        cacheAt_none_of_empty hca (of_decide_eq_true hc') p⟩ hpc1
  -- The probe.
  obtain ⟨hq, h12, hdi', h13'⟩ := keepC_iff.1 kc1
  have B1 := B.quiet P hwf0 hm1 hq (henv_reg_ptr hm1 henv_base1 h12)
  have I1 : CacheI c p σ1 h1 tb1 st1.data :=
    ⟨B1, (hm1.regs _ _ h13').trans h13, (hm1.regs _ _ hdi').trans hdi, OnesX.of (hm1.vregs _ _ x11)⟩
  have hca1 := B1.on.held.full.cache
  obtain ⟨kall, okS0, w1S0, okS1, w1S1, w2S1⟩ := cache_leaf
  have kX : ∀ {S : SState}, keepX S = true → GLog.KeepsE (cacheE c) (CacheI c p σ1 h1 tb1) S :=
    fun h _ _ _ hI hwf hm ↦ hI.keep P hwf hm h
  refine GLog.table_probe hp P.acc.ok hca1 ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ (cache_envs P)
    cache_walks (kX (kall _ (by simp))) (kX (kall _ (by simp))) (kX (kall _ (by simp)))
    (kX (kall _ (by simp))) (kX (kall _ (by simp))) (kX (kall _ (by simp))) (kX (kall _ (by simp)))
    (x := p) (fun m _ hI ↦ hI.r13) hpc1 I1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hm1.regs _ _ rax1).trans (GLog.eval_hashOf hy)
  · exact hm1.regs _ _ rsi1
  · exact (hm1.regs _ _ rdx1).trans w200
  · exact (hm1.regs _ _ rcx1).trans w192
  · exact GLog.h2_bytes hy (hm1.vregs _ _ x01)
  · -- A miss: `GPow::find`.
    intro st' hpc' I' hc
    exact find_tail hp P hF hI ⟨⟨σ1, h1, tb1, I'.body⟩, hk, I'.r13, I'.rdi, hlook, hc⟩ hpc'
  · -- The key's bucket: its exponent.
    intro lf hlf m ex st' e hIm hwf hH he he32 hc
    obtain ⟨hm', hc', hpc'⟩ := hH
    have hbig : (bigE 3).eval (cacheE c m ex) = !decide (e < maxCells) := by
      show ((!CmpOp.apply .ult .W32 ((cacheE c m ex).load 3 8 4) (BitVec.ofNat 64 268435455)) &&
        !CmpOp.apply .eq .W32 ((cacheE c m ex).load 3 8 4) (BitVec.ofNat 64 268435455)) = _
      rw [he, ult32_ofNat he32 (by decide), eq32_ofNat he32 (by decide)]
      by_cases h : e < 268435456 <;> simp [maxCells, h] <;> omega
    simp only [bktHits, List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · -- `NotAGPower`.
      have hs : (bigE 3).eval (cacheE c m ex) = true := hc'.1
      rw [hbig, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      have ht := tag_written hm' henv_out (by decide) w1S0
      obtain ⟨g1, g2, g3⟩ := hIm.body.ret P hwf hm' hpc' okS0 (ret := fun _ m' ↦
        ∃ t, WordAt m'.dmem c.out 4 t ∧ (t = 2 ∨ t = 3)) fun _ ↦ ⟨3, ht, .inr rfl⟩
      refine .done _ (.inl ⟨g1, g2, ?_⟩)
      rw [heapBase_cache hk hlook hc]
      simp only [hs, ↓reduceIte]
      exact ⟨_, (observe_rows c.s c.cell).1, (observe_rows c.s c.cell).2.2, g3⟩
    · -- `Ok e`.
      have hs : (bigE 3).eval (cacheE c m ex) = false := hc'.1
      rw [hbig, Bool.not_eq_false', decide_eq_true_eq] at hs
      have ht := tag_written hm' henv_out (by decide) w1S1
      have hw2 := hm'.wordAt_written (o := 4) (n := 4) henv_out (by decide) w2S1
        (by rw [show (Sym.load 3 8 4).eval (cacheE c m ex) = _ from he, BitVec.toNat_ofNat]; omega)
      rw [show (Sym.load 3 8 4).eval (cacheE c m ex) = _ from he, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hw2
      obtain ⟨g1, g2, g3⟩ := hIm.body.ret P hwf hm' hpc' okS1 (ret := fun _ m' ↦
        WordAt m'.dmem c.out 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (c.out + 4#64) 4 e) fun _ ↦ ⟨ht, hw2⟩
      refine .done _ (.inl ⟨g1, g2, ?_⟩)
      rw [heapBase_cache hk hlook hc]
      simp only [hs, ↓reduceIte]
      exact g3

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
