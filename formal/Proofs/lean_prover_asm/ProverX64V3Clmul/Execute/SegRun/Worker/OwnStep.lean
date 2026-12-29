module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ArgsStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainModel
public import ProverX64V3Clmul.Execute.SegRun.WordPair
public import ProverX64V3Clmul.Execute.SegRun.Args.Table

/-!
# The segment worker (x86-64): `Prediction::own`'s call

The five edges to `Prediction::own(a, b)` (from `postArgs` with no seeds, from the end of each
`retain` loop at `bucketA`, `mirA`, `bucketB`, `mirB`) share one step, `own_call`: from the call
leaf, the seeds' table `retain`ed in memory and the own cells the segment's start's, the call
(`OwnSpec` with `S - ownFrame` bytes of stack, its precondition by `ownPre_of`) returns to
`postOwn` with `PpO`, or the run stops.

- `out_in`, `out_apart`, `out_bytes`, `out_lim`: the result's 16 bytes at frame 888;
- `ownPre_of`: `OwnPre` at the call;
- `PpO0`, `ppO_of`: `PpO` but the table's header, which `postOwn`'s words give.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt NotOwned InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (SeedTableAt cellTableBlock seedEntryAt)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

section
variable {T : Type} [Kraken.Labels] {c : Call T}

/-! ## The result's slot -/

omit [Kraken.Labels] in
/-- `Prediction::own`'s constant `LOW` among the worker's constants. -/
theorem low_mem : (ownLowLabel, [0, 0, 1, 0]) ∈ workerConsts := by
  simp [workerConsts]

section
variable (he : c.Entry)
include he

/-- **The result's slot** is on the worker's stack and in its frame. -/
theorem out_in {a : BitVec 64} (h : InRange c.outF 16 a) :
    scratch c.m0 (c.S + workerFrame) a ∧ InRange c.fr.base (workerFrame + 8) a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have h1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := h1
  have h2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := h3
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have hF : workerFrame = 2096 := rfl
  have e : c.outF.toNat = c.fr.base.toNat + 888 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at h
  refine ⟨?_, ?_⟩
  · unfold scratch
    rw [inRange_iff (by omega), h3']
    omega
  · rw [inRange_iff (by omega)]
    omega

/-- A range apart from the frame is apart from the result's slot. -/
theorem out_apart {a : BitVec 64} {n : Nat} (h : Apart c.fr.base (workerFrame + 8) a n) :
    Apart c.outF 16 a n := by
  obtain ⟨-, h2, -, h4⟩ := he.ok.rsp_toNat
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have hF : workerFrame = 2096 := rfl
  have e : c.outF.toNat = c.fr.base.toNat + 888 := toNat_add_ofNat _ _ (by omega)
  unfold Apart at h ⊢
  rw [e]
  omega

/-- Bytes off the worker's stack are off the result's slot. -/
theorem out_bytes {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ¬scratchRet c.m0 (c.S + workerFrame) (b + BitVec.ofNat 64 i)) :
    ∀ i < n, ¬InRange c.outF 16 (b + BitVec.ofNat 64 i) := fun i hi hr ↦
  h i hi (he.ok.frame_scratch (out_in he hr).2)

/-- **The result's slot is among the bytes `Prediction::own` may write** (`ownLim`). -/
theorem out_lim {env : Env} (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    {a : BitVec 64} (h : InRange c.outF 16 a) : InLim env ownLim a := by
  obtain ⟨-, h2, -, h4⟩ := he.ok.rsp_toNat
  have h2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have hF : workerFrame = 2096 := rfl
  have e : c.outF.toNat = c.fr.base.toNat + 888 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at h
  exact ⟨(0, 888, 904), List.mem_singleton_self _, c.fr.base, frameSize + 8, h0,
    by dsimp only; omega, by dsimp only; omega⟩

end

/-- The call's ghosts but the result's two words (104, 105) are the edge's. -/
theorem gOwn {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat} (h1 : j ≠ 104)
    (h2 : j ≠ 105) : gC σ [] ownRes env d j = gOf σ env j := by
  have hn : ownRes.find? (fun q ↦ q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    simp only [ownRes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp at he <;> omega
  simp only [gC, hn, List.find?_nil]
  rfl

omit [Kraken.Labels] in
/-- **Two `u32` at `a` and `a + 4`** are the word `pack32` of them. -/
theorem word_pack {d : DataMem} {a : BitVec 64} {u v : Nat} (hu : WordAt d a 4 u)
    (hv : WordAt d (a + 4#64) 4 v) : word d a = pack32 u v := by
  have hm : Mapped d a 8 := fun i hi ↦ by
    rcases Nat.lt_or_ge i 4 with h | h
    · exact hu.1 i h
    · have := hv.1 (i - 4) (by omega)
      rwa [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 (i - 4) =
        BitVec.ofNat 64 i by
          rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
          congr 1; omega] at this
  rw [ProverAsm.Witness.X64.Lanes.Call.word_eq hm, word_pair hu hv]
  rfl

end

/-- **A word of a cut** (frame offset `o`, ghost `j`) is in memory at the cut. -/
theorem cut_word {T : Type} [Host] {c : Call T} {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 frameSize c.Out H B P g st)
    (h0 : (B.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8)) {o j : Nat}
    (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ B.words) :
    WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (g j).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    have hi' : i < 8 := by simpa using hi
    have := hB.m.known _ hw i hi'
    rw [Env.base_eq h0, ← addr_add] at this
    simp only [List.getElem_map, List.getElem_range]
    exact this

/-- **The table's body survives a change of memory that keeps its block.** -/
theorem BodyAt.keep {d d' : DataMem} {ctrl : BitVec 64} {t : RawTable Nat Cell} {cf : Nat → UInt8}
    (h : BodyAt d ctrl t cf)
    (hnw : NoWrap (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2)
    (he : ∀ i < (cellTableBlock ctrl t.mask).2,
      d'.get? ((cellTableBlock ctrl t.mask).1 + BitVec.ofNat 64 i) =
        d.get? ((cellTableBlock ctrl t.mask).1 + BitVec.ofNat 64 i)) : BodyAt d' ctrl t cf where
  align := h.align
  ctrlBytes j hj := by
    have hw := Args.blk_ctrl hnw (j := j) (n := 1)
      (by simp only [ProverAsm.Runtime.HashTable.ctrlLen] at hj; omega) (by decide)
    rw [← h.ctrlBytes j hj]
    obtain ⟨i, hi, hie⟩ := inRange_addr (Args.within_inRange hnw hw (i := 0) (by decide))
    rw [BitVec.add_zero] at hie
    rw [hie]
    exact he i hi
  elems i hi hf := Args.seedEntryAt.of_agree (h.elems i hi hf) fun q hq ↦ by
    obtain ⟨j, hj, hje⟩ := inRange_addr (Args.within_inRange hnw (Args.blk_bucket hnw hi).1 hq)
    rw [hje]
    exact he j hj

/-! ## The precondition -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}
  (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
  {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d) (hbase : rspOf d = c.fr.base)
include he h hbase

/-- A region the worker reads is an `OwnArea` of the call. -/
theorem Mid.ownArea (hS : ownFrame ≤ c.S) {R : Region} (hR : R ∈ c.reads) :
    OwnArea (c.S - ownFrame) σ' d R.1 R.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.area he hbase hR
  refine ⟨h1, h2, ?_, h4⟩
  rw [Nat.sub_add_cancel hS]
  exact h3

/-- **`Prediction::own`'s precondition at its call** in segment `cc`. -/
theorem ownPre_of (h2 : cc < c.hi) (hS : ownFrame ≤ c.S) (hdf : d.df = false)
    (hrdi : reg d .rdi = c.outF) (hrsi : reg d .rsi = c.E.pr)
    (hrdx : (reg d .rdx).toNat = c.ka cc) (hrcx : (reg d .rcx).toNat = c.kb cc)
    (hn : c.nn < 2 ^ 60) :
    OwnPre c.rt (c.S - ownFrame) σ' c.p c.hc c.hd d := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := r4
  have hF : workerFrame = 2096 := rfl
  have e : c.outF.toNat = c.fr.base.toNat + 888 := toNat_add_ofNat _ _ (by omega)
  have hcc : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt h2 he.hi
  have hS' : c.S - ownFrame + ownFrame = c.S := Nat.sub_add_cancel hS
  have hlowR := Call.const_mem (c := c) low_mem
  refine ⟨by rw [hS']; exact he.ok.rtPre_call h.rt hbase h.kept.toRel, hdf, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, h.ownArea he hbase hS Call.hc_mem, h.ownArea he hbase hS Call.hd_mem,
    h.ownArea he hbase hS hlowR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hn⟩
  · -- align
    have := he.align
    rw [hbase, r4']
    omega
  · rw [hrsi]; exact h.predAt he h2
  · -- out
    intro i hi
    rw [hrdi, Call.outF, addr_add]
    exact h.kept _ (he.ok.frame_clean.2.1 _ (by show 888 + i < workerFrame + 8; omega))
  · rw [hrdi]
    unfold NoWrap
    rw [e]
    omega
  · -- outStack
    have hb : rspOf d - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame) :=
      hbase ▸ he.ok.base_sub
    rw [hS', hrdi, hb]
    unfold Apart
    rw [e, r3']
    omega
  · -- outOwn
    rintro p ⟨r, hr, hp⟩
    rw [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hp
    obtain ⟨i, hi, rfl⟩ := inRange_addr (out_in he hp).2
    exact Fr.not_own_clean h.rt.own he.ok.frame_clean hi
  · -- outGot
    intro l hl i hi hr
    rw [hrdi] at hr
    exact he.ok.2.2.2.2.2 l hl i hi (he.ok.frame_scratch (out_in he hr).2)
  · rw [hrsi]; exact h.ownArea he hbase hS Call.pr_mem
  · -- lowBytes
    intro i hi
    rw [h.read he h2 (.inl ⟨_, hlowR, inRange_of_lt _ hi⟩)]
    exact he.consts _ low_mem i hi
  · rw [hrdi, hrsi]
    exact out_apart he (he.read_frame Call.pr_mem (by simp [predBytes]))
  · rw [hrdi]
    exact out_bytes he fun i hi ↦ (he.rOk _ (.inl ⟨_, Call.hc_mem, inRange_of_lt _ hi⟩)).2.2
  · rw [hrdi]
    exact out_bytes he fun i hi ↦ (he.rOk _ (.inl ⟨_, Call.hd_mem, inRange_of_lt _ hi⟩)).2.2
  · rw [hrdi]
    exact out_apart he (he.read_frame hlowR (by simp))
  · rw [hrdx]
    exact he.two cc (by omega)
  · rw [hrcx]
    exact he.two (cc + 1) hcc

end

/-! ## `PpO` from the cut's words -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

/-- **`PpO` but the seeds' table's header**: the table's body in memory (`BodyAt`). -/
def PpO0 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0, InSeg c g cc (sb ++ cb) (c.x0 cc).1.1.cells d ∧ PredG c g ∧ SpillG c g ∧
    Curs c g cc cb d.dmem ∧ SeedsG g t0 sb ∧ t0.Rep foldHash (c.args0 cc) ∧
    t0.mask < 2 ^ 63 ∧
    BodyAt d.dmem (g 61) (t0.retain keepSeed) (t0.retain keepSeed).ctrl ∧
    g 102 = BitVec.ofNat 64 (t0.retain keepSeed).growth ∧
    g 103 = BitVec.ofNat 64 (t0.retain keepSeed).items ∧
    g 100 = c.hp.ptr ∧ g 101 = BitVec.ofNat 64 c.n ∧
    g 104 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32])) ∧
    g 105 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32]))

omit [Kraken.Labels] in
/-- `retain` keeps the mask. -/
theorem retain_mask_rep {t : RawTable Nat Cell} {m : Nat → Option Cell} (hr : t.Rep foldHash m)
    (p : Nat → Cell → Bool) : (t.retain p).mask = t.mask :=
  (RawTable.Rep.foldErase p t.fullList t m hr (List.nodup_range.filter _)
    fun _ hi ↦ of_mem_fullList hi).2.2.2

omit [Kraken.Labels] in
/-- A table's `growth_left` and `items` are at most its mask plus one. -/
theorem growth_items_le {t : RawTable Nat Cell} {m : Nat → Option Cell} (hr : t.Rep foldHash m) :
    t.growth ≤ t.mask + 1 ∧ t.items ≤ t.mask + 1 := by
  have h := hr.growth
  have : ProverAsm.Runtime.HashTable.capOf t.mask ≤ t.mask + 1 := by
    unfold ProverAsm.Runtime.HashTable.capOf; split <;> omega
  omega

end

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **`PpO` at `postOwn`**: the header from the cut's words. -/
theorem ppO_of {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 frameSize c.Out (heap c 25) postOwn (PpO0 c) g st) :
    At2 k c.m0 frameSize c.Out (heap c 25) postOwn (PpO c) g st := by
  obtain ⟨cc, cb, sb, t0, hin, hpg, hsp, hcurs, hs, hrep, hm64, hbody, h102, h103, h100, h101,
    h104, h105⟩ := hB.p
  have h0 := region0 (B := postOwn) rfl hB
  have hr := hrep.retain keepSeed
  have hmask := retain_mask_rep hrep keepSeed
  obtain ⟨hgr, hit⟩ := growth_items_le hr
  have e192 : c.seedsA = c.fr.base + BitVec.ofNat 64 192 := rfl
  have eo : ∀ o : Nat, c.seedsA + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (192 + o) :=
    fun o ↦ addr_add _ _ _
  have hv : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  refine { hB with p := ⟨cc, cb, sb, t0, hin, hpg, hsp, hcurs, hs, hrep, ⟨⟨?_, ?_, ?_, ?_,
    hbody.align, hbody.ctrlBytes, hbody.elems⟩, hr⟩, h102, h103, h100, h101, h104, h105⟩ }
  · rw [e192]
    exact cut_word hB h0 (o := 192) (j := 61) (by simp [postOwn])
  · have := cut_word hB h0 (o := 200) (j := 62) (by simp [postOwn])
    rwa [hs.mask, hv (by omega), ← hmask, ← eo 8] at this
  · have := cut_word hB h0 (o := 208) (j := 102) (by simp [postOwn])
    rwa [h102, hv (by omega), ← eo 16] at this
  · have := cut_word hB h0 (o := 216) (j := 103) (by simp [postOwn])
    rwa [h103, hv (by omega), ← eo 24] at this

end

/-! ## The call -/

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **`Prediction::own(a, b)`' call** from a leaf of `A` (one of `postArgs`, `bucketA`, `mirA`,
`bucketB`, `mirB`), the seeds' table `retain`ed and the own cells the segment's start's in memory
after the leaf: `postOwn` with `PpO`, or a stop. -/
theorem own_call (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : ownFrame ≤ c.S)
    (hown : OwnE (A := Arg) ρ c.rt (c.S - ownFrame)) {A : Cut2} {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st)
    (hrs : A.rs.take 16 = entryRs ++ envRs ++ [(32, 24)]) (hlab : A.labels = gotLs)
    (hdir : A.dirty = lim0) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segmentsNtB2_10Prediction3own" 285))
    (hok : callEdge A postOwn S [] ownRes ownLim = true) {gr it : Sym}
    (hσ : σCall postOwn S [] ownRes = σOwn gr it) (hargs : ownArgs S = true)
    {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell} {σ' : RtState}
    {bl : Nat → List Region} (hlo : c.lo ≤ cc) (hhi : cc < c.hi) (hg : Ghosts c g cc)
    (hdf : st1.data.df = false)
    (hmid : Mid c cc σ' bl (sb ++ cb) (c.x0 cc).1.1.cells st1.data) (hpg : PredG c g)
    (hsp : SpillG c g) (hcurs : Curs c g cc cb st1.data.dmem) (hs : SeedsG g t0 sb)
    (hrep : t0.Rep foldHash (c.args0 cc))
    (hbody : BodyAt st1.data.dmem (g 61) (t0.retain keepSeed) (t0.retain keepSeed).ctrl)
    (hgr : gr.eval (A.envAt k g st.data) = BitVec.ofNat 64 (t0.retain keepSeed).growth)
    (hit : it.eval (A.envAt k g st.data) = BitVec.ofNat 64 (t0.retain keepSeed).items)
    (hpages : VecHdrAt st.data.dmem c.E.pv c.hp c.n)
    (hwin : ∀ r b n, 16 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∃ q ∈ sb ++ cb, ∀ i < n, InRange q.1 q.2 (b + BitVec.ofNat 64 i))
    (hwinL : ∀ a, InLim (A.envAt k g st.data) (limOf A) a →
      InLim (A.envAt k g st.data) lim0 a ∨ c.fr.Heapish a) :
    Eventually ρ.tr (fun st2 ↦ (∃ g', At2 k c.m0 frameSize c.Out (heap c 25) postOwn
      (PpO c) g' st2 ∧ g' 26 = g 26) ∨ ρ.Stp st2) st1 := by
  set E := A.envAt k g st.data with hE
  have ht : ∀ n, n ≤ 16 → A.rs.take n = (entryRs ++ envRs ++ [(32, 24)]).take n := fun n hn ↦ by
    rw [← hrs, List.take_take, Nat.min_eq_left hn]
  have h0 := region0 (B := A) (by rw [ht 1 (by decide)]; rfl) hA
  have hbg : BaseG c g := base_of (by rw [ht 7 (by decide)]; rfl) hlab he hA
  have hrs15 : A.rs.take 15 = entryRs ++ envRs := by rw [ht 15 (by decide)]; rfl
  have h9 : E.regions[9]? = some (c.E.pr, 96) := by
    show (A.regions g)[9]? = _
    rw [seg_regions (B := A) hrs15 g (by decide), head0_get9, hg.pr]
  have h15 : E.regions[15]? = some (g 32, 24) := by
    show (A.regions g)[15]? = _
    rw [Cut.regions_get]
    have : A.rs[15]? = some (32, 24) := by
      rw [← List.getElem?_take_of_lt (j := 16) (by decide), hrs]; rfl
    rw [this]; rfl
  simp only [ownArgs, Bool.and_eq_true, beq_iff_eq] at hargs
  obtain ⟨⟨⟨⟨hrsp, hrdi0⟩, hrsi0⟩, hrdx0⟩, hrcx0⟩ := hargs
  have hok' := hok
  unfold callEdge at hok'
  rw [hσ, Bool.and_eq_true] at hok'
  obtain ⟨hok1, hcv⟩ := hok'
  have hcc : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt hhi he.hi
  have hlt8 : ∀ i, i < c.bs.length → c.bs.getD i 0 < 2 ^ 64 := fun i hi ↦ by
    have := wordAt_lt8 (he.bounds i hi)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  have hbase : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = c.outF := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi0,
      show (Sym.ptr 0 888 : Sym) = Sym.ptr 0 ((888 : Nat) : Int) from rfl, eval_ptr h0]
  have hrsi : reg st1.data .rsi = c.E.pr := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi0,
      show (Sym.ptr 9 0 : Sym) = Sym.ptr 9 ((0 : Nat) : Int) from rfl, eval_ptr h9]
    exact BitVec.add_zero _
  have hrdx : (reg st1.data .rdx).toNat = c.ka cc := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx0]
    show (g 30).toNat = _
    rw [hg.a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt8 cc (by omega))]
  have hrcx : (reg st1.data .rcx).toNat = c.kb cc := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hrcx0]
    show (g 31).toNat = _
    rw [hg.b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt8 (cc + 1) hcc)]
  have hpre := ownPre_of he hmid hbase hhi hS hdf hrdi hrsi hrdx hrcx hpg.nlt
  have hin : OwnIn ρ (c.S - ownFrame) σ' c.p c.hc c.hd st1.data := by
    have hF : ∀ a, InRange c.outF 16 a → scratchRet c.m0 (c.S + workerFrame) a := fun a h ↦ he.ok.frame_scratch (out_in he h).2
    refine ⟨by rw [Nat.sub_add_cancel hS]; exact hρ.onStk he hbase, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrdi]; exact fun d q hq ↦ hρ.ok.stk d q (hρ.stk q (hF q hq))
    · rw [hrsi]; exact fun d q hq ↦ hρ.reads d q ⟨_, Call.pr_mem, hq⟩
    · exact fun d q hq ↦ hρ.reads d q ⟨_, Call.hc_mem, hq⟩
    · exact fun d q hq ↦ hρ.reads d q ⟨_, Call.hd_mem, hq⟩
    · exact fun d q hq ↦ hρ.reads d q ⟨(addrOf ownLowLabel, 4), by
        simp only [Call.reads, workerReads, List.mem_append, List.mem_map]
        exact .inr ⟨(ownLowLabel, [0, 0, 1, 0]), by simp [workerConsts], rfl⟩, hq⟩
    · rw [Nat.sub_add_cancel hS, hrdi]
      exact hρ.thaw he hhi.le hmid.rt hmid.kept hmid.table hbase fun a h ↦
        ⟨fun hf ↦ (foot_facts he hhi.le hmid.rt hmid.kept hf).2.2 (hF a h), .inr (hF a h)⟩
  refine (At2.callSR (H' := heap c 25) (P' := PpO0 c) hA hm hpc
    (hown σ' c.p c.hc c.hd) ⟨hpre, hin⟩ rfl (σ := σOwn gr it) (res := []) (resM := ownRes) (p := 16)
    (lim := limOf A) (clim := ownLim) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) hok1 fun st2 hpost ↦ ?_).monoR fun st2 h ↦
      h.elim (fun h ↦ .inl ⟨_, ppO_of h, (gOwn (by decide) (by decide)).trans rfl⟩) .inr
  obtain ⟨σ'', hpost, hown', hlive, hwords, hdf2, hhO⟩ := hpost
  rw [Nat.sub_add_cancel hS, hrdi] at hpost
  have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid.rt.at'.1 hpost
  rw [hrdi, hrdx, hrcx] at hwords
  set g2 := gC (σOwn gr it) [] ownRes E st2.data with hg2
  have hkeep : ∀ j ∈ keepIdx, g2 j = g j := fun j hj ↦ by
    have hk : ∀ j ∈ keepIdx, j ≠ 104 ∧ j ≠ 105 := by decide
    exact (gOwn (hk j hj).1 (hk j hj).2).trans (gOf_keep (σ := σOwn gr it) rfl E j hj)
  have hid : ∀ j ∈ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111], g2 j = g j :=
    fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rfl
  have hg' : Ghosts c g2 cc := hg.keep hkeep
  have hGs : ∀ a, InRange c.outF 16 a → scratchRet c.m0 (c.S + workerFrame) a := fun a h ↦
    he.ok.frame_scratch (out_in he h).2
  have hG : ∀ a, InRange c.outF 16 a → c.fr.Heapish a ∨ scratch c.m0 (c.S + workerFrame) a :=
    fun a h ↦ .inr (out_in he h).1
  have hGf : ∀ a, InRange c.outF 16 a → ¬DoneFoot c cc bl a := fun a h hf ↦
    (foot_facts he hhi.le hmid.rt hmid.kept hf).2.2 (hGs a h)
  have hrt := Fr.RtNow.same_mem hmid.rt hmid.kept.toRel hpost hown' hlive hhO
  have hmid2 := hmid.call he hlo hhi hbase hG hGf hpost hk12 hrt hmid.xbFoot hmid.xbDisj
  have hsame : ∀ b ∈ sb ++ cb, ∀ i < b.2, st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb ↦
    Mid.block_same he hmid hbase hGs hpost hb
  -- the cursors
  have hcurs' : Curs c g2 cc cb st2.data.dmem := by
    rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
    · exact .inl ⟨hn0, (hid 41 (by simp)).trans h41, (hid 42 (by simp)).trans h42, rfl⟩
    · have hq : (g 41, c.blk) ∈ sb ++ [(g 42, c.blk), (g 41, c.blk)] := by simp
      refine .inr ⟨hpos, by rw [hid 41 (by simp)]; exact h41, by rw [hid 42 (by simp)]; exact h42,
        by rw [hid 41 (by simp), hid 42 (by simp)], ?_⟩
      rw [hid 41 (by simp)]
      exact hfil.keep fun i hi ↦ hsame _ hq i (by simp only [Call.blk]; omega)
  have hs' : SeedsG g2 t0 sb := ⟨(hid 62 (by simp)).trans hs.mask,
    (hid 63 (by simp)).trans hs.growth, (hid 64 (by simp)).trans hs.items,
    by rw [hid 61 (by simp)]; exact hs.blk⟩
  -- the table's body and mask
  have hmask := retain_mask_rep hrep keepSeed
  have hbm : t0.mask < 2 ^ 63 ∧ BodyAt st2.data.dmem (g 61) (t0.retain keepSeed)
      (t0.retain keepSeed).ctrl := by
    rcases hs.blk with ⟨hm0, hi0, hctrl, rfl⟩ | ⟨-, hsb⟩
    · have hnil := fullList_nil hrep hi0
      have hT : t0.retain keepSeed = t0 := retain_nil hnil _
      refine ⟨by omega, hbody.align, fun j hj ↦ ?_, fun i hi hf ↦ ?_⟩
      · rw [hT, hm0] at hj
        have hj' : j < 16 := by simpa [ProverAsm.Runtime.HashTable.ctrlLen] using hj
        have hR := (Or.inl ⟨_, Call.group_mem, inRange_of_lt _ hj'⟩ :
          WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n _)
        rw [hctrl, hmid2.read he hhi hR, ← hmid.read he hhi hR, ← hctrl]
        exact hbody.ctrlBytes j (by rw [hT, hm0]; exact hj)
      · rw [hT] at hi hf
        exact absurd (mem_fullList hi hf) (by rw [hnil]; simp)
    · have hb : cellTableBlock (g 61) t0.mask ∈ sb ++ cb := by rw [hsb]; simp
      have hnw := (hmid.rt.handed _ (List.mem_append_left _ hb)).2.1
      have := Args.blk_bounds hnw
      refine ⟨by omega, hbody.keep (by rw [hmask]; exact hnw) ?_⟩
      rw [hmask]
      exact hsame _ hb
  -- the ghosts
  have g102 : g2 102 = BitVec.ofNat 64 (t0.retain keepSeed).growth := hgr
  have g103 : g2 103 = BitVec.ofNat 64 (t0.retain keepSeed).items := hit
  have hpv : E.base 15 = c.E.pv := by rw [Env.base_eq h15, hg.pv]
  have g100 : g2 100 = c.hp.ptr := by
    show E.load 15 8 8 = _
    rw [load_of hpv hpages.2.1]; simp
  have g101 : g2 101 = BitVec.ofNat 64 c.n := by
    show E.load 15 16 8 = _
    exact load_of hpv hpages.2.2.1
  have hw0 : ∀ o j, (0, o, j) ∈ ownRes →
      g2 j = word st2.data.dmem (c.fr.base + BitVec.ofNat 64 o) := fun o j hq ↦ by
    simp only [ownRes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · show word _ (E.base 0 + _) = _
        rw [Env.base_eq h0]
  have eo : ∀ o : Nat, c.outF + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (888 + o) :=
    fun o ↦ addr_add _ _ _
  have g104 : g2 104 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32])) := by
    have h0' : WordAt st2.data.dmem c.outF 4
        ((own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32])) := by
      have := hwords 0 (by decide)
      rwa [show 4 * 0 = 0 from rfl, BitVec.add_zero] at this
    rw [hw0 888 104 (by simp [ownRes])]
    exact word_pack h0' (hwords 1 (by decide))
  have g105 : g2 105 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32])) := by
    rw [hw0 896 105 (by simp [ownRes]), show c.fr.base + BitVec.ofNat 64 896 =
      c.outF + BitVec.ofNat 64 8 from (eo 8).symm]
    exact word_pack (hwords 2 (by decide)) (by rw [BitVec.add_assoc]; exact hwords 3 (by decide))
  -- the regions of `A`, for the call's effect
  have hregs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      c.fr.Clean b n ∨ ∃ q ∈ (sb ++ cb) ++ doneBlocks bl c.lo cc, ∀ i < n,
        InRange q.1 q.2 (b + BitVec.ofNat 64 i) := fun r b n hr ↦ by
    rcases Nat.lt_or_ge r 15 with h15' | h15'
    · exact .inl (seg_clean he hbg hg hhi (b := b) (n := n) (by
        rw [← seg_regions (B := A) hrs15 g h15']; exact hr)).1
    rcases Nat.lt_or_ge r 16 with h16 | h16
    · have : r = 15 := by omega
      subst this
      rw [h15, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg.pv]
      exact .inl (he.read_clean Call.pv_mem)
    · obtain ⟨q, hq, hw⟩ := hwin r b n h16 hr
      exact .inr ⟨q, List.mem_append_left _ hq, hw⟩
  have hn64 : c.nn < 2 ^ 64 := Nat.lt_trans hpg.nlt (by decide)
  refine ⟨callEff_gift he hmid.rt hbase hmid.kept hpost hk12 (fun a h ↦ out_lim he h0 h) hregs
      (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
    ?_, fresh2_none (by decide), ?_, ?_, ?_, ?_⟩
  · intro q hq; cases hq
  · intro q hq
    exact aliases_preArgs hg' rfl (by
      show (postOwn.regions g2)[15]? = _
      rw [Cut.regions_get]; rfl) (fun _ ↦ rfl) q hq
  · intro q hq
    simp only [postOwn, List.mem_singleton] at hq
    subst hq
    show (g2 39).toNat < _
    rw [hid 39 (by simp), hpg.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    exact hpg.nlt
  · intro a h
    rcases h with h | h
    · rw [inLim_append, inLim_append] at h
      rcases h with (h | h) | h
      · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv (inLim_append.mpr (.inl h)))
      · rcases hwinL a h with h | h
        · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv (inLim_append.mpr (.inl (hdir ▸ h))))
        · exact .inr (.inl (.inl h))
      · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv (inLim_append.mpr (.inr h)))
    · exact .inr (.inl h)
  · exact ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg', hdf2, σ'', bl, hmid2⟩,
      ⟨(hid 39 (by simp)).trans hpg.n, hpg.nlt, (hid 108 (by simp)).trans hpg.nf,
        (hid 109 (by simp)).trans hpg.dnf, (hid 110 (by simp)).trans hpg.fp,
        (hid 111 (by simp)).trans hpg.stride⟩,
      ⟨(hid 106 (by simp)).trans hsp.fp, (hid 107 (by simp)).trans hsp.stride⟩,
      hcurs', hs', hrep, hbm.1, by rw [hid 61 (by simp)]; exact hbm.2, g102, g103, g100, g101,
      g104, g105⟩

end

end ProverX64V3Clmul.Execute.SegRun.Worker
