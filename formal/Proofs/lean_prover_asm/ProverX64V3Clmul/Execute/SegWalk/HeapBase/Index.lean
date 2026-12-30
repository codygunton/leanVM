module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Tail
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Entry
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Obs

/-!
# `heap_base::<Segment>` (x86-64): the shared index's probe

From `.LBB538_23` (`114`), the word in `K` (`p`, its lane in R13): the `GPow`'s index read
(`wKey`), then `GLog.index_probe` over the tag test (`131`) and the slots (`139`), in the
environments `idxE` (the `GPow` region `3`, the probe's own regions from `4`). The key in the
index returns `Ok` or `NotAGPower` (`heapBase_lookup`); a miss goes on to the cache (`150`) with
RCX `Fold`'s multiplier (`key_probe`).

- `exRo`, `henv_wfRo`: environments whose further regions are all read-only;
- `AtKey`: a body state of `observe`'s machine, the word in `K`, R13 its lane, RDI the `GPow`;
  `AtKey.keep`: a quiet leaf (`keepC`) keeps it;
- `idx_words`: the index's words in the `GPow`'s region.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf)
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf)
open LeanVM.Parameters
open ProverAsm.Model.Execute (inK maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)

@[expose] public section

/-- The read-only regions of an environment with `n` further regions: all of them. -/
def exRo (n : Nat) : List Nat := (List.range n).map (3 + ·)

/-- **The index's probe's environments** at `m`: the `GPow` region `3`, the probe's regions `ex`
from `4`, all read-only. -/
abbrev idxE (c : Ctx) (m : MachineData) (ex : List (BitVec 64 × Nat)) : Env :=
  henv c.F c.sa c.out m ((c.ga, gpowBytes) :: ex) (exRo (ex.length + 1))

/-- **At the probes**: a body state of `observe`'s machine, the word in `K` (`p`), its lane in
R13, RDI the `GPow`. -/
structure AtKey [Host] (c : Ctx) (p : K) (m : MachineData) : Prop where
  body : ∃ σ1 h1 tb1, Body c σ1 h1 (obsS c.s c.cell) tb1 m
  k : inK (obsW c.s c.cell) = .ok p
  r13 : reg m .r13 = p.lane.toBitVec
  rdi : reg m .rdi = c.ga

/-- `Fold`'s multiplier, `0x9E3779B97F4A7C15`. -/
abbrev foldMul : BitVec 64 := BitVec.ofNat 64 11400714819323198485

/-- **In the index's probe**: `AtKey`, RCX `Fold`'s multiplier. -/
def IdxI [Host] (c : Ctx) (p : K) (m : MachineData) : Prop :=
  AtKey c p m ∧ reg m .rcx = foldMul

end

public section

theorem exRo_mem {n i : Nat} (h : i < n) : i + 3 ∈ exRo n :=
  List.mem_map.2 ⟨i, List.mem_range.2 h, by omega⟩

/-- **An environment whose further regions are all read-only** is well formed when each is `Off`. -/
theorem henv_wfRo {E : RunCfg} {F sa out : BitVec 64} {m : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa out m.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa out m.dmem e.1 e.2) :
    (henv F sa out m rs (exRo rs.length) vars ret).WFRo :=
  henv_wf hb hrs fun _ hi hw ↦ absurd (exRo_mem hi) hw

/-- `henv_in` when the further regions are all read-only. -/
theorem henv_inRo {E : RunCfg} {F sa out : BitVec 64} {m : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa out m.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa out m.dmem e.1 e.2) :
    Callee.OIn E (henv F sa out m rs (exRo rs.length) vars ret) :=
  henv_in hb hrs fun _ hi hw ↦ absurd (exRo_mem hi) hw

variable [Host] {c : Ctx}

omit [Host] in
theorem keepC_iff {S : SState} : keepC S = true ↔ quietOk S = true ∧
    S.reg .r12 = some (.ptr 1 0) ∧ S.reg .rdi = some (.reg .rdi) ∧ S.reg .r13 = some (.reg .r13) := by
  simp only [keepC, Bool.and_eq_true, beq_iff_eq, and_assoc]

omit [Host] in
theorem keepK_iff {S : SState} : keepK S = true ↔ keepC S = true ∧ S.reg .rcx = some (.reg .rcx) := by
  simp only [keepK, Bool.and_eq_true, beq_iff_eq]

/-- **A quiet leaf keeps `AtKey`.** -/
theorem AtKey.keep (P : c.Pre) {p : K} {m m' : MachineData} (A : AtKey c p m)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {rt0 : BitVec 64} {S : SState}
    (hwf : (henv c.F c.sa c.out m rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out m rs ro (fun _ ↦ 0) rt0) S m') (h : keepC S = true) :
    AtKey c p m' := by
  obtain ⟨hq, h12, hdi, h13⟩ := keepC_iff.1 h
  obtain ⟨σ1, h1, tb1, B⟩ := A.body
  exact ⟨⟨σ1, h1, tb1, B.quiet P hwf hm hq (henv_reg_ptr hm henv_base1 h12)⟩, A.k,
    (hm.regs _ _ h13).trans A.r13, (hm.regs _ _ hdi).trans A.rdi⟩

/-- **The index's words** in the `GPow`'s region (the first further one): the slots' pointer
(`32`), the slot count (`40`), the tags' pointer (`56`) and length (`64`). -/
theorem idx_words {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr}
    {m : MachineData} (B : Body0 c σ1 h1 s1 tb1 m) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {nb : Nat} (h0 : rs[0]? = some (c.ga, nb)) :
    let env := henv c.F c.sa c.out m rs ro (fun _ ↦ 0) 0
    env.load 3 32 8 = c.gh.index.slots ∧
      env.load 3 40 8 = BitVec.ofNat 64 (idxOf c.gh s1.mem.g).n ∧
      env.load 3 56 8 = c.gh.index.tags ∧
      env.load 3 64 8 = BitVec.ofNat 64 (idxOf c.gh s1.mem.g).n := by
  intro env
  have hb : env.base 3 = c.ga := henv_base (r := 0) h0
  have hi := B.on.held.idx
  have h32 := hi.1.2.1
  have h40 := hi.1.2.2.1
  have h56 := hi.2.1.2.1
  have h64 := hi.2.1.2.2.1
  rw [GLog.ga_idx] at h32 h40
  rw [GLog.ga_idx, GLog.ga_idx] at h56 h64
  refine ⟨?_, LoopEnv.load_of_wordAt hb h40, ?_, LoopEnv.load_of_wordAt hb h64⟩
  · rw [LoopEnv.load_of_wordAt hb h32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [LoopEnv.load_of_wordAt hb h56, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The `GPow`'s region of a body state's machine. -/
theorem Body0.gpowOff (P : c.Pre) {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} {m : MachineData} (B : Body0 c σ1 h1 s1 tb1 m) :
    Off c.E c.F c.sa c.out m.dmem c.ga gpowBytes := by
  have := B.off P (r := (c.ga, gpowBytes)) (by simp [segRegions]) (o := 0) (n := gpowBytes)
    (by simp) (by decide) (P.acc.seg.ga _)
  rwa [BitVec.add_zero] at this

/-- A block of the `GPow`'s, `n` bytes at `o`: a further region at a body state. -/
theorem Body0.gblockOff (P : c.Pre) {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} {m : MachineData} (B : Body0 c σ1 h1 s1 tb1 m) {b : Region}
    (hb : b ∈ c.gh.blocks s1.mem.g) {o n : Nat} (hle : o + n ≤ b.2) (hn : 0 < n) :
    Off c.E c.F c.sa c.out m.dmem (b.1 + BitVec.ofNat 64 o) n :=
  B.off P (by simp [segRegions, hb]) hle hn fun q hq ↦ P.acc.seg.gblocks _ q ⟨b, B.step.g ▸ hb, hq⟩

/-- The `GPow`'s address, the segment's word at `184`, in a body state's environment. -/
theorem Body0.load184 {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr}
    {m : MachineData} (B : Body0 c σ1 h1 s1 tb1 m) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {rt0 : BitVec 64} : (henv c.F c.sa c.out m rs ro (fun _ ↦ 0) rt0).load 1 184 8 = c.ga := by
  rw [LoopEnv.load_of_wordAt (o := 184) henv_base1 B.on.held.full.g, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **The shared index's probe**, from `114`: a body state of `observe`'s machine, the word in
`K` (`p`, its lane in R13). The key in the index returns; a miss reaches the cache (`150`) at
`AtKey`, RCX `Fold`'s multiplier, `p` not in the index (`miss`). -/
theorem key_probe (hp : Placed code k) (P : c.Pre) {p : K} {st : MachineState}
    {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (B : Body c σ1 h1 (obsS c.s c.cell) tb1 st.data) (hk : inK (obsW c.s c.cell) = .ok p)
    (h13 : reg st.data .r13 = p.lane.toBitVec) (hpc : st.pc = Host.addrOf (k + 114))
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 150) → IdxI c p st'.data →
      SharedGPowTable.lookup (obsS c.s c.cell).mem.g p = none →
      Eventually c.E.tr (Goal c) st') :
    Eventually c.E.tr (Goal c) st := by
  set s1 := obsS c.s c.cell with hs1
  set co := idxOf c.gh s1.mem.g with hcoDef
  have hco : co.At st.data.dmem := B.on.held.co
  have hkp : kOf p.lane.toBitVec = p := k_eta p
  -- The `GPow`'s index read.
  set env0 := henv c.F c.sa c.out st.data [(c.ga, gpowBytes)] [3] (fun _ ↦ 0) 0 with henv0
  have hb3 : env0.base 3 = c.ga := henv_base (r := 0) rfl
  have hwf0 : env0.WFRo := wf1 (B.base P) (B.gpowOff P)
  have hm0 : Match env0 gpowS st.data := by
    refine match_body (sizes := [gpowBytes]) (k := []) (by simp [RegionsOk]) trivial (B.rspF P)
      B.sa B.out ⟨?_, trivial⟩
    show env0.load 1 184 8 = env0.base 3 + BitVec.ofInt 64 0
    rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact B.load184
  obtain ⟨-, -, q1, r12_1, r13_1, rax1, rdx1, r81, rsi1, r91, rdi1, rcx1⟩ := wKey_leaf
  obtain ⟨-, w40, w56, w64⟩ := idx_words B.toBody0 (rs := [(c.ga, gpowBytes)]) (ro := [3]) rfl
  refine walk_in P.acc.ok hp wKey_run hwf0 (henv_in1 (B.base P) (B.gpowOff P)) ⟨trivial, trivial, trivial⟩ hpc hm0
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- The home slot past the tags: excluded.
    have hc' : (GLog.boundAt 3 40 64 (.reg .r13)).eval env0 = true := hc
    rw [GLog.boundAt_false hco w40 w64] at hc'
    cases hc'
  have B1 := B.quiet P hwf0 hm1 q1 (henv_reg_ptr hm1 henv_base1 r12_1)
  have hy : (Sym.reg .r13).eval env0 = p.lane.toBitVec := h13
  have hpow : env0.load 3 40 8 = BitVec.ofNat 64 (2 ^ co.e) := by rw [w40, hco.pow]
  have A1 : IdxI c p st1.data :=
    ⟨⟨⟨σ1, h1, tb1, B1⟩, hk, (hm1.regs _ _ r13_1).trans h13,
      (hm1.regs _ _ rdi1).trans B.load184⟩, hm1.regs _ _ rcx1⟩
  have hmR : reg st1.data .rdx = BitVec.ofNat 64 (co.n - 1) := by
    rw [show reg st1.data .rdx = _ from hm1.regs _ _ rdx1, GLog.maskAt_eval hpow, hco.pow]
  have hnR : reg st1.data .r8 = BitVec.ofNat 64 co.n := (hm1.regs _ _ r81).trans w40
  have hsR : reg st1.data .r9 = mixB p.lane.toBitVec >>> co.e := by
    rw [show reg st1.data .r9 = _ from hm1.regs _ _ r91, GLog.shAt_eval hco w40, hy]
  have htR : reg st1.data .rsi = co.tags := (hm1.regs _ _ rsi1).trans w56
  have hiR : reg st1.data .rax = BitVec.ofNat 64 (homeOf co p.lane.toBitVec) := by
    rw [show reg st1.data .rax = _ from hm1.regs _ _ rax1, GLog.homeAt_eval hco w40, hy]
  -- The probe.
  obtain ⟨kT0, m0T, ks0T, qT1, r12T1, kT2, m0T2, ks2T, rsiT2⟩ := wTag_leaf
  obtain ⟨kL0, m0L, ks0L, kL3, m0L3, ks3L, raxL3, okL1, w1L1, w2L1, okL2, w1L2⟩ := wLoop_leaf
  have keepI : ∀ {S : SState}, keepK S = true → GLog.KeepsE (idxE c) (IdxI c p) S :=
    fun h _ _ _ hI hwf hm ↦
      ⟨hI.1.keep P hwf hm (keepK_iff.1 h).1, (hm.regs _ _ (keepK_iff.1 h).2).trans hI.2⟩
  refine GLog.index_probe hp P.acc.ok hco (E := idxE c)
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ (I := IdxI c p) (ks := [.rdi, .r13, .rcx])
    wTag_run wLoop_run ?hfs ?tagE ?slotE (keepI kT0) (keepI kT2) (keepI kL0) (keepI kL3)
    ⟨m0T, ks0T⟩ ⟨m0T2, ks2T⟩ ?hT2p ⟨m0L, ks0L⟩ ⟨m0L3, ks3L, raxL3⟩ A1 hpc1
    (fun m ex _ hk' ↦ (hk' .r13 (by simp)).trans A1.1.r13) hmR hnR hsR htR hiR
    (fun st' hpc' I' _ _ hf ↦ miss st' hpc' I' (by rw [← hkp]; exact hf)) ?found
  case hfs =>
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, by decide, fun _ ↦ trivial⟩
  case tagE =>
    intro m q hI hq ht hi
    obtain ⟨σ2, h2, tb2, B2⟩ := hI.1.body
    have H2 := B2.on.held
    have hb4 : (idxE c m [(c.gh.index.tags + BitVec.ofNat 64 q, 1)]).base 4 =
        c.gh.index.tags + BitVec.ofNat 64 q := henv_base (r := 1) rfl
    have hO : ∀ e ∈ [(c.ga, gpowBytes), (c.gh.index.tags + BitVec.ofNat 64 q, 1)], Off c.E c.F c.sa c.out m.dmem e.1 e.2 := fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact B2.gpowOff P
      · exact B2.gblockOff P (b := (c.gh.index.tags, s1.mem.g.index.slots.size))
          (by simp [GPowHdr.blocks, IndexHdr.blocks, hs1]) (o := q) (n := 1)
          (show q + 1 ≤ s1.mem.g.index.slots.size from hq) Nat.one_pos
    refine ⟨[(c.gh.index.tags + BitVec.ofNat 64 q, 1)], henv_inRo (B2.base P) hO, henv_wfRo (B2.base P) hO, ?_, ?_⟩
    · refine match_body (sizes := [gpowBytes, 1]) (k := []) (by simp [RegionsOk]) trivial
        (B2.rspF P) B2.sa B2.out ⟨?_, ?_, trivial⟩
      · show reg m .rdi = (idxE c m _).base 3 + BitVec.ofInt 64 0
        rw [henv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hI.1.rdi
      · show (mkAdd64 (.reg .rsi) (.reg .rax)).eval _ = _ + BitVec.ofInt 64 0
        rw [eval_mkAdd64, hb4, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        show reg m .rsi + reg m .rax = _
        rw [ht, hi]
        rfl
    · refine ProverX64V3Clmul.Hints.FindProof.load1_of_get? ?_
      rw [hb4, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact H2.co.tag q hq
  case slotE =>
    intro m q hI hq hpS hi
    obtain ⟨σ2, h2, tb2, B2⟩ := hI.1.body
    have H2 := B2.on.held
    have hn : co.n ≤ 2 ^ 60 := hco.n_le
    have hb4 : (idxE c m [(c.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)]).base 4 =
        c.gh.index.slots + BitVec.ofNat 64 (16 * q) := henv_base (r := 1) rfl
    have hO : ∀ e ∈ [(c.ga, gpowBytes), (c.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)],
        Off c.E c.F c.sa c.out m.dmem e.1 e.2 := fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact B2.gpowOff P
      · exact B2.gblockOff P (b := (c.gh.index.slots, 16 * s1.mem.g.index.slots.size))
          (by simp [GPowHdr.blocks, IndexHdr.blocks, hs1]) (o := 16 * q) (n := 16)
          (by show 16 * q + 16 ≤ 16 * co.n; omega) (by decide)
    refine ⟨[(c.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)], henv_inRo (B2.base P) hO, henv_wfRo (B2.base P) hO, ?_, ?_, ?_⟩
    · refine match_body (sizes := [gpowBytes, 16]) (k := []) (by simp [RegionsOk]) trivial
        (B2.rspF P) B2.sa B2.out ⟨?_, trivial⟩
      show (mkAdd64 (.reg .rsi) (.bin .shl .W64 (.reg .rax) (.lit 4))).eval _ = _ + BitVec.ofInt 64 0
      rw [eval_mkAdd64, hb4, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show reg m .rsi + BinOp.apply .shl .W64 (reg m .rax) (BitVec.ofNat 64 4) = _
      rw [hpS, hi]
      simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits, BitVec.setWidth_eq]
      rw [show ((BitVec.ofNat 64 4).setWidth 8).toNat &&& 63 = 4 from rfl,
        ProverX64V3Clmul.Hints.FindProof.shl4_ofNat (by omega)]
      rfl
    · have hw' := ProverX64V3Clmul.Hints.wordAt_of_kword (H2.co.key q hq)
      rw [LoopEnv.load_of_wordAt (o := 0) hb4 (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw'),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact LoopEnv.load_of_wordAt (o := 8) hb4 (H2.co.exp q hq)
  case hT2p =>
    intro m m' ex hI _ hm
    obtain ⟨σ2, h2, tb2, B2⟩ := hI.1.body
    exact (hm.regs _ _ rsiT2).trans (idx_words B2.toBody0 (rs := (c.ga, gpowBytes) :: ex) rfl).1
  case found =>
    intro lf hlf m ex st' e hI _ _ hwf hH he he32 hf
    obtain ⟨σ2, h2, tb2, B2⟩ := hI.1.body
    obtain ⟨hm', hc, hpc'⟩ := hH
    have hl : SharedGPowTable.lookup s1.mem.g p = some e := by rw [← hkp]; exact hf
    have hsm : (smallE 4).eval (idxE c m ex) = decide (e < maxCells) := by
      show (CmpOp.apply .ult .W32 ((idxE c m ex).load 4 8 4) (BitVec.ofNat 64 268435455) ||
        CmpOp.apply .eq .W32 ((idxE c m ex).load 4 8 4) (BitVec.ofNat 64 268435455)) = _
      rw [he, ult32_ofNat he32 (by decide), eq32_ofNat he32 (by decide)]
      by_cases h : e < 268435456 <;> simp [maxCells, h] <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · -- `Ok e`.
      have hs : (smallE 4).eval (idxE c m ex) = true := hc.1
      rw [hsm, decide_eq_true_eq] at hs
      have ht := tag_written hm' henv_out (by decide) w1L1
      have hw2 := hm'.wordAt_written (o := 4) (n := 4) henv_out (by decide) w2L1
        (by rw [show (Sym.load 4 8 4).eval (idxE c m ex) = _ from he, BitVec.toNat_ofNat]; omega)
      rw [show (Sym.load 4 8 4).eval (idxE c m ex) = _ from he, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hw2
      obtain ⟨g1, g2, g3⟩ := B2.ret P hwf hm' hpc' okL1 (ret := fun _ m' ↦
        WordAt m'.dmem c.out 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (c.out + 4#64) 4 e) fun _ ↦ ⟨ht, hw2⟩
      refine .done _ (.inl ⟨g1, g2, ?_⟩)
      rw [heapBase_lookup hk hl]
      simp only [hs, ↓reduceIte]
      exact g3
    · -- `NotAGPower`.
      have hs : (smallE 4).eval (idxE c m ex) = false := hc.1
      rw [hsm, decide_eq_false_iff_not] at hs
      have ht := tag_written hm' henv_out (by decide) w1L2
      obtain ⟨g1, g2, g3⟩ := B2.ret P hwf hm' hpc' okL2 (ret := fun _ m' ↦
        ∃ t, WordAt m'.dmem c.out 4 t ∧ (t = 2 ∨ t = 3)) fun _ ↦ ⟨3, ht, .inr rfl⟩
      refine .done _ (.inl ⟨g1, g2, ?_⟩)
      rw [heapBase_lookup hk hl]
      simp only [hs, ↓reduceIte]
      exact ⟨_, (observe_rows c.s c.cell).1, (observe_rows c.s c.cell).2.2, g3⟩

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
