module

public import ProverAsm.Commit.X64.Keep.FirstOff
import ProverAsm.Heavy

/-!
# The sink's data clauses at `transform`'s first call

`transform`'s entry takes nine clauses of its sink's job besides `SinkAdmissible` (`SinkClauses`): `SinkData` is these
nine, and `sinkClauses_of_data` adds `SinkAdmissible` to them. `first_data` proves `SinkData` of the Merkle sink's job
with the read bytes (`readJob`, `readJ`) at `transform`'s entry for the first window (`FirstCall`).

The model's facts are those `sinkReady` takes from Keep's `J` (no window done: every block at its first step), here
without the sink's code. The read bytes come from the start: `read_start`, and `ReadStatics`, which puts the tables,
the `call_mut` slot and the GOT slot of `__errno_location` off the statics a dispatch reads. `CommitPre` does not say
this of that GOT slot for any number of threads.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The statics a dispatch reads -/

section
variable [Kraken.Labels]

/-- The byte `q` is none of the statics a dispatch reads: `TOPOLOGY`'s, `POOL`'s, the dispatcher's `WORKER_ID` at `cell`
(`DispatchStatics`) and `GLOBAL_PANIC_COUNT`'s. -/
def OffStatics (cell q : BitVec 64) : Prop :=
  ¬ DispatchStatics cell q ∧ ¬ InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q

/-- **What `CommitPre` does not say of the read bytes and the statics a dispatch reads**: `absorb`'s tables but the
round constants, the `call_mut` slot and the GOT slot of `__errno_location` are off them. It speaks of addresses only.
-/
structure ReadStatics (cell : BitVec 64) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → OffStatics cell q
  slot : ∀ q, InRange claimOnceSlot.1 8 q → OffStatics cell q
  errno : ∀ q, InRange (gotAddr "__errno_location") 8 q → OffStatics cell q

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **The read bytes are none a dispatch reads** at a state after the dispatches since the start: the environment word
is a frame slot, `CommitPre` places the round constants, and the others are off the pool's memory (`ReadStart`, or for
the GOT slot from two threads on `PoolReady`) and the statics (`ReadStatics`). -/
theorem read_dispatch (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hR : ReadStart S σ0 T pool wp sc m0) (hX : ReadStatics cell) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : q ∈ readAddrs m0) :
    ¬ (InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨ DispatchShared pool wp T cell d.dmem q) := by
  intro hp
  have hF := h.2.2.1
  have off : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) → OffStatics cell q → False := by
    intro h1 h2
    rcases hp with hp | hp | hp
    · exact h2.2 hp
    · exact h1 (pool_start hrt (.inl hp))
    · exact h2.1 hp
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hrs : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      exact (hF.used (shared_reads hrt hp)).2.2.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hrs)), Runtime.inRange_add hi8⟩
    · exact off (hR.tab t ht hl _ hin).2.2.2.2.1 (hX.tab t ht hl _ hin)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact off (hR.slot _ hin).2.2.2.1 (hX.slot _ hin)
    · exact frame_not_reads h (hF.inFrag_slot (o := 296) (n := 8) (by decide) hin) (shared_reads hrt hp)
    · refine off ?_ (hX.errno _ hin)
      by_cases hT : 2 ≤ T
      · have hro := (h.2.2.2.2.1.2.2.2 hT).2.2 _ (.inl (.inl ⟨"__errno_location", by decide, hin⟩))
        exact fun hp => hp.elim hro.1 fun hl => hro.2 hl.2
      · exact (hR.errno (by omega) _ hin).2.2.2.2.1

/-! ## The clauses -/

/-- **The data clauses of a sink's job at `transform`'s entry** `d`: `SinkClauses` without `SinkAdmissible`. The job is
ready for the window; its bytes are off the callee's stack, the window's words and what a dispatch reads; each block
fits; its heap reads only its bytes, is live, off the runtime's state, the stack and the window; and the runtime can
hand out only `Fresh` memory. -/
def SinkData (Sr : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  (j.Ready a.firstRow a.windowRows k blk d.dmem ∧ (∀ p, scratchRet d Sr p → ¬ Jb p) ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ¬ Jb (off a.w i)) ∧
    (∀ i < a.windowRows / 2 ^ k, j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) d.dmem) ∧
    ∀ p, InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 p ∨ DispatchShared pool wp T cell d.dmem p →
      ¬ Jb p) ∧
    HeapReads Jb H ∧ HeapPre Sr σ T sc.tbs sc.off sc.lines H d ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ∀ b ∈ H d.dmem, ¬ InRange b.1 b.2 (off a.w i)) ∧
    ∀ p, RtMem σ T sc.lines d.dmem p → j.Fresh p

/-- **The data clauses and `SinkAdmissible` are the sink's clauses.** -/
theorem sinkClauses_of_data {σ : RtState} {a : TransformArgs} {j : SinkJob} {Jb : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {ev tb : BitVec 64} {d : MachineData}
    (hD : SinkData Sr σ T pool wp cell sc a j Jb H d)
    (hA : SinkAdmissible Host.exe rt Ss a.sink j a.firstRow (a.blockLog T)
      (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane) σ T sc cell (a.blockEff j (a.blockLog T)) j.Same
      (j.Ready a.firstRow a.windowRows (a.blockLog T) (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane))
      j.Inv Jb H (a.claimReady j (a.blockLog T))
      (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)
      (a.regions (frameAt m0 480) (frameAt m0 1712) ev tb ++ ProverAsm.Statement.tableRegions transformTables ++
        sc.regions T) (a.windowRows / 2 ^ a.blockLog T)) :
    SinkClauses rt Sr Ss σ T pool wp cell sc m0 a j Jb H ev tb d :=
  let ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := hD
  ⟨h1, h2, h3, h4, h5, hA, h6, h7, h8, h9⟩

/-- **Keep's `J` and the runtime at `transform`'s first call**, with the window's buffer and the table's off the
scratches' lines, the buffer the pins'. -/
theorem first_loop (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {s : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) :
    ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
      FreshK σ0 σ m0 (pin.buf, 8 * winWords m0 pin.b) s.data ∧ OffLines T lines (pin.buf, 8 * winWords m0 pin.b) ∧
      (∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r s.data ∧ OffLines T lines r) ∧
      JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin
        (otherBlocks m0 (pin.buf, 8 * winWords m0 pin.b) ev tb) 0 σ lines s.data := by
  obtain ⟨⟨σp, dp, hps⟩, -, -, -, g, st, hA, -, hm⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, σ, lines, ev, tb, hrt, hnl, hfb, hlb, -, h0J, hJ⟩ := hA.p
  have hF := h.2.2.1
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨-, -, hwr⟩ := wL_ok
  have hk := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hW : ∀ a, InLim (cL.envAt k g st.data) limL a → SlotW m0 a := fun a ha =>
    slotW_of_inLim hF.1 hF.2.1 h0 (by decide) ha
  rw [h0J] at hJ
  have e : (g 42, 8 * winWords m0 (g 38).toNat) = (pin.buf, 8 * winWords m0 pin.b) := (List.cons.inj hJ.1).1
  rw [e] at hfb hlb hJ
  exact ⟨σ, lines, ev, tb, dispatchRt_walk h hS hrt hk hs1 hW, hfb.keep hfb.1 hk, hlb,
    fun r hr hn => ⟨(hnl.2 r hr hn).1.keep (hnl.2 r hr hn).1.1 hk, (hnl.2 r hr hn).2.1⟩,
    jFrame (keepModel_frame hps) _ _ _ _ _ _ hJ hk (hs1.mono fun a ha => ⟨prot_frame h hS (slotW_frag h (hW a ha)),
      (lim_frame h h0 (o := 1344) (n := 328) (by decide) (by decide) ha).2⟩)⟩

/-- **The data clauses of the job with the read bytes at `transform`'s first call** (`SinkData`), the window the
topmost of `2^pin.b`, for `Sr + 8 ≤ S` bytes of `transform`'s stack, at the runtime's state and the scratches' lines
that Keep's loop carries; and the window's buffer is none of the job's `Fresh` bytes, as `TransformSpec` asks. -/
theorem first_data (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
      SinkData Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf)
        (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) s.data ∧
      ∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (readJob cx σ0 T sc lanes m0 msg pin a).Fresh p := by
  have hS : 8 ≤ S := by omega
  have hIr := first_inv h hS hR hs a
  obtain ⟨σ, lines, ev, tb, hrt, hfb, hlb, hft, hJ⟩ := first_loop h hS hs
  obtain ⟨⟨σp, dp, hps⟩, -, hrsp, -⟩ := hs
  obtain ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, -, -, hO, ⟨x, hRep, hI, rfl, rfl, hq, hst, -⟩, -⟩ := hJ
  refine ⟨σ, lines, hrt, ?_, fun p hp => window_not_keepArena hp⟩
  have hups := ups_of_pin hps
  have hL := layout_of_pin h hS hps
  have hh : codeLogOf m0 = cx.sh.h := hcx.hh.symm
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hh]
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hft1 : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r s.data := fun r hr hn => (hft r hr hn).1
  have htb : tableBlocks m0 ev tb = tableBlocks m0 pin.ev pin.tb := (List.cons.inj hos).2
  -- the job's bytes: the builder's from `J`, the read bytes from the start
  have hJb : ∀ q, readJ m0 lanes pin q → ¬ scratchRet s.data Sr q ∧
      ¬ InRange pin.buf (8 * winWords m0 pin.b) q ∧
      ¬ (InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨
        DispatchShared pool wp T cell s.data.dmem q) := fun q hq => by
    have win : ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
        { sc with lines := lines }.regions T) q → ¬ InRange pin.buf (8 * winWords m0 pin.b) q := fun hq hin =>
      hq ⟨(pin.buf, 8 * winWords m0 pin.b), List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)), hin⟩
    rcases readJ_cases hq with hq | hq
    · have slot : InRange (frameAt m0 1344) mbBytes q → ¬ scratchRet s.data Sr q ∧
          ¬ InRange pin.buf (8 * winWords m0 pin.b) q ∧
          ¬ (InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨
            DispatchShared pool wp T cell s.data.dmem q) := fun hin =>
        let ⟨h1, _, h3, h4⟩ := slot_byte h hSr hrt hrsp hfb hft1 hin
        ⟨h1, win h3, fun hp => h4 (shared_reads hrt hp)⟩
      rcases hq with hq | hq
      · rcases merkleOwn_common hI ⟨_, rfl⟩ hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2 hq with hin | ⟨r, hr, hin⟩
        · exact slot hin
        · obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr)
            (pos_of_inRange hin)
          obtain ⟨h1, -, h3, h4⟩ := blk_byte h hSr hrt hrsp hla hnwo hrl hrm hoff hap hin
          exact ⟨h1, win h3, fun hp => h4 (shared_reads hrt hp)⟩
      · exact slot (hdrW_slot hq)
    · obtain ⟨hP, hns, -⟩ := read_start h hS hR hG hq
      refine ⟨fun hx => hns ?_, hP.not_fresh hfb, read_dispatch h hR hX hrt hq⟩
      have hS0 := h.2.2.2.1.1.1
      have hl := (rspOf m0).isLt
      have hsub := Fragment.sub_toNat hS0
      have hb := Fragment.fragBase_toNat (m := m0) (by omega)
      have hsub' : (rspOf s.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
        rw [hrsp, Fragment.sub_toNat (by rw [hb]; omega), hb]
      unfold scratchRet at hx
      unfold scratch
      rw [inRange_iff (by rw [hsub']; omega), hsub'] at hx
      rw [inRange_iff (by rw [hsub]; omega), hsub]
      omega
  -- the flags' block, once allocated
  have hHb : ∀ b' ∈ merkleHeap (frameAt m0 1344) s.data.dmem, b' ∈ σ.live ∧ ∀ q, InRange b'.1 b'.2 q →
      ¬ scratchRet s.data Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q := fun b' hb' ↦ by
    obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb'
    have hlen : flagsLen (frameAt m0 1344) s.data.dmem = cx.G0 :=
      (MerkleInst.len_word hL.hdr hRep ((MerkleInst.onceDone_iff hL.hdr hRep).mp ho)).2
    have hfo : flagsOf (frameAt m0 1344) s.data.dmem =
        some (flagsPtr (frameAt m0 1344) s.data.dmem, flagsLen (frameAt m0 1344) s.data.dmem) := by
      unfold flagsOf; exact ite_eq_left ho
    have hmem : (flagsPtr (frameAt m0 1344) s.data.dmem, flagsLen (frameAt m0 1344) s.data.dmem) ∈
        (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) s.data.dmem) x.1).tail := by
      rw [regions_tail, hfo]; exact List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨hrl, -, hrm, hoff, hap⟩ :=
      hO.2 _ hmem (by show 0 < flagsLen _ _; rw [hlen]; exact Nat.two_pow_pos _)
    exact ⟨hrl, fun q hq ↦ let ⟨h1, h2, h3, _⟩ := blk_byte (msg := msg) h hSr hrt hrsp hla hnwo hrl hrm hoff hap hq
      ⟨h1, h2, h3⟩⟩
  -- the window's blocks: every one is of the tree and at its first step
  have hc0 : 0 < 2 ^ cx.sh.b := Nat.two_pow_pos _
  have hlv : mbLeaves (frameAt m0 1344) s.data.dmem = 2 ^ cx.sh.h := (inv_leaves hI).trans hN
  have hG0 : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b = cx.G0 := by
    show _ = 2 ^ (cx.sh.h - cx.sh.b)
    rw [← Nat.pow_add]; congr 1; omega
  have hat : ∀ t < cx.G0, AtStart (x.2 t) := fun t ht => (hst t ht).mpr (by rw [Nat.sub_zero, hG0]; exact ht)
  have hwr : (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).windowRows =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [hh, ← Nat.pow_add]; congr 1; omega
  have hfirst : (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).firstRow =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * (2 ^ pin.b - 1) * 2 ^ cx.sh.b := by
    show (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).windowRows * (2 ^ pin.b - 1) = _
    rw [hwr, Nat.mul_right_comm]
  have hww : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (2 ^ pin.b - 1) + 2 ^ (cx.sh.h - cx.sh.b - pin.b) = cx.G0 := by
    rw [← hG0, ← Nat.mul_succ]
    congr 1
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  have hwt : (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).windowRows / 2 ^ cx.sh.b =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
    rw [hwr, Nat.mul_div_cancel _ hc0]
  have hk : (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).blockLog T = cx.sh.b := hcx.hb.symm
  simp only [SinkData, hk]
  refine ⟨⟨⟨hIr, fun f _ f2 hd ↦ ((merkleDone_iff_at hL hRep hlv f).mp hd).2 (hat _ ?_), fun i hi ↦ ?_⟩,
    fun q hs hj ↦ (hJb q hj).1 hs, fun i hi hj ↦ (hJb _ hj).2.1 (Runtime.inRange_add hi), fun i hi ↦ ?_,
    fun q hq hj ↦ (hJb q hj).2.2 hq⟩, merkleHeap_reads fun _ h ↦ Or.inr h,
    ⟨fun b' hb' ↦ ⟨(hHb b' hb').1, fun q hq ↦ ((hHb b' hb').2 q hq).2.1⟩,
      fun b' hb' q hq ↦ ((hHb b' hb').2 q hq).1⟩, fun i hi b' hb' hin ↦ ?_, fun q hm ↦ ?_⟩
  · -- a row of the window is in one of the tree's blocks
    rw [hfirst, hwr, ← Nat.add_mul, hww] at f2
    exact (Nat.div_lt_iff_lt_mul hc0).mpr f2
  · -- each block's `Pre`
    rw [hwt] at hi
    refine ⟨by rw [hcx.hb]; rfl, s.data.dmem, x, hRep, ?_, fun t _ ↦ hq t⟩
    rw [row_div hfirst i]
    exact hat _ (by omega)
  · -- each block fits
    rw [hwt] at hi
    show MerkleFits _ _ _ _ _
    refine ⟨?_, ?_, ?_, fun ho ↦ ?_, fun _ ↦ ?_⟩
    · show 8 * (2 ^ cx.sh.b * rwOf m0) = _
      rw [inv_rows hI]
      show _ = 2 ^ cx.sh.b * (8 * rwOf m0)
      rw [Nat.mul_left_comm]
    · rw [hfirst]; exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    · have e : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (2 ^ pin.b - 1) * 2 ^ cx.sh.b + i * 2 ^ cx.sh.b + 2 ^ cx.sh.b =
          (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (2 ^ pin.b - 1) + i + 1) * 2 ^ cx.sh.b := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [hlv, hfirst, e, ← G0_mul cx]
      exact Nat.mul_le_mul_right _ (by omega)
    · have hlen : flagsLen (frameAt m0 1344) s.data.dmem = cx.G0 :=
        (MerkleInst.len_word hL.hdr hRep ((MerkleInst.onceDone_iff hL.hdr hRep).mp ho)).2
      rw [hlen, hlv, ← G0_mul cx, Nat.mul_div_cancel _ hc0]
    · rw [inv_cut hI, ← hcx.hc]; exact cx.sh.c_le_b
  · -- the window's words are off the flags' block
    exact ((hHb b' hb').2 _ hin).2.2 ⟨(pin.buf, 8 * winWords m0 pin.b),
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      Runtime.inRange_add hi⟩
  · -- what the runtime could hand out is of the flags' bytes `keepArena`
    refine ⟨rtMem_back hk0 hown hlines hm, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · have hr' : r ∈ commonRegions pin.np pin.up pin.ups (builder0 lanes m0) ++ [] := hr
        rw [List.append_nil, commonRegions_congr (st := x.1) (st' := builder0 lanes m0) hRep.1.numLeaves_eq.symm
          hRep.1.cut_eq.symm] at hr'
        obtain ⟨hrl, -, -, hoff, -⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr')
          (pos_of_inRange hin)
        exact live_not_rtMem hla hrl hoff hin hm
      · obtain ⟨hf, hoff⟩ := hft r (htb ▸ hr) (pos_of_inRange hin)
        exact live_not_rtMem hla hf.1 hoff hin hm
    · rw [List.mem_singleton.mp hr] at hin
      exact live_not_rtMem hla hfb.1 hlb hin hm

/-- **From `commit_keeping`'s start to `transform`'s first call with the sink's data clauses**: a stop, or `transform`'s
entry for the first window with `first_data`'s clauses for every place `a` of the model's flags. -/
theorem first_transform_data (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadStart S σ0 T pool wp sc m0)
    (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg) {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S)
    (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd) (hSa : Sa + 8 ≤ S)
    (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s ∧
        ∀ a, ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
          SinkData Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf)
            (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) s.data ∧
          ∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (readJob cx σ0 T sc lanes m0 msg pin a).Fresh p) ∨
        AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (first_call hp h hcx hSn hnew hSd hstd hSa hmal).mono fun _ =>
    Or.imp_left fun ⟨pin, hs⟩ => ⟨pin, hs, first_data h hSr hR hG hX hcx hs⟩

end

end

#guard_axioms read_dispatch
#guard_axioms sinkClauses_of_data
#guard_axioms first_data
#guard_axioms first_transform_data

end ProverAsm.Commit.X64.Keep
