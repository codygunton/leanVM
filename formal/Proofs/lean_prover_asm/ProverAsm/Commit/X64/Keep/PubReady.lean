module

public import ProverAsm.Commit.X64.Keep.ReadStart
public import ProverAsm.Commit.X64.Keep.HoleOff
public import ProverAsm.Commit.X64.Keep.PlaceJob
public import ProverAsm.Commit.X64.Keep.PoolOff
public import ProverAsm.Commit.X64.Keep.SameRep
import ProverAsm.Heavy

/-!
# The published job meets `transform`'s clauses at each window

`readJobP` is the Merkle sink's job with the read-only memory (`readTabs`) and the flags' allocation as a step of its
own (`pSteps`). Its bytes are `readJ` and its heap is `readHeap`. This module gives what `commit_keeping`'s windows
need of it.

- `pubReady`: the sink's clauses at `transform`'s call for each window (`SinkReadyAt`). The clauses that do not speak of
  the read-only memory are those of `keepJob` (`sinkReady`). That theorem takes the realized steps of `keepJob`, and
  `keepRealized` has them at the stack `2 ^ 64`, where they are facts of the model.

That the sink's code realizes the claims' steps at its real stack is in `Keep/RunWin.lean`.

The premises `ReadStart`, `ReadGot` and `ReadStatics` say where the read-only bytes are at the start. `CommitPre` does
not say it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64}

/-! ## The job's own facts -/

/-- **`WinRealized` of `keepJob` at the stack `2 ^ 64`**: no call starts, so its fields are the model's: the
representation `sameRep` and the cut of the claims' steps into blocks and segments. -/
theorem keepRealized (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (a : BitVec 64) (w : Nat) :
    WinRealized rt (2 ^ 64) T sc m0 msg cx pin (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) a w := by
  obtain ⟨hfirst, hwt⟩ := win_rows (keepPlace_ok (msg := msg) h hS hps) (hcx.place h) w
  refine ⟨fun _ ↦ [], [], fun _ _ hx ↦ absurd hx List.not_mem_nil, fun _ hx ↦ absurd hx List.not_mem_nil, ?_⟩
  exact ⟨mBsteps (MerkleInst.cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) fun _ ↦ a)
      (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)),
    sameRep cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves [] (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)), mBl (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)),
    fun _ _ _ _ _ _ _ ↦ False, fun _ _ _ _ _ _ _ ↦ False,
    mSegs (MerkleInst.cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) fun _ ↦ a) (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)),
    fun _ _ _ _ _ _ _ ↦ False,
    { init := fun d hd ↦ sameRep_init (s := (d, l0)) (fun _ hq ↦ Or.inl hq)
        (mq_of_window (layout_of_pin h hS hps) hfirst hwt (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hd)
      reads := fun _ _ _ hM hs ↦ sameRep_reads (fun _ hq ↦ merkleJ_hdr hq) merkleHeap_hdr hM hs
      final := fun _ _ hM ↦ sameRep_final hM
      split := mSplit _ _
      bl0 := mBl0 _
      flat := mFlat _ _
      start := fun _ _ _ m _ _ _ _ hc ↦ absurd (rspOf m).isLt (Nat.not_lt.mpr hc.1.1.1)
      rep := fun _ _ _ _ _ _ _ h ↦ False.elim h
      seg := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      wrIn := fun _ _ _ _ _ _ _ h ↦ False.elim h
      excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      atomicOnly := fun _ _ _ _ _ _ _ _ h ↦ False.elim h
      keep := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      stable := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      done := fun _ _ _ _ _ _ h ↦ False.elim h }⟩

/-! ## The clauses at `transform`'s call -/

/-- **A read-only byte at `transform`'s call** in the state `d`: not on the callee's stack, off the runtime, and not in
the window's buffer. -/
theorem read_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hrsp : rspOf d = Fragment.fragBase m0) {r : BitVec 64 × Nat} (hfb : FreshK σ0 σ m0 r d) {q : BitVec 64}
    (hq : q ∈ readAddrs m0) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧ ¬ InRange r.1 r.2 q := by
  obtain ⟨hP, hns, hgo⟩ := read_start h (by omega) hR hG hq
  refine ⟨fun hx ↦ hns ?_, offRt_of (hP.not_own hrt) hgo (hP.not_scratch hrt), hP.not_fresh hfb⟩
  have hS0 := h.2.2.2.1.1.1
  have hl := (rspOf m0).isLt
  have hsub := Fragment.sub_toNat hS0
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hrsp, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at hx
  unfold scratch
  rw [inRange_iff (by rw [hsub']; omega), hsub'] at hx
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- **The clauses without the read-only memory** (`sinkReady`), for `keepJob`. -/
theorem keepReady (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    SinkReady rt Sr (2 ^ 64) σ0 T pool wp cell sc m0 msg (keepJob cx σ0 T sc lanes m0 msg pin a)
      (keepJ m0 lanes pin) (merkleHeap (frameAt m0 1344))
      (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) := by
  have hS : 8 ≤ S := by omega
  have hL := layout_of_pin h hS hps
  have hh : codeLogOf m0 = cx.sh.h := hcx.hh.symm
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hh]
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hk : ∀ b w buf, (keepArgs m0 msg b w buf).blockLog T = cx.sh.b := fun _ _ _ ↦ hcx.hb.symm
  have hups := ups_of_pin hps
  exact
    sinkReady h hSr hL hfa (fun _ hq ↦ hq.1) (fun _ hq ↦ hq) (fun _ ha hq ↦ window_not_keepArena hq ha)
      ⟨rfl, rfl⟩ rfl hh hN (hcx.hh ▸ (log_rw_pos h).1) (log_rw_pos h).2 hk hbb (b_of_pin h hps).1 hups.1 hups.2
      (fun f ↦ by rw [hcx.hb]; rfl) fun w _ _ ↦ keepRealized h hS hps hcx a w

-- Lean otherwise decides `builder0`'s cut, often.
seal builder0 in
/-- **`J` and the read-only memory at `transform`'s call give the published job's clauses** (`SinkReadyAt`), for each
window, with `2 ^ 64` bytes of stack for the sink (`pubRealized`). -/
theorem pubReady (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hSr : Sr + 8 ≤ S) (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    SinkReadyAt S rt Sr (2 ^ 64) σ0 T pool wp cell sc m0 msg (readJobP cx σ0 T sc lanes m0 msg pin a)
      (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) := by
  have hS : 8 ≤ S := by omega
  have hL := layout_of_pin h hS hps
  have hI0 := inv_of_pin h hS hps
  have hk : ∀ b w buf, (keepArgs m0 msg b w buf).blockLog T = cx.sh.b := fun _ _ _ ↦ hcx.hb.symm
  have hups := ups_of_pin hps
  -- the clauses without the read-only memory
  have hK := keepReady h hSr hps hcx hfa
  intro b w buf ev tb σ lines d hb1 hw0 hwb hrsp hrt hfb hlb hft hJ hrf
  obtain ⟨rfl, rfl⟩ := keep_pins (log_rw_pos h).1 (log_rw_pos h).2 (b_of_pin h hps).1 hb1 hJ
  obtain ⟨hC, sAw⟩ := hK pin.b w pin.buf ev tb σ lines d hb1 hw0 hwb hrsp hrt hfb hlb hft hJ
  simp only [SinkClauses, hk pin.b w pin.buf] at hC ⊢
  obtain ⟨⟨hInv0, hdone, hpre⟩, sStack, sWin, sFits, sShared, -, -, sHP, sWH, sFr⟩ := hC
  rw [keepPlace_keepJob] at hpre
  obtain ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, -, -, hO, ⟨x, hRep, hI, rfl, rfl, -, -, -⟩, -⟩ := hJ
  have hft1 : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d := fun r hr hn ↦ (hft r hr hn).1
  -- a block of the builder's regions
  have hreg : ∀ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem)
      x.1).tail, 0 < r.2 → r ∈ σ.live ∧ ∀ q, InRange r.1 r.2 q → ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q ∧
        ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) := fun r hr hr0 ↦ by
    obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r hr hr0
    exact ⟨hrl, fun q hq ↦ blk_byte (msg := msg) h hSr hrt hrsp hla hnwo hrl hrm hoff hap hq⟩
  -- the builder's bytes
  have hJb : ∀ q, keepJ m0 lanes pin q → ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
        { sc with lines := lines }.regions T) q ∧
      ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) := by
    rintro q (ho | hw)
    · rcases merkleOwn_common hI ⟨_, rfl⟩ hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2 ho with hs | ⟨r, hr, hrq⟩
      · exact slot_byte h hSr hrt hrsp hfb hft1 hs
      · exact (hreg r (by rw [regions_tail]; exact List.mem_append_left _ hr) (pos_of_inRange hrq)).2 q hrq
    · exact slot_byte h hSr hrt hrsp hfb hft1 (hdrW_slot hw)
  -- the read-only bytes
  have hRb : ∀ q ∈ readAddrs m0, ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRange pin.buf (8 * winWords m0 pin.b) q := fun q hq ↦ read_call h hSr hR hG hrt hrsp hfb hq
  -- each block of the heap is a region of the builder, of a byte or more
  have hH : ∀ b' ∈ readHeap lanes m0 pin d.dmem, b' ∈ σ.live ∧ ∀ q, InRange b'.1 b'.2 q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q := fun b' hb' ↦ by
    have hr : b' ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem)
        x.1).tail ∧ 0 < b'.2 := by
      rcases List.mem_append.mp hb' with hb' | hb'
      · obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb'
        have hlen : flagsLen (frameAt m0 1344) d.dmem = cx.G0 :=
          (MerkleInst.len_word hL.hdr hRep ((MerkleInst.onceDone_iff hL.hdr hRep).mp ho)).2
        refine ⟨?_, by show 0 < flagsLen _ _; rw [hlen]; exact Nat.two_pow_pos _⟩
        rw [regions_tail, flagsOf_done ho]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · refine ⟨?_, merkleRegions_pos hI.2.1 (by simp) (List.mem_of_mem_tail hb')⟩
        have e : builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem) x.1 =
            pinRegions lanes m0 pin ++ (flagsOf (frameAt m0 1344) d.dmem).toList :=
          builderRegions_eq hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2
        have e' : pinRegions lanes m0 pin = (frameAt m0 1344, mbBytes) :: (pinRegions lanes m0 pin).tail := rfl
        rw [e, e', List.cons_append, List.tail_cons]
        exact List.mem_append_left _ hb'
    obtain ⟨h1, h2⟩ := hreg b' hr.1 hr.2
    exact ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2.1, (h2 q hq).2.2.1⟩⟩
  refine ⟨⟨⟨readInv_frag h hS hR hps hrf.1 hrf.2 hInv0, hdone, fun i hi ↦ merklePreP_iff.mpr (.inl (hpre i hi))⟩,
    fun q hs hj ↦ (readJ_cases hj).elim (sStack q hs) fun hr ↦ (hRb q hr).1 hs,
    fun i hi hj ↦ (readJ_cases hj).elim (sWin i hi) fun hr ↦ (hRb _ hr).2.2 (ProverAsm.Runtime.inRange_add hi), sFits,
    fun q hq hj ↦ (readJ_cases hj).elim (sShared q hq) fun hr ↦ read_dispatch h hR hX hrt hr hq, ?_, readHeap_reads (P := keepPlace σ0 T sc lanes m0 msg pin),
    ⟨fun b' hb' ↦ ⟨(hH b' hb').1, fun q hq ↦ ((hH b' hb').2 q hq).2.1⟩,
      fun b' hb' q hq ↦ ((hH b' hb').2 q hq).1⟩, fun i hi b' hb' hin ↦ ?_, sFr⟩, sAw⟩
  · -- the calls are admissible
    have hcell : ∀ i < 8, ¬ MerkleInst.Hdr (frameAt m0 1344) (cell + BitVec.ofNat 64 i) ∧
        ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          (cell + BitVec.ofNat 64 i) ∧
        ¬ keepArena σ0 T sc lanes m0 pin (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hc : DispatchReads pool wp T cell m0.dmem (cell + BitVec.ofNat 64 i) ∨
          WorkerMem σ0 wp T sc.tbs m0.dmem (cell + BitVec.ofNat 64 i) := .inl <|
        .inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
      exact ⟨fun ⟨o, ho, e⟩ ↦ frame_not_reads h (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide)
        (by rw [e]; exact ProverAsm.Runtime.inRange_add ho)) hc, fun hb ↦ (hJb _ (merkleJ_builder hb)).2.2.2 hc,
        fun ha ↦ rtMem_not_reads h ha.1 hc⟩
    exact pubAdmissible (keepPlace_ok (msg := msg) h hS hps) (hcx.place h) hfa (keepPlace_args w) σ { sc with lines := lines } cell _
      (fun q ha hf ↦ by obtain ⟨j, hj, hc⟩ := hf; exact cell_not_rtMem h hj hc ha.1)
      (fun q hj ↦ by rw [callRegions_eq]; exact (hJb q hj).2.2.1)
      (fun q hq ↦ (readJ_cases hq).elim (fun hj ↦ (hJb q hj).2.1) fun hr ↦ (hRb q hr).2.1) hcell
  · -- the window's words are off the heap
    exact ((hH b' hb').2 _ hin).2.2 ⟨(pin.buf, 8 * winWords m0 pin.b),
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      ProverAsm.Runtime.inRange_add hi⟩

end

end

#guard_axioms keepRealized
#guard_axioms read_call
#guard_axioms pubReady

end ProverAsm.Commit.X64.Keep
