module

public import ProverAsm.Commit.X64.Keep.Entry
public import ProverAsm.Commit.X64.Keep.SinkRealize

/-!
# `commit_keeping`'s windows: the Merkle sink's steps realized, from the sink's segments

`keepWin`: the window `w` of `2^pin.b` as a window of the Merkle sink's job (`SinkWin`), at the pins' entry, the model's
flags at a gap `a` of the hole. `keepWin_ok`: its layout and arithmetic (`SinkWin.Ok`) from `CommitPre`, the pins and
the Merkle context. `keepRealizedIn_of_segs`: `KeepRealizedIn`, the open premise of `keep_spec_closed`, from
`KeepSegs`: at each window some boundaries `Case` with the segments after the claim (`Segs`), and the two named premises
of `SinkWin.realize`, the first segment (`Seg0`) and the calls' stacks off the flags' bytes (`StackOffArena`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.SinkRealized
open ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **The window `w` of `2^pin.b` as a window of the Merkle sink's job** (`keepJob`, `keepArgs`), the sink with `Ss`
bytes of stack and the model's flags at `a`. -/
noncomputable def keepWin (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (w : Nat) : SinkWin where
  rt := rt
  S := Ss
  T := T
  sink := keepSink m0
  J := keepJ m0 lanes pin
  cx := cx
  p := frameAt m0 1344
  np := pin.np
  units := pin.up
  uptr := fun j ↦ pin.ups.getD j 0
  N := 2 ^ codeLogOf m0
  cut := (builder0 lanes m0).cut
  lh := (builder0 lanes m0).leaves
  tabs := keepTabs m0
  Arena := keepArena σ0 T sc lanes m0 pin
  Free := keepFree T sc
  a := a
  eff := merkleEff cx (frameAt m0 1344) pin.np (fun j ↦ pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (keepArena σ0 T sc lanes m0 pin) a
  aT := keepArgs m0 msg pin.b w pin.buf
  first0 := 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)
  wt := 2 ^ (cx.sh.h - cx.sh.b - pin.b)
  blk := keepBlk T m0 msg

/-- **The window's layout and arithmetic** (`SinkWin.Ok`), at the pins' entry. -/
theorem keepWin_ok (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σ : RtState}
    {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) (hcx : KeepCtx cx T lanes m0 msg)
    {a : BitVec 64} (hg : FlagsGap cx.G0 d.dmem a) (w : Nat) :
    (keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w).Ok := by
  have hL := layout_of_pin h hS hps
  have hI := inv_of_pin h hS hps
  have hbb := (b_of_pin h hps).2
  rw [← hcx.hb, ← hcx.hh] at hbb
  have hwr : (keepArgs m0 msg pin.b w pin.buf).windowRows = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  have hF : ∀ q, InBuilder pin.np (fun j ↦ pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      ¬ keepFree T sc q := fun q hq ↦ (hI.1 q (.inr (.inr (.inr (.inl hq))))).2.1
  have hhdr : ∀ q, Hdr (frameAt m0 1344) q → keepJ m0 lanes pin q := fun q hq ↦ merkleJ_hdr hq
  have hread : ∀ q, MerkleRead (frameAt m0 1344) pin.up (2 ^ codeLogOf m0) (keepTabs m0) q →
      keepJ m0 lanes pin q := by
    rintro q (⟨i, hi, -, rfl⟩ | hq | hq)
    · exact hhdr _ ⟨i, hi, rfl⟩
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (.inr (.inr hq))))
  exact
    { layout := hL
      free := hF
      own := fun q hq ↦ hq.elim (fun hq ↦ hhdr q ⟨_, hq, eq_add_of_inRange hq⟩) .inl
      hdrW := fun _ hq ↦ .inr hq
      hdr := hhdr
      read := hread
      arena := fun q hq ↦ hq.elim (fun hq ↦ (hI.1 q hq).1) fun hq ↦ by
        obtain ⟨i, hi, rfl⟩ := hdr_of_hdrW hq
        exact (hL.hdr i hi).2.1
      place := flags_of_pin hps hg
      leaves := by show 2 ^ codeLogOf m0 = 2 ^ cx.sh.h; rw [hcx.hh]
      first := by
        show (keepArgs m0 msg pin.b w pin.buf).windowRows * (w - 1) = _
        rw [hwr, Nat.mul_right_comm]
        rfl
      window := by
        show (keepArgs m0 msg pin.b w pin.buf).windowRows / 2 ^ cx.sh.b = _
        rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        rfl
      pos := Nat.two_pow_pos _
      dvd := Nat.dvd_mul_right _ _
      env := fun M s hR ↦ by
        obtain ⟨hIM, -⟩ := sinkRep_merkle hL hF
          (fun q hq ↦ hq.elim (hhdr q) fun hq ↦ hq.elim merkleJ_builder (hread q))
          (fun d ho ↦ mem_merkleHeap ho) (SinkWin.heap_hdr (keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w)) hR
        have henv : BytesAt M (envTab m0).1 (envTab m0).2 :=
          hIM.2.2.2.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
        show word M (envTab m0).1 = frameAt m0 1344
        refine word_of_bytes fun i hi ↦ ?_
        rw [henv i (by rw [envTab_length]; exact hi)]
        simp [envTab] }

/-- **What is open of the Merkle sink's realization**: at each window of each pin, some boundaries `Case` of its calls
with the segments after the claim (`SinkWin.Segs`), the first segment (`SinkWin.Seg0`), and the calls' stacks off the
flags' bytes (`SinkWin.StackOffArena`). -/
def KeepSegs (rt : Runtime) (S Ss lanes : Nat) (cell : BitVec 64) : Prop :=
  ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
    ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → (∀ i < cx.G0, InHole (a + BitVec.ofNat 64 i)) → ∀ w, 0 < w → w ≤ 2 ^ pin.b →
        ∃ Case, (keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w).Segs Host.exe Case ∧
          (keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w).Seg0 Host.exe Case ∧
          (keepWin rt Ss σ0 T sc lanes m0 msg pin cx a w).StackOffArena

/-- **The Merkle sink's code realizes its claims' steps on each window** (`KeepRealizedIn`), from its segments: the
atomic words the counters and the flags (`merkleL`), the `OnceLock`'s words (`merkleO`), aligned as `new` allocates the
boxes and as the frame is, and the model's new heap blocks at the gap `a`, in the hole. -/
theorem keepRealizedIn_of_segs (hS : 8 ≤ S) (hseg : KeepSegs rt S Ss lanes cell) :
    KeepRealizedIn rt S Ss lanes cell := by
  intro σ0 T pool wp sc msg m0 h pin σ d hps cx hcx a hg hh w hw0 hwb
  obtain ⟨Case, h1, h2, h3⟩ := hseg σ0 T pool wp sc msg m0 h pin σ d hps cx hcx a hg hh w hw0 hwb
  have hp : (frameAt m0 1344).toNat % 8 = 0 := by
    have h16 : (rspOf m0).toNat % 16 = 0 := h.2.1
    have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
    rw [show (frameAt m0 1344).toNat = (rspOf m0).toNat + 1344 from toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨merkleL (frameAt m0 1344) (fun j ↦ pin.ups.getD j 0) (2 ^ codeLogOf m0), merkleO (frameAt m0 1344),
    InRange a cx.G0, merkleL_aligned (ups_aligned_of_pin hps), merkleO_aligned hp,
    fun d q hq ↦ (merkleL_in hq).imp_left .inr, fun q hq ↦ ?_,
    SinkWin.realizedIn (keepWin_ok h hS hps hcx hg w) h1 h2 h3⟩
  rw [eq_add_of_inRange hq]
  exact hh _ hq

end

end

#guard_axioms keepWin_ok
#guard_axioms keepRealizedIn_of_segs

end ProverAsm.Commit.X64.Keep
