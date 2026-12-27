module

public import ProverAsm.Commit.X64.Keep.FirstData
public import ProverAsm.Commit.X64.Keep.PubHeap
public import ProverAsm.Commit.X64.Keep.SameInv
public import ProverAsm.Commit.X64.Keep.SegPub

/-!
# The representation without the flags' publication gives the one with it

`readRep` (`Keep/SameRep.lean`) represents the model's state by the run invariant `MQ`, `readPRep` (`Keep/SegPub.lean`)
by `MQP`, which also allows memory with the flags allocated and no block begun. The rest of the two is the same.

- `samePRep_of_same`, `readPRep_of_rep`: the first gives the second, for the same memory and state.
- `first_rep`, `first_prep`: the machine's memory at `transform`'s first call represents the model's first state,
without the publication and, in the form that `claim_pstep_read` takes, with it.
- `first_dataP`: the sink's data clauses for `readJobP` and `readHeap` at `transform`'s first call. `HeapPre` is one of
  them: each block is live, off the stack and off the runtime's state.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **A representation without the publication is one with it.** -/
theorem samePRep_of_same {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s :=
  let ⟨⟨hi, d0, x, hR, hq⟩, h⟩ := h
  ⟨⟨hi, d0, x, .inl hR, hq⟩, h⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **`readRep` gives `readPRep`**, at each window, for the same memory and model state. -/
theorem readPRep_of_rep {w : Nat} {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : readRep cx σ0 T sc lanes m0 pin w M s) : readPRep cx σ0 T sc lanes m0 pin w M s :=
  samePRep_of_same h

/-- **The machine's memory at `transform`'s first call represents the model's first state**, the window the topmost. -/
theorem first_rep {k : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    readRep cx σ0 T sc lanes m0 pin (2 ^ pin.b) s.data.dmem (s.data.dmem, l0) := by
  obtain ⟨σ, lines, -, hD, -⟩ := first_data (Sr := 0) h hS hR hG hX hcx hs a
  obtain ⟨⟨σp, dp, hps⟩, -⟩ := hs
  have hk : (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).blockLog T = cx.sh.b := hcx.hb.symm
  have hr := hD.1.1
  rw [hk] at hr
  exact readRep_init h hS hps hcx a _ _ hr

/-- **The machine's memory at `transform`'s first call represents the model's first state**, the publication apart
(`first_rep`). -/
theorem first_prep {k : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    readPRep cx σ0 T sc lanes m0 pin (2 ^ pin.b) s.data.dmem (s.data.dmem, l0) :=
  readPRep_of_rep (first_rep h hS hR hG hX hcx hs a)

/-- **The data clauses of `readJobP` with the heap `readHeap` at `transform`'s first call**: `first_data` for them. Each
block of the heap is live, off the callee's stack, off the runtime's state and the scratches, and off the window's
words: `J` says this of the builder's regions. The clauses on the job's bytes are `first_data`'s. -/
theorem first_dataP {k Sr : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
      SinkData Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf)
        (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin) s.data ∧
      ∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh p := by
  have hS : 8 ≤ S := by omega
  obtain ⟨_, _, -, hD, -⟩ := first_data h hSr hR hG hX hcx hs a
  obtain ⟨⟨⟨hInv, hdone, hpre⟩, hstk, hwin, hfits, hdisp⟩, -, -, -, -⟩ := hD
  obtain ⟨σ, lines, ev, tb, hrt, hfb, hlb, hft, hJ⟩ := first_loop h hS hs
  obtain ⟨⟨σp, dp, hps⟩, -, hrsp, -⟩ := hs
  obtain ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, -, -, hO, ⟨x, hRep, hI, rfl, rfl, -, -, -⟩, -⟩ := hJ
  have hups := ups_of_pin hps
  have hL := layout_of_pin h hS hps
  have htb : tableBlocks m0 ev tb = tableBlocks m0 pin.ev pin.tb := (List.cons.inj hos).2
  -- a block of the builder's regions
  have hreg : ∀ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) s.data.dmem)
      x.1).tail, 0 < r.2 → r ∈ σ.live ∧ ∀ q, InRange r.1 r.2 q → ¬ scratchRet s.data Sr q ∧
        OffRt σ T sc.tbs sc.off lines q ∧ ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q := fun r hr h0 ↦ by
    obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r hr h0
    refine ⟨hrl, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := blk_byte (msg := msg) h hSr hrt hrsp hla hnwo hrl hrm hoff hap hq
    exact ⟨h1, h2, h3⟩
  -- the regions but the header are the pins' and the flags'
  have e : builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) s.data.dmem) x.1 =
      pinRegions lanes m0 pin ++ (flagsOf (frameAt m0 1344) s.data.dmem).toList :=
    builderRegions_eq hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2
  have e' : pinRegions lanes m0 pin = (frameAt m0 1344, mbBytes) :: (pinRegions lanes m0 pin).tail := rfl
  -- so each block of the heap is one of them, of a byte or more
  have hH : ∀ b ∈ readHeap lanes m0 pin s.data.dmem, b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q →
      ¬ scratchRet s.data Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
      have hlen : flagsLen (frameAt m0 1344) s.data.dmem = cx.G0 :=
        (MerkleInst.len_word hL.hdr hRep ((MerkleInst.onceDone_iff hL.hdr hRep).mp ho)).2
      refine hreg _ ?_ (by show 0 < flagsLen _ _; rw [hlen]; exact Nat.two_pow_pos _)
      rw [regions_tail, flagsOf_done ho]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · refine hreg _ ?_ (merkleRegions_pos hI.2.1 (by simp) (List.mem_of_mem_tail hb))
      rw [e, e', List.cons_append, List.tail_cons]
      exact List.mem_append_left _ hb
  refine ⟨σ, lines, hrt, ⟨⟨⟨hInv, hdone, fun i hi ↦ merklePreP_iff.mpr (.inl (hpre i hi))⟩, hstk, hwin, hfits, hdisp⟩,
    readHeap_reads, ⟨fun b hb ↦ ⟨(hH b hb).1, fun q hq ↦ ((hH b hb).2 q hq).2.1⟩,
      fun b hb q hq ↦ ((hH b hb).2 q hq).1⟩, fun i hi b hb hin ↦ ?_, fun q hm ↦ ?_⟩,
    fun p hp => window_not_keepArena hp⟩
  · -- the window's words are off the heap
    exact ((hH b hb).2 _ hin).2.2 ⟨(pin.buf, 8 * winWords m0 pin.b),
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

end

end

#guard_axioms samePRep_of_same
#guard_axioms readPRep_of_rep
#guard_axioms first_rep
#guard_axioms first_prep
#guard_axioms first_dataP

end ProverAsm.Commit.X64.Keep
