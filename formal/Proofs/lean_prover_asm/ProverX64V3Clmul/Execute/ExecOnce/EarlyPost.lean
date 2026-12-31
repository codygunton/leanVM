module

public import ProverX64V3Clmul.Execute.ExecOnce.HeadKept
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.BackRt
import ProverX64V3Clmul.Execute.WalkMem.CellStore
import ProverAsm.Contract.Prove.HistEnd
import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy

/-!
# A call of `execute_once` with a main frame that is too large (x86-64)

`execute_once` tests the main frame before all else and returns the fault `outOfMemory` at `pc` 0, with no walk.

- `early_slot`: the error in the result is `OnceSlot`'s;
- `post_early`: the state after an early error meets `ExecuteOncePost`, with the lanes' `Vec` as it was, empty. `once_post` can not serve here: it asks that `TOPOLOGY` is set up at the return, and
  a first call has not set it up yet;
- **`early_call`**: the whole call, from its precondition to its postcondition, or to an allocation failure's entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_name)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.Execute (ExecError)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host]

omit [Host] in
/-- **The early error in the result**: it is the fault `outOfMemory` at `pc` 0, in the form of `OnceSlot`, with at most one block. -/
theorem early_slot [Kraken.Labels] (Block : Type) {c : Call} {d : DataMem} {rb : List Region} (h : ErrOut c ⟨0, .outOfMemory⟩ d rb) :
    OnceSlot (runRepr Block) d c.res rb (.error ⟨0, .outOfMemory⟩) ∧ rb.length ≤ 1 := by
  obtain ⟨h0, el, f, ⟨cap, ptr, h1, h2, h3, h4, h5, h6⟩, hf, rfl⟩ := h
  have ad : ∀ n k : Nat, c.res + 8#64 + BitVec.ofNat 64 n = c.res + BitVec.ofNat 64 k ↔ (8 + n) % 2 ^ 64 = k % 2 ^ 64 := fun n k ↦ by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, BitVec.add_right_inj]
    exact ⟨fun h ↦ by simpa using congrArg BitVec.toNat h, fun h ↦ BitVec.eq_of_toNat_eq (by simpa using h)⟩
  have f0 : fieldOf d c.res 1 = cap := h1.2
  have f1 : fieldOf d c.res 2 = ptr := by
    have := h3.2
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show c.res + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = c.res + BitVec.ofNat 64 (8 * 2) from (ad 8 16).2 rfl] at this
  have ht : WordAt d (c.res + BitVec.ofNat 64 (8 * 4)) 4 (faultIdx .outOfMemory) := wordAt_of_digits (by decide) fun i hi ↦ by
    have a : c.res + 8#64 + BitVec.ofNat 64 (24 + i) = c.res + BitVec.ofNat 64 (8 * 4) + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc (c.res) (BitVec.ofNat 64 (8 * 4)), ← BitVec.ofNat_add]
      exact (ad _ _).2 (by omega)
    rw [← a, h5 i (Nat.lt_of_lt_of_le hi (by decide)), hf i hi]
    interval_cases i <;> rfl
  refine ⟨⟨(show fieldOf d c.res 0 = wordOf d c.res 8 by unfold fieldOf; rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]).trans h0.2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show fieldOf d c.res 1 < 2 ^ 63
    rw [f0]; exact h2
  · show wordOf d (c.res + BitVec.ofNat 64 (8 * 4)) 8 % 2 ^ 32 = _
    rw [WalkMem.wordOf_eight_mod]
    exact ht.2
  · show wordOf d (c.res + BitVec.ofNat 64 (8 * 13)) 8 % 2 ^ 32 = 0
    rw [WalkMem.wordOf_eight_mod, show c.res + BitVec.ofNat 64 (8 * 13) = c.res + 8#64 + 96#64 from ((ad 96 104).2 rfl).symm]
    exact h6.2
  · show _ = ProverAsm.Model.End.vecBlock 1 (fieldOf d c.res 1) (fieldOf d c.res 2) ++ []
    rw [f0, f1, List.append_nil]
    unfold ProverAsm.Model.End.vecBlock
    rw [Nat.one_mul]
    rcases h4 with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩
    · rfl
    · rw [ite_eq_right h0]
  · rcases h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

variable {V : ExecVocab} {Z : BitVec 64 → Prop} {σz σ : RtState} {mz m : MachineData} {PR : ProgramRepr} {rt : Runtime} {So k : Nat} {H : BitVec 64 → Prop} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {st : MachineState} {Block : Type}

/-- **After an early error with a main frame that is too large** (`hl`), the call from `m` meets `ExecuteOncePost`: the result has the error, and the `Vec` is the caller's, with no lanes. -/
theorem post_early {Rel : OnceRel RunTrace Block} (hV : VStable V) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m)
    (he : Entry (onceCall (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So σ (HeldMem σ H) program m)) (hl : ProverAsm.Model.Execute.maxCells ≤ program.decoded.mainFrame)
    (hR : ∀ ks, Rel program seg (.error ⟨0, .outOfMemory⟩) ks)
    (hE : EarlyErrKept (onceCall (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So σ (HeldMem σ H) program m) st) :
    ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st.data := by
  obtain ⟨σ', rb, e, hrt, he0, heo⟩ := hE.err
  obtain rfl : e = ⟨0, .outOfMemory⟩ := he0.elim (·.1) fun h ↦ absurd h.2.1 (Nat.not_lt.2 hl)
  obtain ⟨hslot, hone⟩ := early_slot Block heo
  have hstk := h.rt.1
  have ha : ∀ a, InRange (rspOf m - BitVec.ofNat 64 frameSize) frameSize a ∨ InRange (rspOf m - BitVec.ofNat 64 (So + frameSize)) So a → scratch m (So + frameSize) a :=
    fun _ ha ↦ scratch_parts hstk.1 ha
  -- the bytes and the blocks that the function got
  have heap : ∀ p, (onceCall (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So σ (HeldMem σ H) program m).fr.Heapish p →
      Source (view σ (HeldMem σ H) fun _ ↦ False) m (· ∈ onceBuf m) p := fun p hp ↦ hp.elim .inl fun hp ↦ .inr (.inl hp)
  have hat := hrt.at'
  have hsv := rtPostFree_saved hE.saved (σ := view σ (HeldMem σ H) fun _ ↦ False) (G := InRegions (onceBuf m)) fun _ hp ↦ .inl hp
  have hpost : RtPostRel (sharedRt rt (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre).Sh (fun _ ↦ False) fun _ ↦ True) (So + frameSize)
      (view σ (HeldMem σ H) fun _ ↦ False) σ' (fun p ↦ (InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ InRegions (onceBuf m) p)) (InRegions (onceBuf m)) m st.data := by
    refine ⟨hsv, hat.1, hat.2.1, fun a ha' ↦ hE.within a fun hx ↦ ha' ?_, fun p hp ↦ ?_, hat.2.2, hrt.threads⟩
    · rcases hx with hx | hx | hx | hx | hx
      · exact .inr (.inl (ha a (.inl hx)))
      · exact .inr (.inr (.inl (.inl hx)))
      · exact .inr (.inr (.inl (.inr (.inl hx))))
      · exact hx.elim .inl fun hx ↦ .inr (.inr (.inr hx))
      · exact hx.elim .inl fun hx ↦ .inr (.inl (ha a (.inr hx)))
    · rcases heap p (hrt.own p hp) with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inr (.inr hx)))
  obtain ⟨r', H', hstep, hbl, -⟩ := hist_end h.histPre (Sh := (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre).Sh)
    (W := fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ ∃ b ∈ onceBuf m, InRange b.1 b.2 p)
    (fun h ↦ h) hpost (fun p hp ↦ .inl hp) (fun p hp ↦ hp) (fun p hp ↦ heap p (hrt.own p hp))
    (fun b hb ↦ ((hrt.live b).mp hb).elim (fun hx ↦ .inr fun i hi ↦ heap _ (hrt.heapish hx i hi)) .inl) (fun b hb _ ↦ (hrt.live b).mpr (.inr hb)) hE.df hrt.hole
  -- the caller's buffer is a live block still, and no block of the error
  have hold : ∀ b ∈ onceBuf m, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live := fun b hb ↦
    mem_view.mpr ⟨(h.buf b hb).1, fun hm ↦ (h.buf b hb).2.1 ((heldMem_held h.rt.2.2.1 (h.buf b hb).1).mp hm)⟩
  have hblk : ∀ b ∈ rb ++ onceBuf m, 0 < b.2 ∧ b ∈ σ'.live := fun b hb ↦
    have h1 := (hrt.live b).mpr ((List.mem_append.1 hb).imp_right (hold b))
    ⟨(hat.2.1.2.2 b h1).2.2.2.2.1, h1⟩
  have hnd : ∀ {l : List Region}, l.length ≤ 1 → l.Nodup := fun {l} h ↦ by
    match l, h with
    | [], _ => exact List.nodup_nil
    | [_], _ => exact List.nodup_singleton _
  have hbuf1 : (onceBuf m).length ≤ 1 := by
    unfold onceBuf ProverAsm.Model.End.vecBlock
    split <;> simp
  -- the `Vec` is as at the entry
  have hf : ∀ j < 3, fieldOf st.data.dmem (reg m .r9) j = fieldOf m.dmem (reg m .r9) j := fun j hj ↦ by
    unfold fieldOf wordOf
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    have hi := List.mem_range.mp hi
    have hs : st.data.dmem.get? (reg m .r9 + BitVec.ofNat 64 (8 * j + i)) = m.dmem.get? (reg m .r9 + BitVec.ofNat 64 (8 * j + i)) := hE.vec _ (ProverX64V3Clmul.Hints.inRange_off0 (by omega))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hs]
  refine ⟨r', H', hstep, .error ⟨0, .outOfMemory⟩, ⟨[]⟩, rb, onceBuf m, hR _, ⟨?_, ?_, ?_, ?_⟩, ⟨List.nodup_append'.2 ⟨hnd hone, hnd hbuf1, fun b h1 h2 ↦ block_new he hrt h1 (hold b h2)⟩, fun b hb ↦ ?_⟩,
    hslot, fun ⟨_, h⟩ ↦ nomatch h⟩
  · rw [hf 2 (by decide), h.len0]; exact Nat.zero_le _
  · rw [hf 0 (by decide)]; exact h.cap
  · rw [hf 1 (by decide), hf 2 (by decide), h.len0]
    exact ⟨rfl, h.ptr.1, h.ptr.2, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · rw [hf 0 (by decide), hf 1 (by decide)]; rfl
  · obtain ⟨p1, p2⟩ := hblk b hb
    refine ⟨p1, (hbl b p2).1, (hbl b p2).2.1, fun i hi ↦ (hbl b p2).2.2 i hi ?_⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact heap _ (hrt.heapish hb i hi)
    · exact .inr (.inr ⟨b, hb, inRange_add hi⟩)

/-- **A call of `execute_once` with a main frame that is too large** (`hl`): from its entry it returns with the fault `outOfMemory` at `pc` 0, or an allocation of the error fails. -/
theorem early_call [CallShape] {Rel : OnceRel RunTrace Block} (hV : VStable V) (hpl : Placed code k) (h : ExecuteOncePre V Z σz mz callRepr rt (So + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σz mz) (hP : ProgramLaws callRepr) (hl : ProverAsm.Model.Execute.maxCells ≤ program.decoded.mainFrame)
    (hbc : BcmpSpec So) (hdk : DfKept) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) So) (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) So)
    (hR : ∀ ks, Rel program seg (.error ⟨0, .outOfMemory⟩) ks) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st.data) ∨ AtAllocFailure st)
      ⟨m, Host.addrOf k⟩ := by
  have he := (entry_of_shared (h.hist hV) hsp hv hO hP callRepr_name).1
  exact (early_run hpl he hbc hdk (hfmt _) (hnew _) (.inr hl)).mono fun st h1 ↦ h1.elim (fun h1 ↦ .inl ⟨h1.pc, h1.rsp, post_early hV h he hl hR h1⟩) fun h1 ↦ .inr h1.alloc

end

#guard_axioms early_slot
#guard_axioms post_early
#guard_axioms early_call

end ProverX64V3Clmul.Execute.ExecOnce
