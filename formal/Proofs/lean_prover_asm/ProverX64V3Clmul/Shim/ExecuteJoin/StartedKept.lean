import ProverX64V3Clmul.Shim.ExecuteJoin.StartedCall
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Data
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Process
import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Contract.Prove.HoldStarted

/-!
# What the process keeps at the call of `cpu::execute::execute` (x86-64)

The entry's own code writes only its frame between `start`'s return and the call of `cpu::execute::execute` (`Copied`). So the process keeps what `start` left.

- `Carried`, `carried`: the kept state at the call, and that the entry's stack has no byte of the runtime's, of a live block, of the kept memory or of the image;
- `Carried.image`, `Carried.shared`: the loaded image and the names of the shared memory there, as `SharedCall` has them;
- `Carried.loaded`: the executor's image there.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Execute.ExecOnce (KeptState KeptByte CallerKeeps ExecLoaded ExecOnlyAt ObjectsAt execOnly)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff stackOk_mapped)
open ProverX64V3Clmul.Shim.StartK (startWrites)

section
variable [Host] {c : Call} {k : Nat} {m1 d m2 : MachineData} {σ : RtState} {t t2 : Option GPowHdr} {q : BitVec 64}

/-- **The process at the call of `cpu::execute::execute`**, from the state `d` at `start`'s return, with the kept memory `M`. -/
structure Carried (c : Call) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (d m2 : MachineData) (t2 : Option GPowHdr) : Prop where
  kept : Kept c σ M t2 m2
  back : ∀ q, KeptByte σ c.tb M t2 q → KeptByte σ c.tb M t q
  same : ∀ q, ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → m2.dmem.get? q = d.dmem.get? q
  stack : ∀ q, scratchRet c.m c.n q → (m2.dmem.get? q).isSome ∧ ¬ σ.own q ∧ (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ KeptByte σ c.tb M t2 q ∧ ¬ InRegions execOnly.readOnly q
  rt : RtPre c.rt c.S σ m2
  down : ∀ q, scratchRet m2 c.S q → scratchRet c.m c.n q

/-- **A byte that the runtime can hand out in the call** is none of the call's objects, if the program had it at the entry. -/
theorem Free.off_call (hc : c.Legal) (h : Free c q) (hq : CallByte c.n 8 c.R c.buf c.cap c.m q) (h1 : (c.m.dmem.get? q).isSome) (h2 : ¬ c.σ.own q) : False := by
  rcases h with h | h | h
  · exact h2 h
  · exact ProverAsm.Runtime.not_none_of_some h1 h
  · exact hc.apart q hq (.inl h)

theorem carried (L : StartLeft c m1 d σ t) (hc : c.Legal) (X : Copied c k d m2) : ∃ t2, Carried c σ (withTables c.M d.dmem) t d m2 t2 := by
  have hrt := hc.run
  have g1 := hrt.1.1
  have g2 := hrt.1.2.1
  have hroom := hc.room.start
  have hS : c.S + entryFrame ≤ c.n := by unfold Call.S entryFrame at *; omega
  have hfr : entryFrame = 976 := rfl
  have stk : ∀ q, scratchRet c.m c.n q → (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q := fun q hq ↦ ⟨stackOk_mapped hrt.1 hq, hrt.2.2.2.1 q hq⟩
  have same : ∀ q, ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → m2.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
    rw [Sym.inRange_iff (by rw [toNat_sub_of_le g1]; omega), toNat_sub_of_le g1] at hq
    exact X.same q (by omega) (by omega)
  have sameS : ∀ q, ¬ scratchRet c.m c.n q → m2.dmem.get? q = d.dmem.get? q := fun q hq ↦ same q fun h ↦ hq (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  have hla := L.kept.run.2.1
  -- the stack at `start`'s return
  have s1 : ∀ q, scratchRet c.m c.n q → (d.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ L.mapped q (stk q hq).1 (stk q hq).2
  have s2 : ∀ q, scratchRet c.m c.n q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun q hq b hb hx ↦ by
    rcases L.kept.fresh b hb with h | h
    · exact Fragment.not_apart (hrt.2.2.1.2.2 b h).2.1 (by unfold NoWrap; rw [toNat_sub_of_le g1]; omega) hx hq (hc.live b h)
    · exact (h q hx).off_call hc (.inr (.inr (.inr hq))) (stk q hq).1 (stk q hq).2
  have s3 : ∀ q, scratchRet c.m c.n q → ¬ KeptByte σ c.tb (withTables c.M d.dmem) t q := fun q hq h ↦ by
    rcases L.kept.grow q h with h | h
    · exact hc.apart q (.inr (.inr (.inr hq))) h
    · exact h.off_call hc (.inr (.inr (.inr hq))) (stk q hq).1 (stk q hq).2
  have s4 : ∀ q, scratchRet c.m c.n q → ¬ InRegions execOnly.readOnly q := fun q hq ⟨r, hr, hx⟩ ↦ ((hc.execOnly.held r hr).2 q hx).2.2 (.inr (.inr (.inr hq)))
  have hlv : LiveApart σ m2.dmem := ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ X.kept _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩
  have hg := L.kept.run.2.2
  have hgs : GotSlots σ m2.dmem := ⟨fun l hl ↦ ⟨(hg.1 l hl).1.of_agree fun i hi ↦ sameS _ (hrt.2.2.2.2.2 l hl i hi), (hg.1 l hl).2⟩, hg.2⟩
  have hinv : c.rt.Inv σ m2.dmem := c.rt.inv_frame _ _ _ L.kept.run.1 fun q hq ↦ sameS q fun h ↦ (s1 q h).2 hq
  have hole : HoleUnmapped m2.dmem := fun q hq ↦ by
    have h0 := L.kept.state.hole q hq
    rwa [sameS q fun h ↦ ProverAsm.Runtime.not_none_of_some (s1 q h).1 h0]
  have kk : CallerKeeps c.rt σ c.tb (withTables c.M d.dmem) t d σ m2 := {
    quiet := ⟨⟨rfl, rfl⟩, hlv, fun q hq ↦ sameS q fun h ↦ hq.elim (s3 q h) (s4 q h), fun q hq ↦ (L.kept.state.kept hla hq).2, fun _ hb _ ↦ hb, fun _ hb ↦ .inl hb⟩
    hole := hole
    rt := ⟨hinv, hlv, hgs⟩ }
  obtain ⟨t2, K, hK⟩ := L.kept.state.keep hla hg kk
  have hrt' : RtPre c.rt c.n σ { c.m with dmem := d.dmem } :=
    ⟨⟨g1, g2, fun i hi ↦ (s1 _ (by
      have h := inRange_add (a := rspOf c.m - BitVec.ofNat 64 c.n) hi
      exact h)).1⟩, L.kept.run.1, hla, fun q hq ↦ (s1 q hq).2, hg, hrt.2.2.2.2.2⟩
  have hsp : rspOf m2 = rspOf c.m - BitVec.ofNat 64 entryFrame := X.rsp
  refine ⟨t2, ⟨⟨hinv, hlv, hgs⟩, K, L.kept.own, fun b hb hn ↦ ?_, L.kept.fresh, fun q hq ↦ L.kept.grow q (hK q hq)⟩, hK, same, fun q hq ↦ ⟨X.kept q (s1 q hq).1, (s1 q hq).2, s2 q hq, fun h ↦ s3 q hq (hK q h), s4 q hq⟩,
    X64.OutFrame.rtpre_callee hrt' hS hsp (NativeRustcX64.Kept.toRel X.kept) hinv hgs, fun q hq ↦ X64.OutFrame.scratchRet_callee hrt hS hsp hq⟩
  have h := L.kept.blocks b hb hn
  exact ⟨h.1, fun q hq hx ↦ h.2 q hq (hK q hx)⟩

/-- No byte of the image is on the entry's stack. -/
theorem Carried.img {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) {r : BitVec 64 × Nat} (hr : r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb) (hq : InRange r.1 r.2 q) : ¬ scratchRet c.m c.n q := fun h ↦
  (C.stack q h).2.2.2.1 (.inr ⟨r, hr, hq⟩)

/-- **The image at the call.** -/
theorem Carried.image {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) (hc : c.Legal) (hsi : ∀ q, InRange (reg m2 .rsi) 32 q → scratchRet c.m c.n q) : CallImage proveImageAll σ c.tb c.off c.S 0 (fun _ ↦ False) 0 0 m2 := by
  have off : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb, Mapped m2.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ c.S 0 (fun _ ↦ False) 0 0 m2 q := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := C.kept.state.image r hr
    refine ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2, ?_⟩⟩
    have hn := C.img hr hq
    rintro (h | h | h | h)
    · exact h
    · exact hn (hsi q h)
    · rw [Nat.zero_mul] at h
      exact Nat.not_lt_zero _ h
    · exact hn (C.down q h)
  exact ⟨hc.image.link, C.kept.state.file, C.kept.state.loader, {
    held := fun r hr ↦ off r (List.mem_append_left _ hr)
    cells := fun r hr ↦ off r (List.mem_append_right _ hr)
    cellsNoWrap := hc.image.held.cellsNoWrap
    cellsGot := hc.image.held.cellsGot
    cellsOff := hc.image.held.cellsOff
    cellsApart := hc.image.held.cellsApart }⟩

/-- **A byte shared at the call is not on the entry's stack.** -/
theorem Carried.held_off {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) (h : HeldMem σ (shared c M t2) q) : ¬ scratchRet c.m c.n q := fun hq ↦ by
  obtain ⟨-, -, h3, h4, -⟩ := C.stack q hq
  rcases h with ((h | h) | h) | ⟨b, hb, -, h⟩
  · exact h4 (.inl (.inl (.inl h)))
  · exact h4 (.inr (ExecuteExit.stat_img h))
  · exact h4 (.inl (.inl (.inr h)))
  · exact h3 b hb h

/-- The pool is not set up at the call, if it is not at the entry. -/
theorem Carried.threads (L : StartLeft c m1 d σ t) (hc : c.Legal) {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) : ThreadsStep c.σ σ c.m m2 := by
  have T : SameThreads c.σ σ := L.post.1.2.2.2.2.2.2
  refine ⟨congrFun T.1 0, fun hu ↦ ⟨T, fun hu' ↦ hu (hu'.of_agree fun i hi ↦ ?_)⟩⟩
  have hx : InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_add (by omega)
  have hw := stat_image (stat_ready (tb := c.tb) (l := (poolLabel, 16)) (by decide +kernel) hx)
  obtain ⟨⟨h1, h2, -⟩, -⟩ := writable_facts hc.image hw
  have him := ExecuteExit.stat_img (stat_ready (tb := c.tb) (l := (poolLabel, 16)) (by decide +kernel) hx)
  have hk : ∀ {q}, CallByte c.n 8 c.R c.buf c.cap c.m q → q = addrOf poolLabel + BitVec.ofNat 64 8 + BitVec.ofNat 64 i → False := fun h e ↦ hc.apart _ h (.inr (e ▸ him))
  have hn : ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n (addrOf poolLabel + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := fun h ↦ hk (.inr (.inr (.inr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))))) rfl
  refine ((C.same _ hn).trans (L.same _ h1 h2 (off_written hc.image (a := .static (poolLabel, 16)) (by decide +kernel) (by decide +kernel) hx) hn fun h ↦ hk (.inr (.inl ?_)) rfl)).symm
  obtain ⟨j, hj, e⟩ := range_offset h
  rw [e, at', ProverAsm.Runtime.add_ofNat_add]
  exact inRange_add (by omega)

/-- **The names of the shared memory hold at the call.** -/
theorem Carried.shared (L : StartLeft c m1 d σ t) (hc : c.Legal) {M : BitVec 64 → Prop} (C : Carried c σ M t d m2 t2) (I : CallImage proveImageAll σ c.tb c.off c.S 0 (fun _ ↦ False) 0 0 m2) :
    (readyVocab c.tb c.cell c.off c.σ c.m).Sh.At σ m2.dmem (ExecuteJoin.shared c M t2) :=
  ready_since (readyVocab_entry I { C.kept.state.ready with table := C.kept.state.table, tableApart := C.kept.state.tableApart } C.kept.state.safe C.kept.state.map C.kept.run.2.1 C.kept.run.2.2 rfl) (C.threads L hc)

end

end ProverX64V3Clmul.Shim.ExecuteJoin
