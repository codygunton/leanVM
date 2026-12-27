module

public import ProverAsm.Commit.X64.Keep.FirstOff
public import ProverAsm.Commit.X64.Keep.ImagePlaced
import ProverAsm.Heavy

/-!
# What `absorb` only reads, at a call after the commitment's start

`absorb`'s precondition asks its tables, the `call_mut` slot for `Once::call` and the GOT slot of `__errno_location`
(`sinkRo`). The image and `CommitPre` place them at the commitment's start `m0`. This module gives them at a later call.

- `RoKept`: at the call `d`, with the runtime at `σ` and `Sr` bytes of stack, each byte of `sinkRo` is the start's, is
  data memory, and is not of the callee's stack and not of the runtime.
- `RoKept.of_frag`: at a call from the fragment's own frame. `RoKept.step`: at a deeper call.
- `RoKept.tables`, `RoKept.claimSlot`, `RoKept.regions`, `RoKept.errno`: `AbsorbPre`'s clauses on these objects.
- `ro_apart`: a part of a frame slot, such as the builder or its `Once` word, is apart from them.

The caller gives the rest: the stack, the direction flag, the runtime, and that the rows and the builder's buffers are
apart from these objects. The GOT slots of `memcpy`, `memset` and `calloc` are in `RtPre`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a call finds of `sinkRo`.** -/
structure RoKept (m0 : MachineData) (σ : RtState) (Sr : Nat) (d : MachineData) : Prop where
  same : ∀ q, InRegions sinkRo q → d.dmem.get? q = m0.dmem.get? q
  mapped : ∀ q, InRegions sinkRo q → (d.dmem.get? q).isSome
  stack : ∀ q, InRegions sinkRo q → ¬ scratchRet d Sr q
  own : ∀ q, InRegions sinkRo q → ¬ σ.own q

/-- **At a deeper call `d'`**: the bytes did not change since `d`, the callee's stack is in the caller's, and the
runtime took only memory that was not data memory at `d`. -/
theorem RoKept.step {m0 d d' : MachineData} {σ σ' : RtState} {Sr Sr' : Nat} (h : RoKept m0 σ Sr d)
    (hs : ∀ q, InRegions sinkRo q → d'.dmem.get? q = d.dmem.get? q)
    (hstk : ∀ q, scratchRet d' Sr' q → scratchRet d Sr q)
    (ho : ∀ q, InRegions sinkRo q → σ'.own q → σ.own q ∨ (d.dmem.get? q).isNone) : RoKept m0 σ' Sr' d' where
  same q hq := (hs q hq).trans (h.same q hq)
  mapped q hq := by rw [hs q hq]; exact h.mapped q hq
  stack q hq hx := h.stack q hq (hstk q hx)
  own q hq hx := (ho q hq hx).elim (h.own q hq) fun hn => by
    have := h.mapped q hq
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- The objects of `sinkRo` are among the read regions. -/
theorem sinkRo_read {m0 : MachineData} {r : BitVec 64 × Nat} (hr : r ∈ sinkRo) : r ∈ readRegions m0 := by
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · refine List.mem_append_right _ ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 d : MachineData}

/-! ## At the start -/

/-- **`absorb`'s tables at the start**: their bytes and places. `CommitPre` has the round constants, the image the
others. -/
theorem absorbTab_start (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {t : Label × List UInt8} (ht : t ∈ absorbTables) :
    ProverAsm.Statement.TableDataAt m0.dmem t ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length := by
  by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
  · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
        t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
    obtain rfl := hall t ht hl
    obtain ⟨-, -, -, -, -, -, -, -, -, hrc, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := id h
    have hm : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
      List.mem_append_right _ List.mem_cons_self
    refine ⟨⟨hrc, ?_⟩, ?_⟩
    · rw [show ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel = 1 by decide, Nat.mod_one]
    · show NoWrap _ ProverAsm.Statement.Keccak.rcBytes.length
      rw [rcBytes_length]; exact (hreg _ hm).1.1
  · exact ⟨(hI.link.tab t ht hl).1, (hI.link.tab t ht hl).2.1⟩

/-- Each object of `sinkRo` has a byte and does not wrap around. -/
theorem sinkRo_shape (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat} (hr : r ∈ sinkRo) :
    0 < r.2 ∧ NoWrap r.1 r.2 := by
  have hpos : ∀ t ∈ absorbTables, 0 < t.2.length := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨hpos t ht, (absorbTab_start hI h ht).2⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨-, -, -, -, -, -, -, -, hvt, -⟩ := id h
      refine ⟨Nat.succ_pos _, ?_⟩
      have h0 := hvt.2
      unfold NoWrap at h0
      show (addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut).toNat + 8 ≤ 2 ^ 64
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨Nat.succ_pos _, hI.link.errnoWrap⟩

/-- **A byte of `sinkRo` at the start**: data memory, not the runtime's, off the stack and the runtime's GOT slots. -/
theorem sinkRo_start (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions sinkRo q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratch m0 S q ∧ GotApart q 1 := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨hP, hs, hg⟩ := read_start h hS (hI.readStart h) hI.readGot (mem_readAddrs (sinkRo_read hr) hin)
  exact ⟨hP.2.1, hP.1, hs, hg⟩

/-- An object of `sinkRo` is apart from the runtime's GOT slots. -/
theorem sinkRo_got (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {r : BitVec 64 × Nat}
    (hr : r ∈ sinkRo) : GotApart r.1 r.2 := fun l hl i hi hin =>
  (sinkRo_start hI h hS ⟨r, hr, hin⟩).2.2.2 l hl i hi (inRange_one _)

/-! ## At a call -/

/-- **The bytes of `sinkRo` along the fragment** are the start's. -/
theorem sinkRo_same (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hf : FragSame S σ0 pool wp T sc m0 d) {q : BitVec 64} (hq : InRegions sinkRo q) :
    d.dmem.get? q = m0.dmem.get? q := by
  have hR := hI.readStart h
  have hm := (sinkRo_start hI h hS hq).1
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hro : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ roK :=
        List.mem_append_right _ List.mem_cons_self
      have hnw := (absorbTab_start hI h ht).2
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
      exact rodata_same h hS hf (.inr hro) (show i < 192 from rcBytes_length ▸ hi) hm
    · exact offStart_same h hf hm (hR.tab t ht hl _ hin).2
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact offStart_same h hf hm (hR.slot _ hin)
    · obtain rfl := List.mem_singleton.mp hr
      by_cases hT : 2 ≤ T
      · exact threadRo_same h hf hT (.inl (.inl ⟨"__errno_location", by decide, hin⟩))
      · exact offStart_same h hf hm (hR.errno (by omega) _ hin).2

/-- **At a call from the fragment's frame**, with `Sr + 8 ≤ S` bytes: the runtime owns only what it owned at the start
or what was not data memory then. -/
theorem RoKept.of_frag (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hf : FragSame S σ0 pool wp T sc m0 d) (hd : rspOf d = Fragment.fragBase m0)
    (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) : RoKept m0 σ Sr d := by
  have hS : 8 ≤ S := by omega
  have hstk : StackOk m0 S := h.2.2.2.1.1
  refine ⟨fun q hq => sinkRo_same hI h hS hf hq, fun q hq => ?_, fun q hq hx => ?_, fun q hq hx => ?_⟩
  · rw [sinkRo_same hI h hS hf hq]; exact (sinkRo_start hI h hS hq).1
  · refine (sinkRo_start hI h hS hq).2.2.1 ?_
    have h0 := hstk.1
    have hl := (rspOf m0).isLt
    have hb := Fragment.fragBase_toNat (m := m0) (by omega)
    have hsub := Fragment.sub_toNat h0
    have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
      rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
    unfold scratchRet at hx
    unfold scratch
    rw [inRange_iff (by rw [hsub']; omega), hsub'] at hx
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · rcases hσ q hx with hx | hx
    · exact (sinkRo_start hI h hS hq).2.1 hx
    · have hm := (sinkRo_start hI h hS hq).1
      unfold Unm at hx
      rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm

/-- An object of `sinkRo` is apart from the callee's stack. -/
theorem RoKept.offStack (hK : RoKept m0 σ Sr d) (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hstk : StackOk d Sr) {r : BitVec 64 × Nat}
    (hr : r ∈ sinkRo) : OffStack d Sr r.1 r.2 := by
  obtain ⟨hpos, hnw⟩ := sinkRo_shape hI h hr
  have h0 := hstk.1
  have h1 := hstk.2.1
  refine ⟨hnw, Fragment.apart_of_disjoint hpos (Nat.succ_pos _) hnw ?_ fun q hq => hK.stack q ⟨r, hr, hq⟩⟩
  unfold NoWrap
  rw [Fragment.sub_toNat h0]
  omega

/-- **`absorb`'s tables at the call.** -/
theorem RoKept.tables (hK : RoKept m0 σ Sr d) (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hstk : StackOk d Sr) :
    ProverAsm.Statement.TablesAt d Sr absorbTables := fun t ht => by
  have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ sinkRo :=
    List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  obtain ⟨hb, hnw⟩ := absorbTab_start hI h ht
  exact ⟨⟨fun i hi => (hK.same _ ⟨_, hr, Runtime.inRange_add hi⟩).trans (hb.1 i hi), hb.2⟩,
    fun i hi => hK.mapped _ ⟨_, hr, Runtime.inRange_add hi⟩, hnw, (hK.offStack hI h hstk hr).2⟩

/-- **The `call_mut` slot for `Once::call` at the call.** -/
theorem RoKept.claimSlot (hK : RoKept m0 σ Sr d)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : ClaimOnceVtableAt d.dmem := by
  obtain ⟨-, -, -, -, -, -, -, -, hvt, -⟩ := id h
  exact ⟨hvt.1.of_agree fun i hi => hK.same _
    ⟨claimOnceSlot, List.mem_append_right _ List.mem_cons_self, Runtime.inRange_add hi⟩, hvt.2⟩

/-- **The regions of the tables and of the `call_mut` slot at the call**: the last part of the list in `AbsorbPre`. -/
theorem RoKept.regions (hK : RoKept m0 σ Sr d) (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hstk : StackOk d Sr) :
    Regions σ d Sr (ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) := by
  refine ⟨fun r hr => ?_, hI.link.apart⟩
  have hr : r ∈ sinkRo := (List.mem_append.mp hr).elim (List.mem_append_left _) fun hr =>
    List.mem_append_right _ (List.mem_singleton.mp hr ▸ List.mem_cons_self)
  exact ⟨hK.offStack hI h hstk hr, fun i hi => hK.own _ ⟨r, hr, Runtime.inRange_add hi⟩, sinkRo_got hI h hS hr⟩

/-- **The GOT slot of `__errno_location` at the call**, which `Once::call` loads. -/
theorem RoKept.errno (hK : RoKept m0 σ Sr d) (hI : ImageSource S σ0 T cell sc m0) :
    OnceErrnoSlot Sr d ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i) := by
  have hr : ∀ i < 8, InRegions sinkRo (gotAddr "__errno_location" + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(gotAddr "__errno_location", 8), List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
      Runtime.inRange_add hi⟩
  exact ⟨⟨fun i hi => hK.mapped _ (hr i hi), hI.link.errnoWrap, fun i hi => hK.stack _ (hr i hi)⟩,
    fun i hi => hK.own _ (hr i hi)⟩

/-! ## The frame -/

/-- **A part `[w, w + k)` of the frame slot `o` is apart from each object of `sinkRo`.** -/
theorem ro_apart (hI : ImageSource S σ0 T cell sc m0)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n : Nat} (hm : (o, n) ∈ frameOffs) (hn : 0 < n)
    (hle : o + n ≤ 2888) {w : BitVec 64} {k : Nat} (hk : 0 < k) (hw : NoWrap w k)
    (hsub : ∀ q, InRange w k q → InRange (frameAt m0 o) n q) {r : BitVec 64 × Nat} (hr : r ∈ sinkRo) :
    Apart w k r.1 r.2 := by
  have hF := h.2.2.1
  have hR := hI.readStart h
  obtain ⟨hpos, hnw⟩ := sinkRo_shape hI h hr
  refine Fragment.apart_of_disjoint hk hpos hw hnw fun q hq hin => ?_
  have hq := hsub q hq
  have hfr : Fragment.InFrag m0 2888 q := hF.inFrag_slot hle hq
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
      have hin : InRange _ ProverAsm.Statement.Keccak.rcBytes.length q := hin
      rw [rcBytes_length] at hin
      exact hap q (slot_loc h hm le_rfl le_rfl hle hn hq) ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩
    · exact (hR.tab t ht hl _ hin).2.2.2.2.2 hfr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact (hR.slot _ hin).2.2.2.2 hfr
    · obtain rfl := List.mem_singleton.mp hr
      by_cases hT : 2 ≤ T
      · exact (errno_start h hT hin).2.2.2.2.2.1 hfr
      · exact (hR.errno (by omega) _ hin).2.2.2.2.2 hfr

end

end

#guard_axioms RoKept.step
#guard_axioms RoKept.of_frag
#guard_axioms RoKept.tables
#guard_axioms RoKept.claimSlot
#guard_axioms RoKept.regions
#guard_axioms RoKept.errno
#guard_axioms ro_apart

end ProverAsm.Commit.X64.Keep
