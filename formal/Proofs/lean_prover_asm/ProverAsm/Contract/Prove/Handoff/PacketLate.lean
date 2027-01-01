module

public import ProverAsm.Contract.Prove.Handoff.Defs
public import ProverAsm.Contract.Prove.EntryRest
public import ProverAsm.Contract.Prove.LeftHeld
public import ProverAsm.Contract.Prove.LeftCommit
public import ProverAsm.Contract.Prove.LateStart
import ProverAsm.Contract.Prove.LeftBuild
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ImageConst
import ProverAsm.Heavy

/-!
# What the commitment needs of the state after the trace's drop (2658)

`PacketAt.lateState`: the packet at 2658 and the ready state there with the memory that the process keeps (`RetainedAt.ready`) give `LateState`, the facts on the message, the pool, the scratches, the stack,
the frame and the image from which the preconditions of the commitment and of `ood_sample` follow. `PacketAt.oodStart` and `PacketAt.imageSource` are the two of these
preconditions that say nothing of the linked file beyond `CallImage`.

The parts:

- `not_shared_of`: when a byte is none that a dispatch or the pool's threads use;
- `inTask_regOk`: the dispatcher's `IN_TASK` byte is off the pool, the threads, the scratches, the stack and the heap;
- `commitSizes_of_packet`: the sizes of the stack that the build gives;
- `WideImage.callImage`: Prove's image at the state 118.

**One premise is not in the packet**: `hfix`, that the bytes that the image fixes are at 2658 as at 118. In the state that
the build's run and the drop reach it is the clause `same` of `EndAt.state.image`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (itR)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

section
variable [Kraken.Labels] {S T tlsOff : Nat} {σ : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches} {d : DataMem} {m : MachineData} {M : BitVec 64 → Prop} {q : BitVec 64}

/-- **A byte that a dispatch and the pool's threads do not use**: it is none of the pool's memory and of what the threads write late, not in the dispatcher's `WORKER_ID` and in none
of the statics whose values a call reads. -/
theorem not_shared_of (hP : PoolReady σ T pool wp cell sc d) (h1 : ¬ PoolLate σ pool wp T sc.tbs d q) (h2 : ¬ InRange cell 8 q) (h3 : ¬ ReadyByte q) :
    ¬ Shared σ T pool wp cell sc d q := by
  have hst : ∀ {l : Label × Nat} {n : Nat}, l ∈ readyStatics → n ≤ l.2 → ¬ InRange (addrOf l.1) n q := fun hl hn hx ↦ h3 ⟨_, hl, inRange_le hx hn⟩
  rintro ((h | h | h | h | h) | ⟨i, hi, ⟨hT, h0, hw, hx⟩ | hx⟩ | ⟨hT, hx⟩)
  · exact h1 (.inl h)
  · exact hst (l := (topologyLabel, 24)) (by simp [readyStatics]) (by decide) h
  · exact hst (l := (poolLabel, 16)) (by simp [readyStatics]) (by decide) h
  · exact h2 h
  · exact hst (l := (globalPanicCountLabel, 8)) (by simp [readyStatics]) (Nat.le_refl _) h
  · rw [((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 hw] at hx
    exact h1 (.inr ⟨hT, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩)
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hP.1.2.2.2.2.1] at h2
      exact h2 hx
    · exact h1 (.inr ⟨by omega, .inr ⟨i, h0, hi, hx⟩⟩)
  · exact h1 (.inr ⟨hT, .inl hx⟩)

omit [Kraken.Labels] in
/-- The callees' stack and the frame of 2888 bytes with its return slot are in one region. -/
theorem code_region (h : StackOk m S) (h8 : 8 ≤ S) (hnw : NoWrap (rspOf m) 2888) (hq : scratchRet m S q ∨ Fragment.InFrag m 2888 q) :
    InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) q := by
  rcases hq with hq | hq
  · exact inRange_le hq (by omega)
  · have h1 := h.1
    have e1 := Fragment.sub_toNat h1
    have e2 := Fragment.fragBase_toNat (m := m) (by omega)
    unfold NoWrap at hnw
    unfold Fragment.InFrag at hq
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    have hb : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 2888) ≤ 2 ^ 64 := by rw [e1, ← Nat.add_assoc, Nat.sub_add_cancel h1]; exact hnw
    exact (NativeRustcX64.Sym.inRange_iff hb).mpr ⟨by omega, by omega⟩

/-- **The dispatcher's `IN_TASK` byte**, for a pool that is ready: data memory off the runtime, the stack, the pool, the threads and the scratches, and in no live block. -/
theorem inTask_regOk (hO : ReadyOff σ tb cell tlsOff M m) (hI : ImageLink proveImageAll tb) (hdt : ScratchDtpoff tlsOff) (hP : PoolReady σ T pool wp cell sc m.dmem)
    (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem) (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff)
    (hst : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q) :
    RegOk S σ T pool wp cell sc m (itR sc) ∧ ∀ q, InRange (itR sc).1 1 q → ¬ Fragment.InFrag m 2888 q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  subst htb
  have hcell : (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ∈ proveImageAll.cells (sc.tbs 0) := List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩
  obtain ⟨hm, him⟩ := hO.image _ (List.mem_append_right _ hcell)
  have hsh : ∀ q, InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q → ¬ Shared σ T pool wp cell sc m.dmem q := fun q hq ↦ by
    refine not_shared_of hP ?_ ?_ ?_
    · rintro (h | ⟨hT, h⟩)
      · obtain ⟨b, hb, hx⟩ := poolMem_live (cold := none) hP h
        exact (him q hq).2 b hb hx
      · rw [BarFix.one hq] at h
        exact (hP.2.2.2.1 hT).1 h
    · rw [hP.1.2.2.2.2.1]
      exact hI.cellsApart _ proveImageAll_statics.inTask _ proveImageAll_statics.worker (by decide +kernel) q hq
    · rintro ⟨l, hl, hx⟩
      exact hI.cellsOff (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.mpr ⟨l, proveImageAll_statics.statics l hl, rfl⟩)) _ hcell q hx hq
  have hsc : ∀ q, InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q → ¬ InRegions (sc.regions T) q := fun q hq ⟨r, hr, hx⟩ ↦ by
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · dsimp only at hx
        rw [hoff, scratchCell_obj hdt] at hx
        exact hI.cellsApart _ proveImageAll_statics.scratch _ proveImageAll_statics.inTask (by decide +kernel) q hx hq
      · exact (hpl (by omega)).cells i h0 hi q hx (.inr (.inr (.inl (BarFix.one hq))))
    · obtain rfl := List.mem_singleton.mp hr
      exact (him q hq).2 _ (line_live (cold := none) hP hi hx) hx
  exact ⟨{
    pos := Nat.one_pos
    noWrap := hI.cellsNoWrap _ hcell
    got := hI.cellsGot _ hcell
    some := fun q hq ↦ BarFix.mapped hm hq
    own := fun q hq ↦ (him q hq).1
    stack := fun q hq ↦ (hst q hq).1
    shared := hsh
    scratch := hsc }, fun q hq ↦ ⟨(hst q hq).2, (him q hq).2⟩⟩

/-- **Prove's image at 118**, from the image's clauses there. -/
theorem WideImage.callImage (h : WideImage S σ tb tlsOff m) (hstk : StackOk m S) (h8 : 8 ≤ S) (hnw : NoWrap (rspOf m) 2888) :
    CallImage proveImageAll σ tb tlsOff 0 0 (fun _ ↦ False) 0 0 (imageM m) := by
  have key : ∀ r ∈ imageList tb, Mapped (imageM m).dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ 0 0 (fun _ ↦ False) 0 0 (imageM m) q := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := h.image r hr
    refine ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2, ?_⟩⟩
    have hf : ¬ InRange (rspOf m) 2888 q := fun hx ↦ h.imageOffFrame q ⟨r, hr, hq⟩ ⟨_, List.mem_singleton_self _, by
      have h1 := hstk.1
      have e1 := Fragment.sub_toNat h1
      unfold NoWrap at hnw
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
      have hb : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 2888) ≤ 2 ^ 64 := by rw [e1, ← Nat.add_assoc, Nat.sub_add_cancel h1]; exact hnw
      exact (NativeRustcX64.Sym.inRange_iff hb).mpr ⟨by omega, by omega⟩⟩
    rintro (hx | hx | hx | hx)
    · exact hx
    · rw [imageM_rsi] at hx
      exact hf (inRange_le hx (by decide))
    · unfold InRange at hx
      omega
    · unfold scratchRet at hx
      rw [imageM_rsp, BitVec.sub_zero] at hx
      exact hf (inRange_le hx (by decide))
  exact {
    link := h.link.link
    file := h.file
    loader := ⟨h.loader.got, h.loader.weak, h.loader.tls, h.loader.scratch, h.loader.cxa⟩
    held := {
      held := fun r hr ↦ key r (List.mem_append_left _ hr)
      cells := fun r hr ↦ key r (List.mem_append_right _ hr)
      cellsNoWrap := h.link.cellsNoWrap
      cellsGot := h.link.cellsGot
      cellsOff := h.link.cellsOff
      cellsApart := h.link.cellsApart } }

end

end

end ProverAsm.Contract.Prove.EntryImage

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (LateIn OodStart itR)
open ProverAsm.Commit.X64.Keep (ImageSource)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {hold freed : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut m' : MachineData} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness}

/-- **The sizes of the committed stack**: the packet's three words of the frame are the length, the lanes and the log of the stack that the model builds. -/
theorem commitSizes_of_packet (F : Entry rt S σ tb tlsOff x pi img steps hold a m)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) (h1 : frameWord m' 1840 = w.q.toList.length)
    (h2 : frameWord m' 1992 = a.layout.shape.mu) (h3 : frameWord m' 2000 = a.layout.shape.nLanes) : CommitSizes w.q.toList m' := by
  obtain ⟨chunk, hc, hw⟩ := hb
  obtain ⟨L, w', hL, hs, hw', hq⟩ := F.rows.build F.layout hc
  obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
  obtain ⟨h16, hl1, hl2⟩ := stack_bounds hL
  have emu : a.layout.shape.mu = L.stackLog := congrArg ProverAsm.Model.Witness.Columns.StackLayout.mu hs
  have en : a.layout.shape.nLanes = L.stackLanes := congrArg ProverAsm.Model.Witness.Columns.StackLayout.nLanes hs
  exact {
    len := h1
    words := by rw [h2, h3, Array.length_toList, hq, emu, en, Nat.shiftLeft_eq]
    logGe := by rw [h2, emu]; exact h16
    logLe := by rw [h2]; exact F.admitted
    lanesGe := by rw [h3, en]; exact hl1
    lanesLe := by rw [h3, en]; exact hl2 }

/-- **What the commitment and `ood_sample` need of the state at 2658** (and at 2656), from the packet and the ready state there with the memory that the process keeps. `hb`: the witness is the build's.
`hfix`: the bytes that the image fixes are as at 118. -/
theorem PacketAt.lateState (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m') (K : ReadyOff σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (W : WideImage S σ tb tlsOff m) (h8 : 8 ≤ S)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) :
    LateState rt (imageM m) S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList w.q.toList.length m' := by
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨hrsp, hdf, hrt, -, htb, hoff, -, hP, hpl, -, hF, hit, -, -, -, hhole, -, -, -, -, -, hmsg, -, hblk, -, hstk, -, hlate, hlen, hcap, hks, -, hmu, hlanes, hlive, -,
    hslots, -, -, -⟩ := P
  have hnw := hF.2.1
  -- the image and the thread's variables are off the stack and the frame
  have hcode : ∀ q, InRegions (imageList tb) q → ¬ scratchRet m' S q ∧ ¬ Fragment.InFrag m' 2888 q := fun q hq ↦ by
    have key : ¬ (scratchRet m' S q ∨ Fragment.InFrag m' 2888 q) := fun hx ↦ by
      have h1 := code_region hrt.1 h8 hnw hx
      rw [hrsp] at h1
      exact W.imageOffFrame q hq ⟨_, List.mem_singleton_self _, h1⟩
    exact ⟨fun hx ↦ key (.inl hx), fun hx ↦ key (.inr hx)⟩
  have hT : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h⟩ := hP.1.1
    exact h
  have h136 : frameWord m' 136 = x.rho := by
    show wordOf m'.dmem (rspOf m' + BitVec.ofNat 64 136) 8 = _
    rw [hrsp, ← F.rate.1]
    exact (hslots (frameAt m 136, 8, (reg m .r13).toNat) (by simp [proveBuildLoc])).2
  have hblk' : (proveCommitLoc.msg m', 8 * w.q.toList.length) ∈ σ'.live := by rw [hmsg, hcap]; exact hblk
  exact {
    rt := hrt
    eight := h8
    df := hdf
    align := by rw [hrsp]; exact F.align
    ready := hP
    frame := hF
    image := {
      same := hfix
      heap := fun q ⟨r, hr, hq⟩ ↦ (K.image r (List.mem_append_left _ (List.mem_append_left _ hr))).2 q hq
      stack := fun q ⟨r, hr, hq⟩ ↦
        have h := hcode q ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩
        ⟨fun hx ↦ h.1 (inRange_le hx (Nat.le_add_right _ _)), h.2⟩
      workers := fun i hi q ht ⟨r, hr, hq⟩ ↦ (K.safe q (.inl (ht.elim (fun h ↦ .inr (.inl (cell_regions hi h))) fun h ↦ .inr (.inr (.inl ⟨i, hi, h⟩))))).2.2
        ⟨r, List.mem_append_left _ hr, hq⟩ }
    hole := hhole
    inTask := by rw [htb]; exact hit
    itOk := inTask_regOk K W.link W.loader.scratch hP hpl htb hoff fun q hq ↦
      hcode q ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩), hq⟩
    live := hlive
    rate := by rw [h136]; exact F.rate.2
    sizes := commitSizes_of_packet F hb hlen hmu hlanes
    ks := by rw [hmsg]; exact hks
    capLe := Nat.le_refl _
    block := hblk'
    off := fun q hq ↦ by
      have hq' := hq
      rw [hmsg, hcap] at hq'
      refine ⟨Fragment.not_scratchRet_of_offStack hrt.1 hstk hq', not_shared_of hP (hlate q hq').1 (fun hx ↦ ?_) (fun ⟨l, hl, hx⟩ ↦ ?_),
        fun ⟨r, hr, hx⟩ ↦ (hlate q hq').2 ⟨r, List.mem_append_left _ hr, hx⟩⟩
      · rw [← htb] at hx
        exact tls_not_live hP hT (.inr (.inl hx)) hblk hq'
      · exact ((K.image _ (static_image (proveImageAll_statics.statics l hl))).2 q hx).2 _ hblk hq' }

/-- **`OodStart` at 2658.** -/
theorem PacketAt.oodStart (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m') (K : ReadyOff σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (W : WideImage S σ tb tlsOff m) (h8 : 8 ≤ S)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) :
    OodStart S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList m' := by
  have H := P.lateState K F W h8 hb hfix
  unfold PacketAt at P
  exact H.oodStart (W.callImage F.runtime.1 h8 F.frame.top) P.2.2.2.2.1

/-- **`ImageSource` at 2658**: the loaded image as the commitment's callees read it. -/
theorem PacketAt.imageSource (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m') (K : ReadyOff σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (W : WideImage S σ tb tlsOff m) (h8 : 8 ≤ S)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) :
    ImageSource S σ' T (tb + addrOf workerIdDtpoffLabel) sc m' := by
  have H := P.lateState K F W h8 hb hfix
  unfold PacketAt at P
  exact imageSource_of_held (W.callImage F.runtime.1 h8 F.frame.top) H.image P.2.2.2.2.1 P.2.2.2.2.2.1 rfl

end

#guard_axioms PacketAt.lateState
#guard_axioms PacketAt.oodStart
#guard_axioms PacketAt.imageSource

end ProverAsm.Contract.Prove.Handoff
