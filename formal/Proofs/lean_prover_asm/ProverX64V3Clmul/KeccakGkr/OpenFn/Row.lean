import ProverX64V3Clmul.KeccakGkr.OpenFn.Join
import ProverX64V3Clmul.KeccakGkr.OpenFn.Entry
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroAdd
import ProverAsm.Heavy

/-!
# The rows C9.16 and C9.17 from the cuts of the proof (x86-64)

- `Body.kept`, `Body.transcript`: what each cut has of the call is the row's `OpenKept` and `OpenTranscript`;
- `OpenRefused.row`: a refused allocation is the row's one other end;
- `RoundCut.rowsHeld`, `StepPt.held`, `SplitW.at_`, `SlotCut.held`: the values at the cuts, in the words of the rows;
- `open_steps_row`: both parts of C9.16;
- `open_slots_row`: the three parts of C9.17.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (PsHeap psSize Region VecHdr)
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.Mle.FillTab (Disp)
open ProverX64V3Clmul.KeccakGkr.Prove (drive openSym vecBlock)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first)
open ProverX64V3Clmul.KeccakGkr.Rows (OpenCall OpenEntry OpenKept OpenTranscript RowsHeld StepPoint SlotsHeld SplitAt BufHeld opf openStack)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr

set_option Elab.async false


section
variable [Kraken.Labels] {rt : Runtime} {S S0 off : Nat} {tb cell : BitVec 64} {a : OpenCall} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {bl own : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}

/-- **What each cut has of the call is the row's `OpenKept`**, the held blocks the proof's and the frame's. -/
theorem Body.kept (h : OpenEntry rt S tb cell off a m0) (hS : openStack S0 ≤ S) (hB : Body (a.toCall rt S m0) lines bl sp pf pv σc m) : OpenKept rt S tb a m0 σc lines (pv.block 1 ++ bl) m := by
  have he := h.entry hS
  have R := hB.run
  have hthr := he.disp.thr
  have hblk : ∀ b ∈ pv.block 1, b ∈ (hT (a.toCall rt S m0) pv).blocks := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  have hrt : ∀ {p : BitVec 64}, Prov (a.toCall rt S m0) p → RtMem a.σ a.X.T a.lines m0.dmem p ∨ InRegions a.takes p := fun h ↦
    h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr h))) .inr
  refine ⟨hB.rsp, hB.df, hB.saved, R.ret, ⟨R.frame.rtAt, fun b hb h1 h2 ↦ ?_, R.ready he h.ready, fun q hq ↦ ?_, fun i hi p hp ↦ hrt (R.linesFrom i hi p hp), fun b hb hnb p hp ↦ hrt (R.newLive b hb hnb p hp),
    fun p hp ↦ ?_, R.frame.threads⟩, ?_, R.hole, fun p hp ↦ R.frame.2.2.2.1 p fun hc ↦ hp ?_, ?_⟩
  · refine R.keep b hb (he.rt.2.2.1.2.2 b hb).2.2.2.2.1 h2 fun i hi e ↦ h1 ?_
    rw [e]
    exact List.mem_map_of_mem (f := fun i ↦ lineBlock (a.lines i)) (List.mem_range.mpr hi)
  · by_cases hT : 2 ≤ a.X.T
    · exact poolMem_thr (sc := ⟨a.X.tbs, a.X.off, a.lines⟩) hT (R.since hT) hq
    · exact absurd hq.1 hT
  · rcases R.frame.2.2.2.2.1 p hp with h' | h' | ⟨i, hi, h'⟩ | ⟨b, hb, h'⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun i ↦ lineBlock (a.lines i)) (List.mem_range.mpr hi)), h'⟩)
    · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h'⟩)
  · have := R.disp.pub.inTask
    rw [show (a.toCall rt S m0).X = a.X from rfl, h.inTask] at this
    exact this
  · rcases hc with h' | (h' | h' | h' | h') | (⟨i, hi, h'⟩ | ⟨b, hb, h'⟩) | h'
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inl h')
    · exact .inr (.inr ⟨_, List.mem_cons_self .., h'⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h'⟩)
    · rcases h' with ⟨hT, h' | h'⟩ | h' | h'
      · exact .inl (.inr (.inr (.inr (.inl (.inl h')))))
      · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, (Disp.late_iff hthr).mp h'⟩)))))
      · exact .inr (.inl (by rw [← h.inTask]; exact h'))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨_, h'.choose_spec.1, .inr h'.choose_spec.2⟩)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h'⟩)))))
    · exact .inr (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), h'⟩)
    · exact .inl (.inr (.inr (.inl h')))
  · have hlive : ∀ b ∈ pv.block 1 ++ bl, b ∈ σc.live := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ R.psLive b (hblk b hb)) fun hb ↦ (R.blocks b hb).1
    have hoff : ∀ b ∈ pv.block 1 ++ bl, ∀ p, InRange b.1 b.2 p → ¬scratchRet m0 S p := fun b hb p hp ↦
      (List.mem_append.mp hb).elim (fun hb hs ↦ R.obj_ps he (.inl hs) (.inr ⟨b, hblk b hb, hp⟩)) fun hb ↦ (R.block_off he hb hp).1
    refine ⟨hlive, List.pairwise_append.mpr ⟨?_, R.blApart, fun b hb b' hb' ↦ ?_⟩, fun b hb ↦ ⟨(R.frame.2.2.1.2.2 b (hlive b hb)).2.1, ?_⟩⟩
    · unfold VecHdr.block; split
      · exact .nil
      · exact List.pairwise_singleton ..
    · refine (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ R.frame.2.2.1.2.1 _ (R.psLive b (hblk b hb)) _ (R.blocks b' hb').1 fun e ↦ ?_)
      exact (R.blOff b' hb' b'.1 (inRange_first (R.blocks b' hb').2.1)).2.2 ⟨b, hblk b hb, by rw [e]; exact inRange_first (R.blocks b' hb').2.1⟩
    · obtain ⟨-, h2, h3, -, -⟩ := he.rsp_toNat
      have hn := (R.frame.2.2.1.2.2 b (hlive b hb))
      refine ProveLayer.apart_of_off (a := rspOf m0 - BitVec.ofNat 64 S) (n := S + 8) ?_ hn.2.1 (by omega) hn.2.2.2.2.1 fun q hq hin ↦ hoff b hb q hin hq
      have h1 := he.stack.1
      unfold NoWrap
      have : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := h3
      show (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64
      change S ≤ (rspOf m0).toNat at h1
      change (rspOf m0).toNat + 8 ≤ 2 ^ 64 at h2
      omega

/-- **The row's transcript.** -/
theorem Body.transcript (hB : Body (a.toCall rt S m0) lines bl sp pf pv σc m) : OpenTranscript (pv.block 1 ++ bl) σc a m0 sp pf m := ⟨pv, hB.run.ps, fun _ hb ↦ List.mem_append_left _ hb⟩

/-! ## The values -/

omit [Kraken.Labels] in
theorem opf_add (m0 : MachineData) (o j : Nat) : opf m0 o + BitVec.ofNat 64 j = opf m0 (o + j) := by unfold opf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
/-- A `Vec` in the frame, its buffer held. -/
theorem vec_held {o cap : Nat} {p : BitVec 64} {xs : List E} (h1 : WordAt m.dmem (opf m0 o) 8 cap) (h2 : WordAt m.dmem (opf m0 (o + 8)) 8 p.toNat) (h3 : WordAt m.dmem (opf m0 (o + 16)) 8 xs.length) (hle : xs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hp : p ≠ 0 ∧ p.toNat % 8 = 0) (hx : EsAt m.dmem p xs) (hb : cap = 0 ∨ (p, 24 * cap) ∈ own) : VecHeld own m.dmem (opf m0 o) xs := by
  refine ⟨p, ⟨⟨cap, ProveLayer.Round.usize_word h1, ?_, ?_, hle, hcap, hp⟩, hx⟩, hb.imp (fun e ↦ by omega) fun hb ↦ ⟨_, hb, rfl, Nat.mul_le_mul_left 24 hle⟩⟩
  · have h := ProveLayer.Round.usize_word h2
    rwa [← opf_add m0 o 8] at h
  · have h := ProveLayer.Round.usize_word h3
    rwa [← opf_add m0 o 16] at h

omit [Kraken.Labels] in
/-- The steps' point, its buffer held. -/
theorem StepPt.held {c : OCall} {ptP : BitVec 64} {rs : List E} (h : StepPt c ptP rs m) (hl : rs.length = c.nv) (hb : (ptP, 24 * c.nv) ∈ own) : StepPoint own c.m0 rs m :=
  ⟨ptP, h.ptr, by rw [hl]; exact h.len, .inr ⟨_, hb, rfl, by rw [hl]⟩, h.vals⟩

omit [Kraken.Labels] in
/-- A scalar in two parts of the frame. -/
theorem SplitW.at_ {c : OCall} {lo hi : Nat} {e : E} (h : SplitW c m lo hi e) : SplitAt m.dmem (opf c.m0 lo) (opf c.m0 hi) e :=
  ⟨h.1, by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, opf_add]; exact h.2.1, h.2.2⟩

/-- **The values at the start of a round over the step.** -/
theorem RoundCut.rowsHeld {c : OCall} {r : Nat} {P : StepPtrs} {x : StepState} (H : RoundCut c r lines P x sp pf pv σc m) (hal : P.ptP.toNat % 8 = 0) : RowsHeld (pv.block 1 ++ P.blocks c (2 ^ (c.nv - r))) c.m0 (2 ^ (c.nv - r)) x m := by
  have R := H.body.run
  have hx : x.rs.length = r := openSteps_length H.drive
  have hlt := H.lt
  have mp : (P.ptP, 24 * c.nv) ∈ P.blocks c (2 ^ (c.nv - r)) := by simp [StepPtrs.blocks]
  have mr : (P.rwP, 96 * 2 ^ (c.nv - r)) ∈ P.blocks c (2 ^ (c.nv - r)) := by simp [StepPtrs.blocks]
  obtain ⟨-, n1, n2, n3, -⟩ := R.frame.2.2.1.2.2 _ (R.blocks _ mp).1
  have n3 : 24 * c.nv < 2 ^ 56 := n3
  refine ⟨H.wordsB.gamma, vec_held H.point.1 H.point.2.1 (by rw [hx]; exact H.point.2.2) (by omega) (by omega) ⟨n2, hal⟩ H.pointAt (.inr (List.mem_append_right _ mp)), H.r13, P.rwP, H.rows, .inr ⟨_, List.mem_append_right _ mr, rfl, ?_⟩, H.rowsAt⟩
  have : (x.rows (2 ^ (c.nv - r))).length = 2 ^ (c.nv - r) * 4 := by simp [StepState.rows, List.length_flatMap]
  show 24 * _ ≤ 96 * 2 ^ (c.nv - r)
  omega

omit [Kraken.Labels] in
/-- **The row's data of the opening is the proof's**: the equality table is that of the instance point. -/
theorem input_eq (h : a.moved.eq = LeanVM.Prover.eqTable a.inst) : (a.toCall rt S m0).input = a.input := by
  show OpenInput.mk _ _ _ a.moved.eq _ _ = _
  rw [h]
  rfl

/-- **The values at the start of a round over the slot.** -/
theorem SlotCut.held {c : OCall} {r : Nat} {P : SlotPtrs} {x : SlotState} (H : SlotCut c r lines P x sp pf pv σc m) : SlotsHeld (pv.block 1 ++ P.blocks c) c.m0 (2 ^ (6 - r)) x m := by
  obtain ⟨h1, h2⟩ := openSlots_length H.drive
  have hb : ∀ b ∈ P.blocks c, b ∈ pv.block 1 ++ P.blocks c := fun _ h ↦ List.mem_append_right _ h
  have hr := H.lt
  obtain ⟨_, _, T⟩ := slotTabs (by omega) H.drive
  have l1 : (x.slotSlices (2 ^ (6 - r))).length = 64 * 2 ^ (6 - r) := by rw [T.slices_eq, Array.length_toList, T.sa]
  have l2 : (x.slotWeights (2 ^ (6 - r))).length = 64 * 2 ^ (6 - r) := by rw [T.weights_eq, Array.length_toList, T.sb]
  refine ⟨H.r13, ⟨.inr ⟨vecBlock P.slices, hb _ (by simp [SlotPtrs.blocks]), H.r14.symm, ?_⟩, by rw [H.r14]; exact H.slices⟩, H.r12, ⟨.inr ⟨vecBlock P.weights, hb _ (by simp [SlotPtrs.blocks]), H.rax.symm, ?_⟩, by rw [H.rax]; exact H.weights⟩,
    vec_held H.point.1 H.point.2.1 (by rw [h2]; exact H.point.2.2) (by rw [h2]; exact H.pointCap.1) (Nat.lt_trans H.pointCap.2 (by decide)) H.pointOk H.pointAt ?_, H.stepPt.held h1 (hb _ (by simp [SlotPtrs.blocks]))⟩
  · rw [l1]; exact Nat.mul_le_mul_left 24 H.caps.1
  · rw [l2]; exact Nat.mul_le_mul_left 24 H.caps.2
  · refine or_iff_not_imp_left.mpr fun h0 ↦ hb _ ?_
    unfold SlotPtrs.blocks
    rw [ite_eq_right h0]
    simp [vecBlock]

end

section
variable [Host] {rt : Runtime} {S S0 Sw off k : Nat} {tb cell : BitVec 64} {a : OpenCall} {m0 : MachineData} {c : OCall} {s0 st : MachineState}

/-- **A refused allocation on a run from the entry is the row's other end.** -/
theorem OpenRefused.row (L : OpenLibs S0 k c) (h0 : s0.pc = Kraken.label! openSym) (hr : Reaches s0 st) (h : OpenRefused k s0 st) : Rows.OpenRefused k s0 st := by
  rcases h with h | ⟨calls, hc, h⟩
  · obtain ⟨kf, kn, kg, ks, _, B⟩ := L.start
    have J := B.jobs
    exact ⟨_, ⟨[kf, kn, kg, ks], .cons J.folds (.cons J.new (.cons J.grow (.cons J.slices .nil))), rfl⟩, h.withDisps rfl _⟩
  · exact ⟨calls, hc, .claim (List.mem_singleton_self _) (.refl _) h0 hr h⟩

/-- A piece from the entry, with the row's other end. -/
theorem OpenLibs.toRow (L : OpenLibs S0 k c) (h0 : s0.pc = Kraken.label! openSym) {A B : MachineState → Prop} (h : Eventually (step1 Host.exe) (OutL k s0 A) s0) (hA : ∀ st, A st → B st) :
    Eventually (step1 Host.exe) (fun st ↦ B st ∨ Rows.OpenRefused k s0 st) s0 :=
  (eventually_reaches h).mono fun st ⟨h, hr⟩ ↦ h.imp (hA st) fun h ↦ h.row L h0 hr

/-- The premises at a row's call. -/
theorem openCtx_row (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed openCode k) (hS : openStack S0 ≤ S) (hb : rt.budget = S0) (h : OpenEntry rt S tb cell off a m0) : OpenCtx S0 Sw tb cell off k (a.toCall rt S m0) :=
  ⟨hB, hO, hp, hS, hb, h.thread, h.entry hS⟩

/-- **The two cuts of C9.16**, each from the entry of `open`, or an allocation was refused. -/
theorem open_steps_row (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed openCode k) (hS : openStack S0 ≤ S) (hb : rt.budget = S0) (h : OpenEntry rt S tb cell off a m0) :
    (∀ r < a.rounds, Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! ".LOpenOpen_208" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
      drive (a.input.openSteps r) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ RowsHeld own m0 (2 ^ (a.rounds - r)) x st.data) ∨ Rows.OpenRefused k ⟨m0, Kraken.label! openSym⟩ st) ⟨m0, Kraken.label! openSym⟩) ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! ".LOpenOpen_303" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
      drive (a.input.openSteps a.rounds) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ EsAt st.data.dmem (opf m0 736) [x.gamma] ∧ StepPoint own m0 x.rs st.data ∧
      SplitAt st.data.dmem (opf m0 64) (opf m0 168) ((x.rows 1).getD 0 0) ∧ SplitAt st.data.dmem (opf m0 240) (opf m0 568) ((x.rows 1).getD 1 0)) ∨ Rows.OpenRefused k ⟨m0, Kraken.label! openSym⟩ st) ⟨m0, Kraken.label! openSym⟩ := by
  have C := openCtx_row hB hO hp hS hb h
  have L := C.libs
  have hin : (a.toCall rt S m0).input = a.input := input_eq h.eq
  have h208 : Kraken.label! ".LOpenOpen_208" = Host.addrOf (k + 1224) := hp.label (j := 1224) (by decide +kernel)
  have h303 : Kraken.label! ".LOpenOpen_303" = Host.addrOf (k + 1883) := hp.label (j := 1883) (by decide +kernel)
  have hpc : Kraken.label! openSym = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  refine ⟨fun r hr ↦ L.toRow rfl (L.toRound C.entry hr rfl hpc) fun st ⟨p, lines, P, x, sp, pf, pv, σ, hal, H⟩ ↦ ⟨p.trans h208.symm, σ, lines, _, x, sp, pf, H.body.kept h hS, hin ▸ H.drive, H.body.transcript, H.rowsHeld hal⟩,
    L.toRow rfl (L.toSteps C.entry rfl hpc) fun st ⟨p, lines, inP, ptP, x, sp, pf, pv, σ, H⟩ ↦ ⟨p.trans h303.symm, σ, lines, _, x, sp, pf, H.body.kept h hS, hin ▸ H.drive, H.body.transcript, H.wordsB.gamma,
      H.point.held (openSteps_length H.drive) (List.mem_append_right _ (by simp)), H.onInputs.at_, H.onInstance.at_⟩⟩

/-- **The three cuts of C9.17**, each from the entry of `open`, or an allocation was refused. -/
theorem open_slots_row (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed openCode k) (hS : openStack S0 ≤ S) (hb : rt.budget = S0) (h : OpenEntry rt S tb cell off a m0) :
    (∀ r < 6, Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! ".LOpenOpen_426" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
      drive (a.input.openSlots r) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ SlotsHeld own m0 (2 ^ (6 - r)) x st.data) ∨ Rows.OpenRefused k ⟨m0, Kraken.label! openSym⟩ st) ⟨m0, Kraken.label! openSym⟩) ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! ".LOpenOpen_446" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
      drive (a.input.openSlots 6) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧
      reg st.data .r13 = 64 ∧ BufHeld own st.data.dmem (reg st.data .r14) x.slices ∧ reg st.data .rbp = BitVec.ofNat 64 x.rs.length ∧ BufHeld own st.data.dmem (reg st.data .r12) x.rs ∧ StepPoint own m0 x.steps.rs st.data) ∨
      Rows.OpenRefused k ⟨m0, Kraken.label! openSym⟩ st) ⟨m0, Kraken.label! openSym⟩ ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      Prove.OpenKPost rt S a.σ a.X a.lines a.shape a.col a.claim a.moved a.sponge a.proof a.openings a.heap m0 st.data) ∨ Rows.OpenRefused k ⟨m0, Kraken.label! openSym⟩ st) ⟨m0, Kraken.label! openSym⟩ := by
  have C := openCtx_row hB hO hp hS hb h
  have L := C.libs
  have hin : (a.toCall rt S m0).input = a.input := input_eq h.eq
  have h426 : Kraken.label! ".LOpenOpen_426" = Host.addrOf (k + 2748) := hp.label (j := 2748) (by decide +kernel)
  have h446 : Kraken.label! ".LOpenOpen_446" = Host.addrOf (k + 3058) := hp.label (j := 3058) (by decide +kernel)
  have hpc : Kraken.label! openSym = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  refine ⟨fun r hr ↦ L.toRow rfl (L.toSlot C.entry hr rfl hpc) fun st ⟨p, lines, P, x, sp, pf, pv, σ, H⟩ ↦ ⟨p.trans h426.symm, σ, lines, _, x, sp, pf, H.body.kept h hS, hin ▸ H.drive, H.body.transcript, H.held⟩,
    L.toRow rfl (L.toSlots C.entry rfl hpc) fun st ⟨p, lines, P, x, sp, pf, pv, σ, H⟩ ↦ ?_, L.toRow rfl (L.run C.entry rfl hpc) fun st h ↦ h⟩
  obtain ⟨h1, h2⟩ := openSlots_length H.drive
  have hm : ∀ b ∈ P.blocks (a.toCall rt S m0), b ∈ pv.block 1 ++ P.blocks (a.toCall rt S m0) := fun _ h ↦ List.mem_append_right _ h
  refine ⟨p.trans h446.symm, σ, lines, _, x, sp, pf, H.body.kept h hS, hin ▸ H.drive, H.body.transcript, H.r13, ⟨.inr ⟨vecBlock P.slices, hm _ (by simp [SlotPtrs.blocks]), H.r14.symm, ?_⟩, by rw [H.r14]; exact H.slices⟩,
    by rw [h2]; exact H.rbp, ⟨.inr ⟨vecBlock P.point, hm _ ?_, H.r12.symm, ?_⟩, by rw [H.r12]; exact H.pointAt⟩, H.stepPt.held h1 (hm _ (by simp [SlotPtrs.blocks]))⟩
  · obtain ⟨_, _, T⟩ := slotTabs (Nat.le_refl 6) H.drive
    rw [T.last, Array.length_toList, T.sa]; exact Nat.mul_le_mul_left 24 H.slLen
  · have := H.pointCap.1
    unfold SlotPtrs.blocks
    rw [ite_eq_right (show ¬P.point.2 = 0 by omega)]
    simp
  · rw [h2]; exact Nat.mul_le_mul_left 24 H.pointCap.1

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.open_steps_row
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.open_slots_row
