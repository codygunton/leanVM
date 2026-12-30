module

public import ProverX64V3Clmul.Execute.ExecOnce.Head
public import ProverX64V3Clmul.Execute.ExecOnce.Glue2
public import ProverAsm.Model.End.StartFacts
public import ProverAsm.Model.End.WitnessName
public import ProverAsm.Contract.Prove.ExecuteOnceShared
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the entry's facts from the precondition with the shared memory

`ExecuteOncePre` (`Contract/Prove/ExecuteOnceShared.lean`) has the shared memory `H`. The walk runs at the runtime that
owns it (`sharedRt`, `view`), where a dispatch writes the runtime's own memory only. Here are the walk's facts there:

- `onceCall`: the call, at that runtime;
- `OnceConsts Z σ0 m0`: the read-only data that the entry's part reads, at the start `m0` of the run: the message's
  template, the strings of `ExecError::new`, and `IN_TASK`'s `tls_index`. The loaded image gives it;
- `entry_of_shared`: `Entry`, `Entry1`, `Entry2` and `TlsIdx`, for a valid input.

A witness's name of length `0` may have any address: `NameArea`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Shim (CallerObjs WitnessIn)

@[expose] public section

variable [Kraken.Labels]

/-- **The call of `execute_once`** from `m` at the runtime that owns the shared memory, its callees with `S` bytes of
stack. -/
noncomputable def onceCall (V : ExecVocab) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop)
    (program : ProverAsm.Model.Shim.Program) (m : MachineData) : Call :=
  ⟨sharedRt rt V.Sh (fun _ ↦ False) (fun _ ↦ True), S, view σ H fun _ ↦ False, program.decoded.witness.map (·.1), program.decoded.mainFrame, m⟩

/-- The regions of read-only data that the entry's part reads. -/
def onceConstRegions : List Region :=
  (addrOf twiceTemplateLabel, twiceTemplateBytes.length) :: (addrOf inTaskTlsldLabel, 16) :: errConstRegions

/-- **The read-only data of the entry's part at the start `m0` of the run**: data memory that the run never writes
(`HeapByte`), and its bytes. -/
structure OnceConsts (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop where
  mapped : ∀ r ∈ onceConstRegions, Mapped m0.dmem r.1 r.2
  noWrap : ∀ r ∈ onceConstRegions, NoWrap r.1 r.2
  off : ∀ r ∈ onceConstRegions, ∀ q, InRange r.1 r.2 q → ¬ HeapByte Z σ0 m0 q
  tmpl : BytesAt m0.dmem (addrOf twiceTemplateLabel) twiceTemplateBytes
  err : ErrBytesAt m0.dmem
  tls : WordAt m0.dmem (addrOf inTaskTlsldLabel + 8#64) 8 0

end

public section

/-! ## Live blocks and address zero -/

/-- **Bytes that are each in a live block do not wrap around**: no live block has the byte at address zero. -/
theorem noWrap_of_live {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, ∃ b ∈ σ.live, InRange b.1 b.2 (a + BitVec.ofNat 64 i)) : NoWrap a n := by
  unfold NoWrap
  refine Classical.byContradiction fun hn ↦ ?_
  have ha := a.isLt
  obtain ⟨b, hb, hin⟩ := h (2 ^ 64 - a.toNat) (by omega)
  have h0 : a + BitVec.ofNat 64 (2 ^ 64 - a.toNat) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases Nat.eq_zero_or_pos a.toNat with h | h
    · rw [h]; decide
    · rw [Nat.mod_eq_of_lt (show 2 ^ 64 - a.toNat < 2 ^ 64 by omega), Nat.add_sub_cancel' (by omega)]
      decide
  rw [h0] at hin
  obtain ⟨-, hnw, hne, -, -, hlt⟩ := hl.2.2 b hb
  have hpos : 0 < b.1.toNat := Nat.pos_of_ne_zero fun h ↦ hne (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold InRange at hin
  rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hin
  omega

section
variable [Kraken.Labels] {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
  {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {seg : Bool}

/-- **Data memory off the runtime, the shared memory and the call's stack is an area of the entry.** -/
theorem area_of_bytes {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (h : ∀ i < n, (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ (view σ H fun _ ↦ False).own (a + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m (S + frameSize) (a + BitVec.ofNat 64 i)) : (onceCall V rt S σ H program m).fr.Area a n :=
  ⟨fun i hi ↦ (h i hi).1, hnw, apart_of_bytes (Nat.succ_pos _) hn fun i hi ↦ (h i hi).2.2,
    fun i hi ↦ (h i hi).2.1⟩

variable (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
include h

/-- An object of the call is an area. -/
theorem obj_area {o : Region} (ho : o ∈ onceWr m ++ onceRd m) (hn : 0 < o.2) :
    (onceCall V rt S σ H program m).fr.Area o.1 o.2 := by
  obtain ⟨h1, h2, h3⟩ := h.objs o ho
  exact area_of_bytes hn h2 fun i hi ↦ ⟨h1 i hi, fun hx ↦ hx.elim (h3 i hi).1 fun hx ↦
    (h.shared.2 _ (hx.resolve_right id)).2 o ho (inRange_add hi), (h3 i hi).2⟩

/-- A byte of a live block that has no byte of the shared memory is none of the runtime's at `sharedRt`. -/
theorem block_own {b : HeapBlock} (hb : b ∈ σ.live) (hm : ¬ Meets H b) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ (view σ H fun _ ↦ False).own q := by
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  exact fun hx ↦ hx.elim (h.rt.2.2.1.1 b hb i hi) fun hx ↦ free_off h.rt.2.2.1 hb hm hq (hx.resolve_right id)

/-- **A region that the run never writes is an area**, with its bytes of the start. -/
theorem const_area (hC : OnceConsts Z σ0 m0) {r : Region} (hr : r ∈ onceConstRegions) (hn : 0 < r.2) :
    (onceCall V rt S σ H program m).fr.Area r.1 r.2 ∧ ∀ i < r.2,
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  have hoff : ∀ i < r.2, ¬ HeapByte Z σ0 m0 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ hC.off r hr _ (inRange_add hi)
  have hs : ∀ i < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
    fun i hi ↦ h.run.1.same _ (hoff i hi)
  refine ⟨area_of_bytes hn (hC.noWrap r hr) fun i hi ↦ ⟨?_, fun hx ↦ ?_, fun hx ↦ hoff i hi (h.run.2 _ (.inl hx))⟩, hs⟩
  · rw [hs i hi]
    exact hC.mapped r hr i hi
  · exact hx.elim (fun hx ↦ hoff i hi (h.run.1.back (.inl hx))) fun hx ↦ hoff i hi (h.held _ (hx.resolve_right id))

/-- The bytes of the program: its 216 and its blocks. -/
theorem reads_off : ReadsOff (onceCall V rt S σ H program m) fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q := by
  have hp : (reg m .rsi, 216) ∈ onceWr m ++ onceRd m := by simp [onceWr, onceRd]
  have hres : (reg m .rdi, 296) ∈ onceWr m := by simp [onceWr]
  have hvec : (reg m .r9, 24) ∈ onceWr m := by simp [onceWr]
  have hrd : (reg m .rsi, 216) ∈ onceRd m := by simp [onceRd]
  obtain ⟨-, p2, -, p4⟩ := obj_area h hp (Nat.succ_pos _)
  have off : ∀ {o : Region}, o ∈ onceWr m → ∀ q, InRange (reg m .rsi) 216 q → ¬ InRange o.1 o.2 q := fun ho q hq hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    exact Apart.not_inRange (Apart.symm' (h.apartRd _ ho _ hrd)) p2
      (h.objs _ (List.mem_append_left _ ho)).2.1 hi hx
  have blk : ∀ q, InRegions bl q → ∃ b ∈ bl, ∃ i < b.2, q = b.1 + BitVec.ofNat 64 i := fun q ⟨b, hb, hq⟩ ↦
    ⟨b, hb, range_exists hq⟩
  refine ⟨fun q hq hx ↦ ?_, fun q hq hx ↦ ?_, fun q hq hx ↦ ?_, fun q hq hx ↦ ?_⟩
  · rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨i, hi, rfl⟩ := range_exists hq
      exact p4 i hi hx
    · exact block_own h (h.blLive b hb) (h.inputs.1 b hb) hq hx
  · rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := range_exists hq
      exact ((h.objs _ hp).2.2 i hi).2 hx
    · obtain ⟨b, hb, i, hi, rfl⟩ := blk q hq
      exact (h.blOff b hb i hi).1 hx
  · rcases hq with hq | hq
    · exact off hres q hq hx
    · obtain ⟨b, hb, i, hi, rfl⟩ := blk q hq
      exact (h.blOff b hb i hi).2 _ (List.mem_append_left _ hres) hx
  · rcases hq with hq | hq
    · exact off hvec q hq hx
    · obtain ⟨b, hb, i, hi, rfl⟩ := blk q hq
      exact (h.blOff b hb i hi).2 _ (List.mem_append_left _ hvec) hx

omit h [Kraken.Labels] in
/-- An empty witness's slice, or one with entries: element `i` in any memory with the witness's blocks. -/
theorem elem_at {d : DataMem} {ws : List (String × List (List LeanVM.Parameters.E))} {w : BitVec 64}
    (hs : ProverAsm.Statement.SliceAt 48 8 PR.witnessElem d w.toNat ws) {i : Nat} (hi : i < ws.length) :
    PR.witnessElem d (w + BitVec.ofNat 64 (48 * i)) ws[i] := by
  have := hs.2.2.2 i hi
  rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- **The witness's entries and names**: areas off the result and the `Vec`, with their words. -/
theorem names_of (hN : NameLaw PR) {i : Nat} (hi : i < program.decoded.witness.length) :
    let c := onceCall V rt S σ H program m
    (c.fr.Area (c.entryAt i) 48 ∧ Apart (c.entryAt i) 48 c.res 296 ∧ Apart (c.entryAt i) 48 c.vec 24) ∧
      StrRefAt m.dmem (c.entryAt i + 8#64) program.decoded.witness[i].1 ∧
      ∀ p : BitVec 64, WordAt m.dmem (c.entryAt i + 8#64) 8 p.toNat →
        NameArea c.fr p program.decoded.witness[i].1.utf8ByteSize := by
  intro c
  obtain ⟨-, wbl, hw, hwb⟩ := h.inputs
  -- the witness is there in the memory of its blocks only
  set d' := Repr.restrict m.dmem wbl
  have hd' : ∀ b ∈ wbl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = m.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ Repr.restrict_of_mem hb hi (by
      have := (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.1
      omega)
  obtain ⟨h1, p, h2, h3, h4⟩ := hN (elem_at (hw d' hd') hi)
  -- a byte that is there is one of the blocks'
  have key : ∀ q, (d'.get? q).isSome → (∃ b ∈ σ.live, InRange b.1 b.2 q) ∧ (m.dmem.get? q).isSome ∧
      m.dmem.get? q = d'.get? q ∧ ¬ (view σ H fun _ ↦ False).own q ∧ ¬ scratchRet m (S + frameSize) q ∧
      ∀ o ∈ onceWr m, ¬ InRange o.1 o.2 q := fun q hq ↦ by
    have he := Repr.restrict_eq hq
    obtain ⟨b, hb, j, hj, rfl⟩ := Repr.restrict_mem hq
    obtain ⟨b1, b2, b3⟩ := hwb b hb
    exact ⟨⟨b, b1, inRange_add hj⟩, he ▸ hq, he.symm, block_own h b1 b2 (inRange_add hj), (b3 j hj).1,
      fun o ho hx ↦ (b3 j hj).2 ⟨o, List.mem_append_left _ ho, hx⟩⟩
  have hres : (reg m .rdi, 296) ∈ onceWr m := by simp [onceWr]
  have hvec : (reg m .r9, 24) ∈ onceWr m := by simp [onceWr]
  have area : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ j < n, (d'.get? (a + BitVec.ofNat 64 j)).isSome) →
      c.fr.Area a n := fun hn hm ↦
    area_of_bytes hn (noWrap_of_live h.rt.2.2.1 fun j hj ↦ (key _ (hm j hj)).1) fun j hj ↦
      ⟨(key _ (hm j hj)).2.1, (key _ (hm j hj)).2.2.2.1, (key _ (hm j hj)).2.2.2.2.1⟩
  have off : ∀ {o : Region}, o ∈ onceWr m → 0 < o.2 → Apart (c.entryAt i) 48 o.1 o.2 := fun ho hn ↦
    Apart.symm' (apart_of_bytes hn (by decide) fun j hj ↦ (key _ (h1 j hj)).2.2.2.2.2 _ ho)
  have hlen := ProverAsm.Model.Shim.length_toUTF8_toList program.decoded.witness[i].1
  have hname : ∀ j < program.decoded.witness[i].1.utf8ByteSize, (d'.get? (p + BitVec.ofNat 64 j)).isSome := fun j hj ↦ by
    rw [h4 j (by rw [hlen]; exact hj)]; rfl
  have hna : NameArea c.fr p program.decoded.witness[i].1.utf8ByteSize :=
    ⟨noWrap_of_live h.rt.2.2.1 fun j hj ↦ (key _ (hname j hj)).1, fun hn ↦ area hn hname⟩
  have w : ∀ {a : BitVec 64} {v : Nat}, WordAt d' a 8 v → WordAt m.dmem a 8 v := fun hw ↦
    hw.of_agree fun j hj ↦ (key _ (hw.1 j hj)).2.2.1
  refine ⟨⟨area (by decide) h1, off hres (Nat.succ_pos _), off hvec (Nat.succ_pos _)⟩,
    ⟨p, w h2, w h3, fun j hj ↦ ?_, hna.1⟩, fun p' hp' ↦ ?_⟩
  · rw [(key _ (hname j (by rwa [hlen] at hj))).2.2.1]
    exact h4 j hj
  · rwa [BitVec.eq_of_toNat_eq (hp'.2.symm.trans (w h2).2)]

/-- **The walk's entry facts from the shared contract's precondition**, on a valid input. -/
theorem entry_of_shared (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hC : OnceConsts Z σ0 m0) (hP : ProgramLaws PR) (hN : NameLaw PR) :
    let c := onceCall V rt S σ H program m
    Entry c ∧ Entry1 c program.decoded.prog.length program.decoded.hints.length ∧ TlsIdx c ∧
      ∃ ctrl N, Entry2 c program.decoded.prog.length program.decoded.hints ctrl N := by
  intro c
  have hF := hsp.fits hv
  have hlm := h.rt.2.2.1.2.2
  have hR := reads_off h
  have obj : ∀ o ∈ onceWr m ++ onceRd m, 0 < o.2 → c.fr.Area o.1 o.2 := fun o ho hn ↦ obj_area h ho hn
  have hres := obj (reg m .rdi, 296) (by simp [onceWr]) (Nat.succ_pos _)
  have hvec := obj (reg m .r9, 24) (by simp [onceWr]) (Nat.succ_pos _)
  have hprog := obj (reg m .rsi, 216) (by simp [onceRd]) (Nat.succ_pos _)
  have hpub := obj (reg m .r8, 48) (by simp [onceRd]) (Nat.succ_pos _)
  have hPI := hP.program h.prog hprog.2.1 (fun b hb ↦ (hlm b (h.blLive b hb)).2.1) fun b hb ↦ (hlm b (h.blLive b hb)).1
  have hcr : ∀ {r : Region}, r ∈ errConstRegions → r ∈ onceConstRegions := fun hr ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have hrt := rtPre_view h.rt h.shared.1 ⟨fun _ h ↦ h.elim, fun _ _ _ _ ↦ trivial⟩ fun p hp ↦
    (h.shared.2 p (hp.resolve_right id)).1
  have hn : c.n = program.decoded.witness.length := List.length_map _
  have hE : Entry c :=
    { ok := hrt
      df := h.df
      align := h.align
      res := hres
      resGot := h.got (reg m .rdi, 296) (by simp [onceWr])
      vec := hvec
      vecGot := h.got (reg m .r9, 24) (by simp [onceWr])
      prog := hprog
      pub := hpub
      args := ⟨h.apartRd (reg m .rdi, 296) (by simp [onceWr]) (reg m .rsi, 216) (by simp [onceRd]),
        h.apartRd (reg m .rdi, 296) (by simp [onceWr]) (reg m .r8, 48) (by simp [onceRd]),
        (List.pairwise_cons.mp h.apart).1 (reg m .r9, 24) (by simp),
        Apart.symm' (h.apartRd (reg m .r9, 24) (by simp [onceWr]) (reg m .rsi, 216) (by simp [onceRd])),
        Apart.symm' (h.apartRd (reg m .r9, 24) (by simp [onceWr]) (reg m .r8, 48) (by simp [onceRd]))⟩
      mf := hPI.2.2.1
      len := h.len.trans hn.symm
      witNw := by
        have := h.slice.2.2.1
        unfold NoWrap
        rwa [hn]
      wit := fun i hi ↦ (names_of h hN (hn ▸ hi)).1
      tmpl := by
        obtain ⟨h1, h2⟩ := const_area h hC (r := (addrOf twiceTemplateLabel, twiceTemplateBytes.length))
          List.mem_cons_self (Nat.succ_pos _)
        exact ⟨h1, fun i hi ↦ (h2 i hi).trans (hC.tmpl i hi)⟩
      names := fun i hi ↦ by
        have hi' : i < program.decoded.witness.length := hn ▸ hi
        have e : c.names[i] = program.decoded.witness[i].1 := List.getElem_map _
        rw [e]
        exact (names_of h hN hi').2
      nameLen := fun i hi ↦ by
        have hi' : i < program.decoded.witness.length := hn ▸ hi
        have e : c.names[i] = program.decoded.witness[i].1 := List.getElem_map _
        rw [e]
        exact Nat.lt_trans (hF.names _ (List.getElem_mem hi')) (by decide)
      sites := ⟨hPI.2.2.2.2.1, fun q hq ↦ ?_⟩
      errBytes := fun p hp i hi ↦ ?_
      errAreas := fun r hr ↦ (const_area h hC (hcr hr) (errConstRegion_pos r hr)).1 }
  · refine ⟨hE, ?_, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨⟨hv', hhdr, -, hnw, -⟩, ⟨ctrl, n, -, hh, -⟩, -⟩ := hPI
      have h1 := hF.size
      have h2 := hF.entries
      exact ⟨hhdr.2.2.1, by omega, hh, by omega⟩
    · exact (const_area h hC (r := (addrOf inTaskTlsldLabel, 16)) (by simp [onceConstRegions]) (Nat.succ_pos _)).1
    · refine hC.tls.of_agree fun i hi ↦ ?_
      have := (const_area h hC (r := (addrOf inTaskTlsldLabel, 16)) (by simp [onceConstRegions]) (Nat.succ_pos _)).2 (8 + i)
        (show 8 + i < 16 by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · obtain ⟨ctrl, N, hM⟩ := hintMapAt_of hPI.2.1
      exact ⟨ctrl, N, Entry2.of_map hR hM (fun e he ↦ by
        simpa [ProverAsm.Model.Shim.Decoded.compiled] using hF.good.pcLt e he) hF.entries⟩
  · have hq := hPI.2.2.2.2.2.1 q hq
    refine area_of_bytes Nat.one_pos (by unfold NoWrap; have := q.isLt; omega) fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero q]
    refine ⟨?_, hR.own q hq, hR.stack q hq⟩
    rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact hprog.1 j hj
    · obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact (hlm b (h.blLive b hb)).1 j hj
  · have hr : (addrOf p.1, p.2.length) ∈ errConstRegions := List.mem_map_of_mem hp
    exact ((const_area h hC (hcr hr) (errConstRegion_pos _ hr)).2 i hi).trans (hC.err p hp i hi)

end

end

#guard_axioms entry_of_shared

end ProverX64V3Clmul.Execute.ExecOnce
