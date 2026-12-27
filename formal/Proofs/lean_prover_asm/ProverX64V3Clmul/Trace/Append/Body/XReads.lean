module

public import ProverX64V3Clmul.Trace.Append.Body.XJobOk

/-!
# What the `XOR` job's trampoline reads, apart from what the claims write and from `WORKER_ID`'s cell (x86-64)

The read set is the trampoline's own: `AppendLayout.Reads .drow L` (`TraceAppendSite`), for the job `L = xLayout C hv dp cp`: the
environment's words (`F + 96`, `F + 136`, `F + 144`, the tasks' `Vec`'s buffer and length at `F + 64`, `F + 72`, `dst`'s at `F + 112`,
`F + 120`, `dst`'s chunk pointers, each task's 32-byte entry, each source chunk's `Vec`'s buffer and length), the source chunks' rows
and the parts' offsets. It is the set the trampoline's walks name (`Trace/Drow.lean`: `proS`, `headS`, `rowS`) and its contract
takes (`trampoline_spec`: `JobSpec … (AppendInv .drow L) (L.J .drow)`, `J` these reads and the rows). Its stack and the GOT are not in
it: `ClaimRunIn`'s step relation adds the claim's stack (`scratchRet m S`), and `RunStepIn` the C library's calls.

- `XHead.readsIn`: at the head's end, each read byte is the frame's (`low`) or in a block live at `σ'`: `dst`'s, the tasks', a parts'
  block (`AppendCallPre.vecB`, `srcB`, `offsB`; `JobSt.parts`).
- `XHead.cellOff`: `WORKER_ID`'s cell `C.cell` is neither (a fixed byte, off the call's stack, in no live block since the entry).
- `XHead.readsOff`: so a read byte is in no row below `E` (`AppendInv.apart`, `XHead.ctx`) and not the cell; `XHead.readsApartW`: in
  no claim's footprint (`appendW`).
- `XHead.confinedR`: `XHead.confined` lifted to this read set: `Confined (appendEff …) (appendW …) (fun _ ↦ L.Reads .drow) C.cell`.

Not on this base: the trampoline as a `ClaimRunIn` walk (`Trace/Drow.lean` proves the older `JobSpec` only), so that the walk's
reads are within `R` is not yet a theorem.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {md : MachineData}

/-- **`WORKER_ID`'s cell at the head's end**: off the frame and the stack below it, and in no live block. -/
theorem XHead.cellOff (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : InRange C.cell 8 q) : ¬ low C.F S q ∧ ¬ InLive σ' q := by
  have hE : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hfx := h.fixed q (.inl (.inr (.inr (.inr (.inl hq)))))
  refine ⟨fun hl ↦ hfx.2.2.2.1 (h.low_scr hl), fun ⟨b, hb, hin⟩ ↦ ?_⟩
  by_cases hb0 : b ∈ C.σ.live
  · exact hfx.2.2.1 ⟨b, hb0, hin⟩
  · rcases hE.grow b hb hb0 q hin with ho | hn | ⟨b', hb', hin'⟩
    · exact hfx.2.1 ho
    · exact isSome_not_isNone hfx.1 hn
    · have hmem : b' ∈ C.sfBlks := List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], List.mem_append_left _ hb'⟩
      exact hfx.2.2.1 ⟨b', (h.live b' (List.mem_append_left _ hmem)).1, hin'⟩

/-- **Where the trampoline's reads are** at the head's end: the frame (`low`), or a block live at `σ'`. -/
theorem XHead.readsIn (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : (xLayout C hv dp cp).Reads .drow q) : low C.F S q ∨ InLive σ' q := by
  have J := r.jobSt h
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have fr : ∀ {o : Nat}, o + 8 ≤ 168 → InRange (slot C.F o) 8 q → low C.F S q := fun ho hq ↦ slot_range_low hF ho hq
  -- A parts' block's byte: live at `σ'`.
  have bp : ∀ {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}, b ∈ C.Bp → InBlock b a n → InRange a n q → InLive σ' q :=
    fun {b a n} hb hB hin ↦ by
      have hl0 := (h.live b (List.mem_append_right _ hb)).1
      exact (J.parts b hb q (inBlock_inRange hB (hla0.2.2 _ hl0).2.1 hin)).2
  rcases hq with ⟨a, ha, hqa⟩ | ⟨t, ht, hq | hq⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨t, ht, ha⟩
    · exact .inl (fr (o := 96) (by omega) hqa)
    · exact .inl (fr (o := 136) (by omega) hqa)
    · refine .inl (fr (o := 144) (by omega) ?_)
      have e : slot C.F 136 + 8#64 = slot C.F 144 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 64) (by omega) ?_)
      have e : slot C.F 56 + 8#64 = slot C.F 64 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 72) (by omega) ?_)
      have e : slot C.F 56 + 16#64 = slot C.F 72 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 112) (by omega) ?_)
      have e : slot C.F 104 + 8#64 = slot C.F 112 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 120) (by omega) ?_)
      have e : slot C.F 104 + 16#64 = slot C.F 120 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · -- `dst`'s chunk pointers: `dst`'s live block.
      have hc' : c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := hc
      have hl := J.dlive (by omega)
      have hnw := (J.la.2.2 _ hl).2.1
      have h63 := (J.la.2.2 _ hl).2.2.2.1
      unfold NoWrap at hnw
      exact .inr ⟨_, hl, inRange_of_add hqa (by omega) (by omega)⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .xor).task_of_lt ht
      have hidx := (C.Q .xor).idx_lt_count hp hc
      have hcap : hv.cap.toNat ≠ 0 := by have := J.le; omega
      have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap', ↓reduceIte, List.mem_singleton]
      obtain ⟨hl, -, hnw⟩ := J.tlive _ hmem
      have hlt := J.le
      have h63 := J.cap
      unfold NoWrap at hnw
      have task : ∀ {o : Nat}, o + 8 ≤ 32 → InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c + o)) 8 q →
          InLive σ' q := fun {o} ho hin ↦ .intro _ ⟨hl, inRange_of_add hin (by omega) (by omega)⟩
      have te : ∀ {o : Nat}, (xLayout C hv dp cp).te ((C.Q .xor).idx p c) + BitVec.ofNat 64 o =
          hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c + o) := by
        intro o
        show hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c) + BitVec.ofNat 64 o = _
        rw [add_ofNat_add_ofNat]
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (task (o := 0) (by omega) (by rw [Nat.add_zero]; exact hqa))
      · exact .inr (task (o := 8) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 16) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 24) (by omega) (by rw [← te]; exact hqa))
      · obtain ⟨b, hb, hB⟩ := h.vecB .xor p hp c hc
        have hqa' : InRange ((C.Q .xor).vec p c + 8#64) 8 q := by simp only [xLayout, tLayout, htk] at hqa; exact hqa
        exact .inr (bp hb hB (inRange_le hqa' (by omega)))
      · obtain ⟨b, hb, hB⟩ := h.vecB .xor p hp c hc
        have hqa' : InRange ((C.Q .xor).vec p c + 16#64) 8 q := by simp only [xLayout, tLayout, htk] at hqa; exact hqa
        have hB' : InBlock b ((C.Q .xor).vec p c + 8#64) 16 := hB
        unfold InBlock at hB'
        have hnw0 := (hla0.2.2 _ (h.live b (List.mem_append_right _ hb)).1).2.1
        unfold NoWrap at hnw0
        refine .inr (bp hb hB (inRange_of_add (o := 8) (n := 8) (N := 16) ?_ (by omega) (by omega)))
        have e : (C.Q .xor).vec p c + 16#64 = (C.Q .xor).vec p c + 8#64 + BitVec.ofNat 64 8 := by bv_omega
        rw [← e]; exact hqa'
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .xor).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.srcB .xor p hp c hc
    have hq' : InRange (C.src .xor p c) (RowKind.drow.size * C.cl .xor p c) q := by
      simp only [xLayout, tLayout, htk, (C.Q .xor).tlen_idx hp hc] at hq
      exact hq
    exact .inr (bp hb hB hq')
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .xor).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.offsB .xor p hp c hc
    have hq' : InRange (C.op p) (4 * C.ol p) q := by simp only [xLayout, tLayout, htk] at hq; exact hq
    exact .inr (bp hb hB hq')

/-- **A read byte is in no row the claims write, and not `WORKER_ID`'s cell.** -/
theorem XHead.readsOff (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : (xLayout C hv dp cp).Reads .drow q) :
    (∀ i, (xLayout C hv dp cp).pos 0 ≤ i → i < (xLayout C hv dp cp).pos (xLayout C hv dp cp).n → ¬ rowReg .drow cp i q) ∧
      ¬ InRange C.cell 8 q :=
  ⟨fun i h0 hi ↦ (r.ctx h).inv.apart q hq i h0 hi, fun hc ↦ (r.readsIn h hq).elim (r.cellOff h hc).1 (r.cellOff h hc).2⟩

/-- **A read byte is in no claim's footprint** (`appendW`: its tasks' rows). -/
theorem XHead.readsApartW (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : (xLayout C hv dp cp).Reads .drow q) (c : Claim) :
    ¬ appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n c q := by
  rintro ⟨t, -, -, -, e, he1, -, hen, hr⟩
  exact (r.readsOff h hq).1 e (((r.ctx h).hc.pos_zero_le t).trans he1) hen hr

/-- **The `XOR` job's claims are confined, with the trampoline's reads** (`XHead.confined` lifted to `R = L.Reads .drow`). -/
theorem XHead.confinedR (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    Confined (appendEff .drow cp (C.bytes .xor) (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)
      (appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)
      (fun _ ↦ (xLayout C hv dp cp).Reads .drow) C.cell := by
  obtain ⟨c1, c2, c3⟩ := r.confined h
  exact ⟨c1, fun c d d' hdd p hw ↦ c2 c d d' (fun p hp ↦ hdd p (hp.elim False.elim .inr)) p hw,
    fun c i hi ↦ ⟨(c3 c i hi).1, fun hR ↦ (r.readsOff h hR).2 (inRange_off0 hi (by decide))⟩⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.cellOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.readsIn
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.readsOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.readsApartW
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.confinedR
