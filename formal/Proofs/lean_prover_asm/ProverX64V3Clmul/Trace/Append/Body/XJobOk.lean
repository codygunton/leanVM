module

public import ProverX64V3Clmul.Trace.Append.Body.XJob

/-!
# The `XOR` job's claims are confined (x86-64)

The job side of `ClaimRunIn.dispatch` for the `XOR` table's dispatch, apart from the trampoline's walk: its claims' effect
`appendEff .drow cp bytes pos len n` and footprint `appendW .drow cp pos len n` on the job `xLayout C hv dp cp` (`tLayout .xor`), with
the real ranges: task `t` writes the rows `pos t` to `pos t + len t` of the table's chunks `cp` (row `i` the 24 bytes at
`cp (i / 2^14) + 24 (i mod 2^14)`), the rows below `pos n` = `start + rowsBefore P 0` (`E`).

- `XHead.rowsApart`: at the head's end (`XHead`), the rows below `E` are apart (`RowsApart .drow cp E C.cell`): two rows of one chunk
  by their offsets in it (the chunk a live block that does not wrap around), of two chunks by the chunks' bytes apart
  (`AState.sep`); and none holds a byte of the dispatcher's `WORKER_ID` cell `C.cell`: the cell is a fixed byte, in no live block
  at the entry, and a block live since is made of bytes the runtime owned, unmapped bytes or the old chunks' buffer's
  (`EntrySince.grow`), none of which the cell is.
- `XHead.confined`: hence `Confined (appendEff …) (appendW …) (fun _ _ ↦ False) C.cell` (`rows_taskRegions`, `TaskRegions.ranges` on the
  consecutive tasks, `regions_confined`): a claim writes only its tasks' rows, what it writes there depends on nothing (each row's
  bytes `bytes i` are fixed by the entry: the source rows and the offsets are the trampoline's reads, its walk's matter, not the
  effect's), and neither touches the cell.

`cell` is the dispatch's `D.cell = C.cell` (`Opening.dispatchAt`). Not here: `JobOk` (the job's bytes `J` and their places at the
view of `drain`'s call), `RangesApart`'s race freedom, the trampoline's walk (`ClaimRunIn`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `XOR` job's rows are apart**, and none holds a byte of `WORKER_ID`'s cell, at the head's end. -/
theorem XHead.rowsApart {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64}
    {dp : BitVec 64} {md : MachineData} (h : AppendCallPre rt S Sw Sd C m)
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    RowsApart .drow cp ((C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0)) C.cell := by
  have hla : LiveApart σ' md.dmem := r.rs.rt.2.1
  have hposn := (C.Q .xor).tpos_idx0 (C.start .xor) _ (Nat.le_refl _)
  have hcN : ∀ {i}, i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) →
      i / 16384 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := fun {i} hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hlive : ∀ {i}, i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) →
      (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ'.live := fun hi ↦ by
    rw [r.call.live, show RowKind.drow.size * 16384 = Tbl.xor.cb from rfl]
    exact r.rsz.chunks _ (hcN hi)
  -- A row's byte, as a number: in its chunk, at its offset.
  have rowNat : ∀ {i} {q : BitVec 64}, i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) →
      rowReg .drow cp i q → (cp (i / 16384)).toNat + 24 * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + 24 * (i % 16384) + 24 ∧ InRange (cp (i / 16384)) Tbl.xor.cb q := by
    intro i q hi hq
    have hw := (hla.2.2 _ (hlive hi)).2.1
    have hin := inBlock_inRange (row_inBlock .drow cp i hw) hw hq
    have hw' : (cp (i / 16384)).toNat + 393216 ≤ 2 ^ 64 := hw
    have hlt : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have e : (rowAddr .drow cp i).toNat = (cp (i / 16384)).toNat + 24 * (i % 16384) := by
      simp only [rowAddr, RowKind.size, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hq' : InRange (rowAddr .drow cp i) 24 q := hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq'
    exact ⟨hq'.1, hq'.2, hin⟩
  refine ⟨fun i i' hi hi' hne q hq hq' ↦ ?_, fun i hi j hj hq ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := rowNat hi hq
    obtain ⟨b1, b2, b3⟩ := rowNat hi' hq'
    by_cases hcc : i / 16384 = i' / 16384
    · rw [← hcc] at b1 b2
      have : i % 16384 = i' % 16384 := by omega
      exact hne (by rw [← Nat.div_add_mod i 16384, ← Nat.div_add_mod i' 16384, hcc, this])
    · exact (r.rsz.sep _ (hcN hi) q a3).2 _ (hcN hi') (Ne.symm hcc) b3
  · -- The cell: fixed, so in no live block at the entry, and none made since.
    have hE : EntrySince rt S C .xor m σ' md.dmem :=
      ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
    have hcq : InRange C.cell 8 (C.cell + BitVec.ofNat 64 j) := inRange_off0 hj (by decide)
    have hfx := h.fixed _ (.inl (.inr (.inr (.inr (.inl hcq)))))
    obtain ⟨b, hb, hin⟩ := r.rowLive hi hq
    by_cases hb0 : b ∈ C.σ.live
    · exact hfx.2.2.1 ⟨b, hb0, hin⟩
    · rcases hE.grow b hb hb0 _ hin with ho | hn | ⟨b', hb', hin'⟩
      · exact hfx.2.1 ho
      · exact isSome_not_isNone hfx.1 hn
      · have hmem : b' ∈ C.sfBlks := List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], List.mem_append_left _ hb'⟩
        exact hfx.2.2.1 ⟨b', (h.live b' (List.mem_append_left _ hmem)).1, hin'⟩

/-- **The `XOR` job's claims are confined** (`Confined`, at the dispatcher's cell): to their tasks' rows of the table's chunks. -/
theorem XHead.confined {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64}
    {dp : BitVec 64} {md : MachineData} (h : AppendCallPre rt S Sw Sd C m)
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    Confined (appendEff .drow cp (C.bytes .xor) (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)
      (appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (fun _ _ ↦ False) C.cell :=
  regions_confined (((rows_taskRegions (r.rowsApart h) (C.bytes .xor)).ranges (r.ctx h).hc.disjoint) _)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.rowsApart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.confined
