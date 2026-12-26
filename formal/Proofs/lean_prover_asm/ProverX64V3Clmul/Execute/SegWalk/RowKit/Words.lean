module

public import ProverX64V3Clmul.Execute.SegWalk.RowIn
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushNew
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After

/-!
# An opcode handler's row (x86-64): the words its fields come from

- `Loc.keepWord`: a frame word of the handler's entry, off its writes, at the piece's entry;
  `At.keepWord`: a frame word of the piece's entry, off a cut's dirty ranges, at the cut;
- `Pre.rowByte`: the rows' bytes from the handler's entry to the piece's, so a row pushed from the
  piece's entry is one pushed from the handler's (`RowNew.from_entry`);
- `DC.src8`, `DC.src4`, `DC.srcPc`: a row's field from a frame word (stored whole or its low half)
  or from the pc's ghost; `DC.drow_src`: the fields of a row that is no `KECCAK`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)

public section

/-- The frame ranges `l` a handler writes miss the `n` bytes at `o`. -/
@[expose] def fwMiss (l : List (Nat × Nat)) (o n : Nat) : Bool :=
  l.all fun q ↦ decide (0 < q.2) && decide (q.1 + q.2 ≤ 2800) &&
    (decide (q.1 + q.2 ≤ o) || decide (o + n ≤ q.1))

/-- The dirty ranges `D` of a cut over the base regions miss the frame's `n` bytes at `o`. -/
@[expose] def dirtyMiss (D : List (Nat × Nat × Nat)) (o n : Nat) : Bool :=
  D.all fun q ↦ (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)))

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- A frame byte at `R + j`, as a number. -/
theorem Loc.frame_byte (P : r.Loc) {j : Nat} (hj : j < 2800) :
    (r.c.R + BitVec.ofNat 64 j).toNat = r.c.R.toNat + j ∧
      InRange (frameReg r.c.R).1 (frameReg r.c.R).2 (r.c.R + BitVec.ofNat 64 j) := by
  obtain ⟨h8, e8, htop⟩ := frame_nums P
  have e : (r.c.R + BitVec.ofNat 64 j).toNat = r.c.R.toNat + j :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨e, ?_⟩
  show InRange (r.c.R - 8#64) 2808 _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e]
  omega

/-- **A frame word of the handler's entry at the piece's entry**, off the handler's writes. -/
theorem Loc.keepWord (P : r.Loc) {l : List (Nat × Nat)} (hfw : r.fw = frameW r.c l) {o n v : Nat}
    (hw : WordAt r.c.m0.dmem (r.c.R + BitVec.ofNat 64 o) n v) (hon : o + n ≤ 2800 := by decide)
    (hl : fwMiss l o n = true := by decide) :
    WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨h8, e8, htop⟩ := frame_nums P
  refine hw.of_agree fun i hi ↦ ?_
  rw [add_lit_ofNat]
  obtain ⟨e, hf⟩ := P.frame_byte (j := o + i) (by omega)
  refine P.mid.keep _ hf ?_
  rw [hfw]
  rintro (h | ⟨q, hq, h⟩)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h
    omega
  · have hq' := List.all_eq_true.1 hl q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq'
    obtain ⟨eq, -⟩ := P.frame_byte (j := q.1) (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eq]; omega), eq, e] at h
    omega

/-- **A frame word of the piece's entry at a cut** over the base regions, off its dirty ranges. -/
theorem At.keepWord (P : r.Loc) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {o n v : Nat} (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v)
    (hon : o + n ≤ 2800 := by decide) (hd : dirtyMiss B.dirty o n = true := by decide) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h8, e8, htop⟩ := frame_nums P
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  refine hw.of_agree fun i hi ↦ ?_
  rw [add_lit_ofNat]
  obtain ⟨e, hf⟩ := P.frame_byte (j := o + i) (by omega)
  have hO : ¬ r.O _ := P.frame_not_O hf
  have hU : ¬ Unm r.m _ := not_isNone_of_isSome (mapped_byte P.fr.mapped hf)
  refine hA.frame _ fun hc ↦ ?_
  rcases hc with ⟨q, hq, b, sz, hb, hlo, hhi⟩ | (h | h) | h | h
  · have hq' := List.all_eq_true.1 hd q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    rcases hq' with ⟨hr1, hle⟩ | ⟨hr0, hle⟩
    · rw [hr1, h1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
      exact not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf
        ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
    · rw [hr0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [e8, e] at hlo hhi
      omega
  · exact hO h
  · exact hU h
  · exact hO h
  · exact hU h

/-- **The rows' bytes at the piece's entry** are the handler's entry's. -/
theorem Pre.rowByte (P : r.Pre) :
    ∀ p, InRegions (rowBlocks r.c.rs) p → r.m.dmem.get? p = r.c.m0.dmem.get? p := by
  obtain ⟨hrsp, hla, -⟩ := P.entry
  refine Arith.rowBytes_of_step P.step P.op.on.held hla P.op.rows
    ⟨P.op.rowsSeg, P.op.rowsEmpty, P.op.rowsTable, P.op.rowsStack⟩ fun p hW ⟨b, hb, hpb⟩ ↦ ?_
  rcases hW with h | h
  · have hnw : NoWrap (rspOf r.c.m0 - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) :=
      stack_noWrap P.op.on.rt.1
    have hap : Apart b.1 b.2 (rspOf r.c.m0 - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) := by
      have e : rspOf r.c.m0 - BitVec.ofNat 64 (r.c.S + 8) =
          r.c.R - 8#64 - BitVec.ofNat 64 r.c.S := by
        rw [hrsp, BitVec.ofNat_add]; ring
      rw [e]
      exact P.op.rowsStack b hb
    exact not_inRange_of_apart' (P.op.rows.live b hb).2.2 hnw hap hpb h
  · exact not_inRange_of_apart' (P.op.rows.live b hb).2.2 P.fr.noWrap (P.op.rows.frame b hb) hpb h

end RC

namespace DC

variable {r : DC} {g : Nat → BitVec 64} {d : MachineData}

/-- A frame word of the piece's entry, as the row's cut reads it. -/
theorem src8 (hg : r.Gh g) (hF : r.RowFrame d.dmem) {o n v : Nat}
    (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v) (hon : o + n ≤ 2744)
    (ho : offDirty r.T o n = true) :
    (Sym.load 0 (o + 8) n).eval ((rowCut r.T).envAt k g d) = BitVec.ofNat 64 v := by
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) (B := rowCut r.T)
    (more := [(29, 24), (35, r.T.rb)]) rfl hg (d := d)
  exact Arith.Reads.load_of (Env.base_eq h0) (FrameAddress.frameW (hF.off o n v hon ho hw))

/-- The low half of a frame word of the piece's entry, a `u32`. -/
theorem src4 (hg : r.Gh g) (hF : r.RowFrame d.dmem) {o n v : Nat}
    (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v) (hv : v < 2 ^ 32)
    (hon : o + n ≤ 2744) (ho : offDirty r.T o n = true) :
    (Sym.un .trunc .W32 (.load 0 (o + 8) n)).eval ((rowCut r.T).envAt k g d) = BitVec.ofNat 64 v :=
  trunc_eval_of (by
    rw [src8 (k := k) hg hF hw hon ho]
    exact Arith.Reads.low32_ofNat v) hv

/-- The pc's ghost, a `u32`. -/
theorem srcPc (hg : r.Gh g) (hpc : r.c.pc < 2 ^ 32) {B : Cut2} :
    (Sym.un (.bytes 0 4) .W64 (.var 33)).eval (B.envAt k g d) = BitVec.ofNat 64 r.c.pc := by
  show Sym.bytesOf (g 33) 0 4 = _
  rw [hg.pc]
  unfold Sym.bytesOf
  rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (show r.c.pc < 2 ^ (8 * 4) by omega)]

/-- **The fields of a row that is no `KECCAK`'s, from the drain's start**: `fp`, the counts `cs` at
the frame's words `os` of `n` bytes and the bytecode count `cnt` in place there, off the drain's and the push's
writes. -/
theorem drow_src {os cs : List Nat} {fp cnt n : Nat} (hT : r.T.flds = drowFlds os n)
    (hn8 : n = 4 ∨ n = 8)
    (hl : cs.length = os.length) (hpc : r.c.pc < 2 ^ 32)
    (hdf : offDirty r.T 124 4 = true) (hdn : offDirty r.T 816 8 = true)
    (wfp : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 124) 4 fp)
    (wn : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 816) 8 cnt) (hn : cnt < 2 ^ 32)
    (hcs : ∀ i < os.length, (os.getD i 0 + n ≤ 2744 ∧ offDirty r.T (os.getD i 0) n = true) ∧
      WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 (os.getD i 0)) n (cs.getD i 0) ∧
      cs.getD i 0 < 2 ^ 32) :
    r.Src (drowFields r.c.pc fp cs cnt) := by
  intro k g d hg hF f hf
  rw [hT]
  unfold drowFields at hf
  unfold drowFlds
  rw [hl] at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hf ⊢
  rcases hf with ((rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
  · exact ⟨_, .inl (.inl (.inl rfl)), srcPc hg hpc, hpc⟩
  · exact ⟨_, .inl (.inl (.inr rfl)), src8 hg hF wfp (by decide) hdf, FrameAddress.wordAt_lt wfp⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcs i hi
    refine ⟨_, .inl (.inr ⟨i, hi, rfl⟩), ?_, h4⟩
    rcases hn8 with rfl | rfl
    · exact src8 hg hF h3 h1 h2
    · exact src4 hg hF h3 h4 h1 h2
  · exact ⟨_, .inr rfl, src4 hg hF wn hn (by decide) hdn, hn⟩

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
