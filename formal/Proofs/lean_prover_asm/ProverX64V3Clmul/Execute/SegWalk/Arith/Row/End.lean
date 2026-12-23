module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.PushE4

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the back edge

`end_next`: at the back edge (`endCut`, 9534) the handler's `OpNext` to `rowOut`: RSP `R`, the
frame outside `fw` as at the handler's entry (the cut's dirty ranges lie in `fw`, `Mid`'s
`keep` before the piece), EBP the next pc, `fp` kept, the step (`Push.finish`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- The next pc, `pc + 1` at 32 bits. -/
theorem pc1_eval {pc : Nat} (h : pc + 1 < 2 ^ 32) :
    (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 pc))
      (BitVec.ofNat 64 1)).toNat % 2 ^ 32 = pc + 1 := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 pc) 0 4 = BitVec.ofNat 64 pc := by
    unfold Sym.bytesOf
    rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show pc < 2 ^ (8 * 4) by omega)]
  simp only [BinOp.apply, UnOp.apply, ext, Sym.low, Width.bits, hb, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable [Host] {k : Nat} {r : RC}

namespace RC

omit [Host] in
/-- The back edge's dirty ranges. -/
theorem endCut_dirty : endCut.dirty = dirty0 := rfl

/-- **A dirty frame byte at the back edge is `fw`'s.** -/
theorem dirty_fw (P : r.Pre) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} {p : BitVec 64}
    (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim (endCut.envAt k g d) endCut.dirty p) : fw r.c p := by
  have HF := P.op.toHFrame
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) (B := endCut) (more := []) rfl hg (d := d)
  obtain ⟨h8, e8, htop⟩ := frame_nums P
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  rw [endCut_dirty] at hq
  have fwr : ∀ {o n : Nat}, (o, n) ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32),
      (192, errBytes), (472, 8), (528, 4), (rowsOff 0, 64), (2048, 32)] → 0 < n → o + n ≤ 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p :=
    fun hm hn hle h1' h2' ↦ .inr ⟨_, hm, by
      obtain ⟨hnw, he, -⟩ := frame_range HF hn hle
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]; exact ⟨h1', h2'⟩⟩
  simp only [dirty0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb hlo hhi
  all_goals try (rw [h0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; rw [e8] at hlo hhi)
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · exact fwr (o := 24) (n := 24) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 48) (n := 8) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 96) (n := 8) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 192) (n := errBytes) (by simp) (by decide) (by decide) (by omega)
      (by unfold errBytes; omega)
  · exact fwr (o := rowsOff 0) (n := 64) (by simp) (by decide) (by decide)
      (by unfold rowsOff rowsOffs; simp; omega) (by unfold rowsOff rowsOffs; simp; omega)
  · rw [h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
    exact absurd ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
      (not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf)

/-- **A frame byte outside `fw` at the back edge** holds the handler's entry's. -/
theorem end_keep (P : r.Pre) {g : Nat → BitVec 64} {st : MachineState} {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hA : r.At k endCut Q g st) {p : BitVec 64}
    (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) (hn : ¬ fw r.c p) :
    st.data.dmem.get? p = r.c.m0.dmem.get? p := by
  obtain ⟨hg, -, -⟩ := hA.p
  have hO : ¬ r.O p := frame_not_O P hf
  have hU : ¬ Unm r.m p := not_isNone_of_isSome (mapped_byte P.fr.mapped hf)
  rw [hA.frame p fun h ↦ by
    rcases h with h | (h | h) | h | h
    · exact hn (dirty_fw P hg hf h)
    · exact hO h
    · exact hU h
    · exact hO h
    · exact hU h]
  exact P.pre.keep p hf hn

/-- **The back edge**: `OpNext` to `rowOut`. -/
theorem end_next (P : r.Pre) (hpc1 : r.c.pc + 1 < 2 ^ 32) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k endCut r.qEnd g st) :
    OpNext r.c (fw r.c) (rowOut r.isXor r.s r.ac) (r.c.pc + 1) r.c.fp st.data := by
  obtain ⟨hg, hdf, b, σc, x, hb, H, hT, hcnt⟩ := hA.p
  have hrs : endCut.rs = rs0 ++ [] := rfl
  obtain ⟨RA, OS⟩ := H.finish P hb hT hcnt
  rw [r.sR_eq] at RA OS
  refine ⟨⟨rsp_at hrs (rsp_cuts _ (by simp [cuts])) hA, hdf, fun p hf hn ↦ end_keep P hA hf hn,
    ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)).trans P.pre.r15⟩,
    ?_, ?_, ⟨σc, b.h1, b.tb1, _, OS, RA⟩⟩
  · show (st.data.regs.get64 .rbp).toNat % 2 ^ 32 = _
    rw [hA.m.regs .rbp _ rfl]
    show (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (g 33)) (BitVec.ofNat 64 1)).toNat %
      2 ^ 32 = _
    rw [hg.pc]
    exact pc1_eval hpc1
  · refine P.op.opLocals.fp32.of_agree fun i hi ↦ ?_
    rw [show (124#64 : BitVec 64) = BitVec.ofNat 64 124 from rfl, add_lit_ofNat]
    exact end_keep P hA ((frame_range P.op.toHFrame (o := 124 + i) (k := 1) (by decide) (by omega)).2.2 _
      (by
        have := inRange_off0 (b := r.c.R + BitVec.ofNat 64 (124 + i)) (n := 1) (i := 0) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this))
      (not_fw P (by omega) fun q hq ↦ by
        simp only [rowsOff, errBytes, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [rowsOffs] <;> omega)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
