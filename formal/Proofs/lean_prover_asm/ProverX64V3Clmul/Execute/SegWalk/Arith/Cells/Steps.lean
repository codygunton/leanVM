module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the steps on the cells' path

- `inLim_frame`: the walks' writes are in the frame;
- `next_rs`: a leaf at a cut over `rs`, `PF` carried (the ghosts, the direction flag, memory
  changed only in the frame);
- `op_end`: at a cut over `rs` with `dirtyRs`, R15 the entry's, the handler's end so far (`OpEnd`):
  a frame byte outside `fw` is in no dirty range, not the callees' outer memory and mapped, so the
  entry's;
- `back_pre`: the cut `exitBack` is `back`'s precondition.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH out_frame edgeOk2_lim sub8_add
  frame_sub)

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- A range of region 0 (`R - 8`, `frameBytes + 8` bytes) as numbers. -/
theorem inLim_frame (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true) {a : BitVec 64}
    (ha : InLim env lim a) : InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hreg, hq'.1] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
  show InRange (c.R - 8#64) frameRegBytes a
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  simp only [frameRegBytes, frameBytes] at *
  omega

/-- `cells`' writes are frame bytes. -/
theorem cellsW_frame (H : OpPre c) {p : BitVec 64} (h : cellsW c p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  rcases h with h | h
  · exact (frame_sub H.toHFrame (j := 56) (n := 8) (by decide) (by decide) (by decide)).2.2 p h
  · exact (frame_sub H.toHFrame (j := 120) (n := 1) (by decide) (by decide) (by decide)).2.2 p h

/-- A byte of the ranges `(0, 120, 121)` or `(0, 56, 64)` of a cut over `rs` is `cellsW`'s. -/
theorem inLim_cellsW (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q = (0, 120, 121) ∨ q = (0, 56, 64)) {a : BitVec 64}
    (ha : InLim env lim a) : cellsW c a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hX := frame_sub H.toHFrame (j := 56) (n := 8) (by decide) (by decide) (by decide)
  have hT := frame_sub H.toHFrame (j := 120) (n := 1) (by decide) (by decide) (by decide)
  have nwX : NoWrap (c.R + 48#64) 8 := hX.1
  have eX : (c.R + 48#64).toNat = c.R.toNat - 8 + 56 := hX.2.1
  have nwT : NoWrap (c.R + 112#64) 1 := hT.1
  have eT : (c.R + 112#64).toNat = c.R.toNat - 8 + 120 := hT.2.1
  rcases hl q hq with rfl | rfl <;> rw [hreg] at hb <;>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2 <;> rw [e8] at h1 h2
  · exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff nwT, eT]; omega)
  · exact .inl (by rw [ProverX64V3Clmul.Runtime.inRange_iff nwX, eX]; omega)

/-- **A leaf at a cut over `rs`**: the edge's check, its writes in `cellsW`, `PF` carried. -/
theorem next_rs (H : OpPre c) {A B : Cut2} (hArs : A.rs = rs) (hBrs : B.rs = rs)
    (hal : B.aliases = []) (hbd : B.bounds = []) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH A (PF c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B 1 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered [] [] A B) = true)
    (hl : ∀ q ∈ lim, q = (0, 120, 121) ∨ q = (0, 56, 64)) :
    At2 k c.m0 8 (Out c.toHCtx) NoH B (PF c) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  have hreg : (A.envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hArs, hg.base]
  have hw := hm.sameOutside_within hA.wf (edgeOk2_lim hok)
  refine hA.next hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) ⟨hg, hm.df.trans hdf, fun p hp ↦ ?_⟩
  exact (hw p fun hq ↦ hp (inLim_cellsW H hreg hl hq)).trans (hsame p hp)

/-- **A frame byte outside the handler's writes is in no dirty range** of a cut over `rs`. -/
theorem not_dirty (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hfw : ¬ fw c p) :
    ¬ InLim env dirtyRs p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  -- A range of the frame from `R - 8 + j`.
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  rw [hreg] at hb
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr ⟨(48, 8), by decide, hin 56 8 (by decide) (by decide) h1 h2⟩)
  · exact hfw (.inr ⟨(112, 1), by decide, hin 120 1 (by decide) (by decide) h1 (by omega)⟩)
  · exact hfw (.inr ⟨(192, errBytes), by decide, hin 200 errBytes (by decide) (by decide) h1 h2⟩)
  · exact hfw (.inr ⟨(528, 4), by decide, hin 536 4 (by decide) (by decide) h1 (by omega)⟩)

/-- **The handler's end so far at a cut over `rs`**, RSP `R`. -/
theorem op_end (H : OpPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st)
    (hg : Gh c g) (hdf : st.data.df = false) : OpEnd c (fw c) st.data where
  rsp := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [base_rs (k := k) hrs, hg.base]
    exact BitVec.sub_add_cancel _ _
  df := hdf
  r15 := (hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15)
  keep p hp hfw := hA.frame p fun h ↦ by
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hp
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · rw [hd] at h
      exact not_dirty H (by rw [regions_rs (k := k) hrs, hg.base]) hp hfw h
    · exact h
    · exact out_frame H.toHFrame _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h

/-- An entry register's ghost at a cut. -/
theorem var_reg {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (r : Reg64) {v : Nat}
    (hv : (reg c.m0 r).toNat = v) : (B.envAt k g st.data).vars r.idx = BitVec.ofNat 64 v := by
  show g r.idx = _
  rw [hA.fixed.regs r]
  apply BitVec.eq_of_toNat_eq
  rw [show c.m0.regs.get64 r = reg c.m0 r from rfl, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hv ▸ (reg c.m0 r).isLt)]

/-- A known word of a cut's region 0 at `off + 8`, as the frame's word at `R + off`. -/
theorem frame_word {B : Cut2} (hrs : B.rs = rs) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st)
    (hg : Gh c g) {off n : Nat} {v : Sym} (hw : ⟨0, off + 8, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 off) n x := by
  refine wordAt_of_digits hxn fun i hi ↦ ?_
  have := hA.m.known ⟨0, off + 8, n, v⟩ hw i hi
  have e : (B.envAt k g st.data).base 0 + BitVec.ofNat 64 (off + 8 + i) =
      c.R + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    rw [base_rs (k := k) hrs, hg.base, show off + 8 + i = (off + i) + 8 by omega,
      sub8_add _ _ (by omega), Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e] at this
  refine this.trans ?_
  rw [Sym.byteOf, hx, Nat.pow_mul]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
