module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.Op

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): the steps on a piece's path

- `inLim_frame`, `cw_frame`, `inLim_cw`: the walks' writes are in the frame, those on the way
  through in `CW z cw`;
- `next_rs`: a leaf at a cut over `rs`, `PF` carried;
- `op_end`: at a cut over `rs` with dirty ranges of the handler's writes (`dirtyOk`), R15 the
  entry's, the handler's end so far (`OpEnd`);
- `var_reg`, `frame_word`: an entry register's ghost, a known word of a cut as the frame's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH out_frame edgeOk2_lim sub8_add
  frame_sub)

public section

variable [Host] {k : Nat} {z : HCtx} {cw : List (Nat × Nat)}

/-- `8 ≤ R`: the frame's base `R - 8` does not wrap. -/
theorem r_ge (H : HFrame z) : 8 ≤ z.R.toNat := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  omega

/-- `R - 8` as a number. -/
theorem base_toNat (H : HFrame z) : (z.R - 8#64).toNat = z.R.toNat - 8 :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (r_ge H)

/-- **The frame's range `(o, n)` from `R`**: not wrapping, at `R + o`, frame bytes. -/
theorem frame_at (H : HFrame z) {o n : Nat} (h0 : 0 < n) (hn : o + n ≤ frameBytes) :
    NoWrap (z.R + BitVec.ofNat 64 o) n ∧ (z.R + BitVec.ofNat 64 o).toNat = z.R.toNat - 8 + (o + 8) ∧
      ∀ p, InRange (z.R + BitVec.ofNat 64 o) n p → InRange (frameReg z.R).1 (frameReg z.R).2 p := by
  have h := frame_sub H (j := o + 8) (n := n) (by omega)
    (by simp only [frameRegBytes, frameBytes] at *; omega) h0
  rwa [Nat.add_sub_cancel] at h

/-- A range of region 0 (`R - 8`, `frameBytes + 8` bytes) as numbers. -/
theorem inLim_frame (H : HFrame z) {env : Env}
    (hreg : env.regions = [(z.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true) {a : BitVec 64}
    (ha : InLim env lim a) : InRange (frameReg z.R).1 (frameReg z.R).2 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hreg, hq'.1] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : NoWrap (z.R - 8#64) frameRegBytes := H.frame.noWrap
  show InRange (z.R - 8#64) frameRegBytes a
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  simp only [frameRegBytes, frameBytes] at *
  omega

omit [Host] in
/-- A range of `cw` (`cwOk`), as numbers. -/
theorem cw_mem (hcw : cwOk cw = true) {q : Nat × Nat} (hq : q ∈ cw) :
    0 < q.2 ∧ q.1 + q.2 ≤ frameBytes := by
  have := List.all_eq_true.mp hcw q hq
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

/-- `CW z cw`'s bytes are frame bytes. -/
theorem cw_frame (H : HFrame z) (hcw : cwOk cw = true) {p : BitVec 64} (h : CW z cw p) :
    InRange (frameReg z.R).1 (frameReg z.R).2 p := by
  obtain ⟨q, hq, hin⟩ := h
  have ⟨h0, hn⟩ := cw_mem hcw hq
  exact (frame_at H h0 hn).2.2 p hin

/-- A byte of a range `(0, o + 8, o + 8 + n)` of a cut over `rs`, `(o, n) ∈ cw`, is `CW z cw`'s. -/
theorem inLim_cw (H : HFrame z) (hcw : cwOk cw = true) {env : Env}
    (hreg : env.regions = [(z.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, ∃ w ∈ cw, q = (0, w.1 + 8, w.1 + 8 + w.2)) {a : BitVec 64}
    (ha : InLim env lim a) : CW z cw a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hl q hq
  have ⟨h0, hn⟩ := cw_mem hcw hw
  obtain ⟨nw, e, -⟩ := frame_at H h0 hn
  rw [hreg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  dsimp only at h1 h2
  rw [base_toNat H] at h1 h2
  exact ⟨w, hw, by rw [ProverX64V3Clmul.Runtime.inRange_iff nw, e]; omega⟩

/-- **A leaf at a cut over `rs`**: the edge's check, its writes in `CW z cw`, `PF` carried. -/
theorem next_rs (H : HFrame z) (hcw : cwOk cw = true) {A B : Cut2} (hArs : A.rs = rs)
    (hBrs : B.rs = rs) (hal : B.aliases = []) (hbd : B.bounds = []) {x : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH A (PF z x cw) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} (hok : EdgeOk cw A B S lim) :
    At2 k z.m0 8 (Out z) NoH B (PF z x cw) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨hok, hcov, hl⟩ := hok
  have hreg : (A.envAt k g st.data).regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hArs, hg.base]
  have hw := hm.sameOutside_within hA.wf (edgeOk2_lim hok)
  refine hA.next hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) ⟨hg, hm.df.trans hdf, fun p hp ↦ ?_⟩
  exact (hw p fun hq ↦ hp (inLim_cw H hcw hreg hl hq)).trans (hsame p hp)

omit [Host] in
/-- A dirty range of `dl` (`dirtyOk`), as numbers: in region 0, below `1160`, the return slot or
in a range of `fwl` in the frame. -/
theorem dirty_mem {dl : List (Nat × Nat × Nat)} {fwl : List (Nat × Nat)}
    (hd : dirtyOk dl fwl = true) {q : Nat × Nat × Nat} (hq : q ∈ dl) :
    q.1 = 0 ∧ q.2.2 ≤ 1160 ∧ ((q.2.1 = 0 ∧ q.2.2 ≤ 8) ∨
      ∃ w ∈ fwl, w.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ w.1 + 8 + w.2 ∧ w.1 + w.2 ≤ frameBytes ∧ 0 < w.2) := by
  have := List.all_eq_true.mp hd q hq
  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, and_assoc] using this

/-- **A frame byte outside the handler's writes is in no dirty range** of a cut over `rs`. -/
theorem not_dirty {c : OpCtx} (H : HFrame c.toHCtx) {dl : List (Nat × Nat × Nat)}
    {fwl : List (Nat × Nat)} (hd : dirtyOk dl fwl = true) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hfw : ¬ frameW c fwl p) :
    ¬ InLim env dl p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, -, hq⟩ := dirty_mem hd hq
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  rw [hreg, hq0] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rcases hq with ⟨hlo, hhi⟩ | ⟨w, hw, hlo, hhi, hwn, hw0⟩
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · obtain ⟨nw, e, -⟩ := frame_at H hw0 hwn
    rw [base_toNat H] at h1 h2
    exact hfw (.inr ⟨w, hw, by rw [ProverX64V3Clmul.Runtime.inRange_iff nw, e]; omega⟩)

/-- **The handler's end so far at a cut over `rs`**, RSP `R`. -/
theorem op_end {c : OpCtx} (H : HFrame c.toHCtx) {dl : List (Nat × Nat × Nat)}
    {fwl : List (Nat × Nat)} (hdl : dirtyOk dl fwl = true) {B : Cut2} (hrs : B.rs = rs)
    (hd : B.dirty = dl) (hrsp : B.S.reg .rsp = some (.ptr 0 8))
    (hr15 : B.S.reg .r15 = some (.var 15)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {x : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (hg : Gh c.toHCtx x g)
    (hdf : st.data.df = false) : OpEnd c (frameW c fwl) st.data where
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
      exact not_dirty H hdl (by rw [regions_rs (k := k) hrs, hg.base]) hp hfw h
    · exact h
    · exact out_frame H _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h

/-- An entry register's ghost at a cut. -/
theorem var_reg {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k z.m0 8 (Out z) NoH B P g st) (r : Reg64) {v : Nat}
    (hv : (reg z.m0 r).toNat = v) : (B.envAt k g st.data).vars r.idx = BitVec.ofNat 64 v := by
  show g r.idx = _
  rw [hA.fixed.regs r]
  apply BitVec.eq_of_toNat_eq
  rw [show z.m0.regs.get64 r = reg z.m0 r from rfl, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hv ▸ (reg z.m0 r).isLt)]

/-- A known word of a cut's region 0 at `off + 8`, as the frame's word at `R + off`. -/
theorem frame_word {B : Cut2} (hrs : B.rs = rs) {P : (Nat → BitVec 64) → MachineData → Prop}
    {x : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH B P g st) (hg : Gh z x g) {off n : Nat} {v : Sym}
    (hw : ⟨0, off + 8, n, v⟩ ∈ B.words) {y : Nat}
    (hy : (v.eval (B.envAt k g st.data)).toNat = y) (hyn : y < 256 ^ n) :
    WordAt st.data.dmem (z.R + BitVec.ofNat 64 off) n y := by
  refine wordAt_of_digits hyn fun i hi ↦ ?_
  have := hA.m.known ⟨0, off + 8, n, v⟩ hw i hi
  have e : (B.envAt k g st.data).base 0 + BitVec.ofNat 64 (off + 8 + i) =
      z.R + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    rw [base_rs (k := k) hrs, hg.base, show off + 8 + i = (off + i) + 8 by omega,
      sub8_add _ _ (by omega), Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e] at this
  refine this.trans ?_
  rw [Sym.byteOf, hy, Nat.pow_mul]

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
