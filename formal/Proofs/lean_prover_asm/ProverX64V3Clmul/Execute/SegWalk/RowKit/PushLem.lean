module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushQ

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push's values

- `hdr_arith`, `n3_8`, `lastHdr_eval`: the last chunk's header as `cmovne` forms it;
- `leaf_rsp`: RSP after a leaf;
- `tA_eq`, `tA_load`, `tA_in`: table `t`'s frame bytes through region 0;
- `drained_seg`: the drain's end's leaf (`nbump = 0`): the machine on its segment as `sZ`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (eq64)

public section

/-- `P + 24 (x + 1) - 24`, as `(n + 2 n) · 8` and `-24`. -/
theorem hdr_arith (P : BitVec 64) (x : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 P (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 (x + 1))
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 (x + 1)) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 (2 ^ 64 - 24)) = P + BitVec.ofNat 64 (24 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 (2 ^ 64 - 24) = -24 by decide, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 x = y
  show P + ((y + 1) + (y + 1) * 2) * 8 + -24 = P + 24 * y
  ring

/-- `P + 24 x`, as `(x + 2 x) · 8`. -/
theorem n3_8 (P : BitVec 64) (x : Nat) :
    P + BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 x)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
      P + BitVec.ofNat 64 (24 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 x = y
  show P + (y + y * 2) * 8 = P + 24 * y
  ring

/-- **The last chunk's header** (`lastHdrOf`) for `x + 1` chunks. -/
theorem lastHdr_eval [Kraken.Labels] {E : Env} {Pv nv : Sym} {P : BitVec 64} {x : Nat}
    (hP : Pv.eval E = P) (hn : nv.eval E = BitVec.ofNat 64 (x + 1)) (hx : x + 1 < 2 ^ 64) :
    (lastHdrOf Pv nv).eval E = P + BitVec.ofNat 64 (24 * x) := by
  have hne : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (nv.eval E) (nv.eval E))
      (BitVec.ofNat 64 0) = false := by
    rw [hn, and64_self, eq64 hx (by decide)]; simp
  show (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (nv.eval E) (nv.eval E))
      (BitVec.ofNat 64 0)) = true then
      BinOp.apply .add .W64 (BinOp.apply .add .W64 (Pv.eval E) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (nv.eval E) (BinOp.apply .mul .W64 (nv.eval E)
          (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 (2 ^ 64 - 24))
      else nv.eval E) = _
  rw [hne, hP, hn]
  exact hdr_arith P x

variable [Host] {k : Nat} {r : DC}

namespace DC

/-- **RSP after a leaf** from a cut whose region 0 is the frame. -/
theorem leaf_rsp {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d d' : MachineData} {S : SState}
    (hm : Match (A.envAt k g d) S d') {o : Int} (h : S.reg .rsp = some (.ptr 0 o)) :
    rspOf d' = r.c.R - 8#64 + BitVec.ofInt 64 o := by
  show d'.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 o = _
  rw [(RC.base_gh (k := k) hrs hg).1]

omit [Host] in
/-- Region 0's offset `T.off + 8 + j` is table `t`'s byte `j`. -/
theorem tA_eq {T : DT} (hTr : r.T = T) (j : Nat) :
    r.c.R - 8#64 + BitVec.ofNat 64 (T.off + 8 + j) = r.tA + BitVec.ofNat 64 j := by
  rw [← hTr, r.Tok.hoff, BitVec.ofNat_add, BitVec.ofNat_add]
  show r.c.R - (8 : BitVec 64) + (BitVec.ofNat 64 (rowsOff r.t) + (8 : BitVec 64) +
    BitVec.ofNat 64 j) = r.c.R + BitVec.ofNat 64 (rowsOff r.t) + BitVec.ofNat 64 j
  ring

/-- A load of table `t`'s word at `j` through region 0. -/
theorem tA_load {T : DT} (hTr : r.T = T) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ more) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    {o j v : Nat} (ho : o = T.off + 8 + j) (hw : WordAt d.dmem (r.tA + BitVec.ofNat 64 j) 8 v) :
    (Sym.load 0 o 8).eval (B.envAt k g d) = BitVec.ofNat 64 v := by
  refine Arith.Reads.load_of (RC.base_gh (k := k) hrs hg).1 ?_
  rw [ho, tA_eq hTr]
  exact hw

/-- Table `t`'s 32 bytes: no wrap, their numbers. -/
theorem tA_nums (P : r.Loc) :
    NoWrap r.tA 32 ∧ r.tA.toNat = r.c.R.toNat + rowsOff r.t ∧ 1152 ≤ rowsOff r.t ∧
      rowsOff r.t ≤ 1424 ∧ 8 ≤ r.c.R.toNat ∧ r.c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hk : 1152 ≤ rowsOff r.t ∧ rowsOff r.t ≤ 1424 :=
    (show ∀ u < 6, 1152 ≤ rowsOff u ∧ rowsOff u ≤ 1424 by decide) _ r.Tok.ht
  obtain ⟨h8, -, htop⟩ := RC.frame_nums P
  have e : r.tA.toNat = r.c.R.toNat + rowsOff r.t :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  exact ⟨by unfold NoWrap; omega, e, hk.1, hk.2, h8, htop⟩

/-- A byte of region 0 at `T.off + 8 + j`, `j + n ≤ 32`, is table `t`'s. -/
theorem tA_in (P : r.Loc) {T : DT} (hTr : r.T = T) {j n : Nat} (hjn : j + n ≤ 32)
    {a : BitVec 64} (ha : InRange (r.c.R - 8#64 + BitVec.ofNat 64 (T.off + 8 + j)) n a) :
    InRange r.tA 32 a := by
  rw [tA_eq hTr] at ha
  exact inRange_of_off (tA_nums P).1 hjn ha

/-- **A drain's end's leaf's write ranges**: `nbump` at `265` of the segment, and frame bytes below
the rows' area (the row's index at `48(%rsp)`, a callee's return slot, the bytes a table stages for
its row). -/
@[expose] def DrainedLim (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, q = (1, 265, 266) ∨ (q.1 = 0 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ 1160)

omit [Host] in
theorem drainedLim_ok {lim : List (Nat × Nat × Nat)} (hl : DrainedLim lim) : limOk lim = true :=
  List.all_eq_true.2 fun q hq ↦ by
    rcases hl q hq with rfl | ⟨h1, -, h2⟩
    · rfl
    · simp [h1, h2]

/-- **The drain's end's leaf**: `nbump = 0` at `265` of the segment, the frame's writes (`lim`,
`DrainedLim`); the machine on its segment as `sZ`. -/
theorem drained_seg (P : r.Loc) {T : DT} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k (drainedCut T) r.qDrained g st) {S : SState}
    {d' : MachineData} (hm : Match ((drainedCut T).envAt k g st.data) S d')
    (hk : Kept st.data.dmem d'.dmem) {lim : List (Nat × Nat × Nat)} (hl : DrainedLim lim)
    (hso : SameOutside st.data.dmem d'.dmem (InLim ((drainedCut T).envAt k g st.data) lim))
    (hw : ∀ i < 1, findWrite 1 (265 + i) S.mem = some (.lit 0, i)) :
    ∃ σc hc tbc, r.Seg σc hc r.sZ tbc d' := by
  obtain ⟨hg, hdf, ⟨σc, hc, tbc, hS, -⟩, -⟩ := hA.p
  have hrs : (drainedCut T).rs = rs0 ++ [] := rfl
  obtain ⟨h0, h1, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hcls : ∀ a, InLim ((drainedCut T).envAt k g st.data) lim a →
      InRange (r.c.sa + 265#64) 1 a ∨ r.Fr a := by
    intro a ha
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    rcases hl q hq with rfl | ⟨hq0, hlo, hhi⟩
    · rw [Env.base_eq h1] at hin; exact .inl hin
    · obtain ⟨j, lo, hi⟩ := q
      dsimp only at hq0 hlo hhi hin
      subst hq0
      rw [Env.base_eq h0] at hin
      exact .inr (inRange_of_off P.fr.noWrap (by omega) hin)
  obtain ⟨hk1, hso1, -, hheld⟩ := held_frame P hS hk (X := InRange (r.c.sa + 265#64) 1)
    (hso.mono hcls)
  have w0 : WordAt d'.dmem (r.c.sa + BitVec.ofNat 64 265) 1 0 :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 265) (n := 1) (by decide) (v := .lit 0)
      hw rfl (by decide) (by decide)
  have H1 := H.nbumpZero hk1 hso1 (w0.of_agree fun i hi ↦ patch_out (seg_not_fr P hS
    (inRange_of_off hnwS (o := 265) (k := 1) (by decide) (inRange_off0 hi))))
  have H2 : SegHeld σc d'.dmem r.c.sa hc r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
    hheld rfl H1
  refine ⟨σc, hc, tbc, RC.Seg.write (sc' := r.sZ) P hS (RC.rsp_at hrs rsp_mkCut hA) hdf (X := fun a ↦ InRange r.c.sa 272 a) hk (hso.mono fun a ha ↦ ?_) rfl rfl
    (fun p h ↦ .inl h) H2⟩
  rcases RC.inLim_cls P h0 h1 (lim := lim) (drainedLim_ok hl) ha with h | h | h
  · exact .inl h
  · obtain ⟨q, hq, -⟩ := h
    obtain ⟨hq, h3⟩ := List.mem_filter.1 hq
    rcases hl q hq with rfl | ⟨h0q, -⟩
    · simp at h3
    · simp [h0q] at h3
  · exact .inr h

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
