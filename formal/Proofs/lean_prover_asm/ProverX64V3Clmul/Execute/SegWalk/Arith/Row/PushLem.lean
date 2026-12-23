module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.PushQ
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push's values

- `hdr_arith`, `n3_8`, `lastHdr_eval`: the last chunk's header as `cmovne` forms it;
- `leaf_rsp`: RSP after a leaf;
- `tA_eq`, `tA_load`, `tA_in`: table `t`'s frame bytes through region 0;
- `drained_seg`: the drain's end's leaf (`nbump = 0`): the machine on its segment as `sZ`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (eq64)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (inLim_range patch_out)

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

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **RSP after a leaf** from a cut whose region 0 is the frame. -/
theorem leaf_rsp {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d d' : MachineData} {S : SState}
    (hm : Match (A.envAt k g d) S d') {o : Int} (h : S.reg .rsp = some (.ptr 0 o)) :
    rspOf d' = r.c.R - 8#64 + BitVec.ofInt 64 o := by
  show d'.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 o = _
  rw [(base_gh (k := k) hrs hg).1]

omit [Host] in
/-- Region 0's offset `T.off + 8 + j` is table `t`'s byte `j`. -/
theorem tA_eq {T : Tbl} (hTr : r.T = T) (j : Nat) :
    r.c.R - 8#64 + BitVec.ofNat 64 (T.off + 8 + j) = r.tA + BitVec.ofNat 64 j := by
  rw [← hTr, T_off, BitVec.ofNat_add, BitVec.ofNat_add]
  show r.c.R - (8 : BitVec 64) + (BitVec.ofNat 64 (rowsOff r.t) + (8 : BitVec 64) +
    BitVec.ofNat 64 j) = r.c.R + BitVec.ofNat 64 (rowsOff r.t) + BitVec.ofNat 64 j
  ring

/-- A load of table `t`'s word at `j` through region 0. -/
theorem tA_load {T : Tbl} (hTr : r.T = T) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ more) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    {o j v : Nat} (ho : o = T.off + 8 + j) (hw : WordAt d.dmem (r.tA + BitVec.ofNat 64 j) 8 v) :
    (Sym.load 0 o 8).eval (B.envAt k g d) = BitVec.ofNat 64 v := by
  refine Reads.load_of (base_gh (k := k) hrs hg).1 ?_
  rw [ho, tA_eq hTr]
  exact hw

/-- Table `t`'s 32 bytes: no wrap, their numbers. -/
theorem tA_nums (P : r.Pre) :
    NoWrap r.tA 32 ∧ r.tA.toNat = r.c.R.toNat + rowsOff r.t ∧ 1152 ≤ rowsOff r.t ∧
      rowsOff r.t ≤ 1184 ∧ 8 ≤ r.c.R.toNat ∧ r.c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hk : 1152 ≤ rowsOff r.t ∧ rowsOff r.t ≤ 1184 := by unfold RC.t tableOf; split <;> decide
  obtain ⟨h8, -, htop⟩ := frame_nums P
  have e : r.tA.toNat = r.c.R.toNat + rowsOff r.t :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  exact ⟨by unfold NoWrap; omega, e, hk.1, hk.2, h8, htop⟩

/-- A byte of region 0 at `T.off + 8 + j`, `j + n ≤ 32`, is table `t`'s. -/
theorem tA_in (P : r.Pre) {T : Tbl} (hTr : r.T = T) {j n : Nat} (hjn : j + n ≤ 32)
    {a : BitVec 64} (ha : InRange (r.c.R - 8#64 + BitVec.ofNat 64 (T.off + 8 + j)) n a) :
    InRange r.tA 32 a := by
  rw [tA_eq hTr] at ha
  exact inRange_of_off (tA_nums P).1 hjn ha

/-- **The drain's end's leaf**: `nbump = 0` at `265` of the segment, the frame's writes; the
machine on its segment as `sZ`. -/
theorem drained_seg (P : r.Pre) {T : Tbl} (hT : T = mulT ∨ T = xorT) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k (drainedCut T) r.qDrained g st) {S : SState}
    {d' : MachineData} (hm : Match ((drainedCut T).envAt k g st.data) S d')
    (hk : Kept st.data.dmem d'.dmem)
    (hso : SameOutside st.data.dmem d'.dmem
      (InLim ((drainedCut T).envAt k g st.data) ((0, 0, 8) :: limDrained)))
    (hw : ∀ i < 1, findWrite 1 (265 + i) S.mem = some (.lit 0, i)) :
    ∃ σc hc tbc, r.Seg σc hc r.sZ tbc d' := by
  obtain ⟨hg, hdf, ⟨σc, hc, tbc, hS, -⟩, -⟩ := hA.p
  have hrs : (drainedCut T).rs = rs0 ++ [] := by rcases hT with rfl | rfl <;> rfl
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hcls : ∀ a, InLim ((drainedCut T).envAt k g st.data) ((0, 0, 8) :: limDrained) a →
      InRange (r.c.sa + 265#64) 1 a ∨ r.Fr a := by
    intro a ha
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    simp only [limDrained, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only at hin
    · rw [Env.base_eq h0] at hin; exact .inr (inRange_of_off P.fr.noWrap (by decide) hin)
    · rw [Env.base_eq h0] at hin; exact .inr (inRange_of_off P.fr.noWrap (by decide) hin)
    · rw [Env.base_eq h1] at hin; exact .inl hin
  obtain ⟨hk1, hso1, -, hheld⟩ := held_frame P hS hk (X := InRange (r.c.sa + 265#64) 1)
    (hso.mono hcls)
  have w0 : WordAt d'.dmem (r.c.sa + BitVec.ofNat 64 265) 1 0 :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 265) (n := 1) (by decide) (v := .lit 0)
      hw rfl (by decide) (by decide)
  have H1 := H.nbumpZero hk1 hso1 (w0.of_agree fun i hi ↦ patch_out (seg_not_fr P hS
    (inRange_of_off hnwS (o := 265) (k := 1) (by decide) (inRange_off0 hi))))
  have H2 : SegHeld σc d'.dmem r.c.sa hc r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
    hheld rfl H1
  refine ⟨σc, hc, tbc, Seg.write (sc' := r.sZ) P hS (rsp_at hrs (rsp_cuts _ (by rcases hT with rfl | rfl <;>
    simp [cuts])) hA) hdf (X := fun a ↦ InRange r.c.sa 272 a) hk (hso.mono fun a ha ↦ ?_) rfl rfl
    (fun p h ↦ .inl h) H2⟩
  rcases inLim_cls P h0 h1 (lim := (0, 0, 8) :: limDrained) (by decide) ha with h | h | h
  · exact .inl h
  · obtain ⟨q, hq, -⟩ := h
    simp [limDrained] at hq
  · exact .inr h

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
