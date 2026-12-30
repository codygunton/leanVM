module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Err
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Put.Proof

/-!
# `walk::<Segment>`'s allocation path (x86-64): from `join2` to the next hint

`join2_next`: at `join2` (4328, the path's layout `Alloc.Cuts`), the machine stepped to `s1` with
the word `g^next_free` (`w`, ghost 27): the put (`Alloc.Put.put_next`, `PutKit`'s layout), then
`next_free + size` at `524(%rsp)` and the next hint.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH toNat_ofNat_lt wordAt_lt)
open LeanVM.Parameters (K ofK)

@[expose] public section

/-- **At `join2`**: the ghosts, the direction flag; the machine stepped to `s1` (its ranges
the entry's); the word `w` (ghost 27); both checks passed. -/
def PJ [Kraken.Labels] (c : HCtx) (ptr size nf : Nat) (s1 : SegMem GPow) (w : K)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c ptr size nf g ∧ d.df = false ∧ SegMem.SameRanges c.s s1 ∧ g 27 = w.lane.toBitVec ∧
    c.fp + ptr < maxCells ∧ nf + size ≤ maxCells ∧
    ∃ σ1 h1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1
      s1 tb1 c.m0 d

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

omit [Host] in
/-- **The pointer's cell** `fp + ptr`, both `u32`s. -/
theorem cellS_eval [Kraken.Labels] {env : Env} {fp p : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 p)
    (hfp : fp < 2 ^ 32) (hp : p < 2 ^ 32) : cellS.eval env = BitVec.ofNat 64 (fp + p) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 p) 0 4 = BitVec.ofNat 64 p := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show p < 2 ^ (8 * 4) by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [cellS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h30, h33, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, hb]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

omit [Host] in
/-- **`next_free + size`** as the code stores it at `1092(%rsp)`, below `2^32`. -/
theorem nf'S_eval [Kraken.Labels] {env : Env} {nf size : Nat}
    (h37 : env.vars 37 = BitVec.ofNat 64 nf) (h36 : ((env.vars 36).setWidth 32).toNat = size)
    (hlt : nf + size < 2 ^ 32) :
    ((Sym.un .trunc .W32 nf'S).eval env).toNat = nf + size := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 nf) 0 4 = BitVec.ofNat 64 nf := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show nf < 2 ^ (8 * 4) by omega)]
  simp only [nf'S, nfS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h37, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_setWidth, BitVec.toNat_add, hb]
  have h36' : (env.vars 36).toNat % 2 ^ 32 = size := by rw [← h36, BitVec.toNat_setWidth]
  rw [h36', toNat_ofNat_lt (by omega)]
  omega

/-- **From `join2`**: the put, then `next_free + size` at `524(%rsp)`, at the next hint
(`HandlerNext` with `s1.put (fp + ptr) (ofK w)`, `NextFreeAt`), or a stop entry. The lists of `s1` have room. -/
theorem join2_next (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : PathPre c ptr size nf) {s1 : SegMem GPow}
    {w : K} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH join2 (PJ c ptr size nf s1 w) g st) (hroom : Room ρ s1 1 1) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      HandlerNext c (fw c) kept (s1.put (c.fp + ptr) (ofK w)) st'.data ∧
      NextFreeAt c (nf + size) st'.data) ∨ ρ.Stp st') st := by
  obtain ⟨hg, hdf, hsr, h27, hpl, hnl, σ1, h1, tb1, hs⟩ := hA.p
  obtain ⟨hfp, hpt, -, -⟩ := nums H
  have hreg := regions_gh (k := k) (B := join2) (d := st.data) rfl hg
  have hb0 : (join2.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (join2.envAt k g st.data).base 1 = c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr : rspOf st.data = c.R := cut_rsp rfl rfl hA hg
  obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := join2) (d := st.data) H rfl rfl hg
  have E1 : HandlerEnd c (fw c) kept st.data :=
    exit_endG H.toHFrame hA h0 (by decide)
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hdf hd
  have hseg : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have := PutKit.cut_word hA (r := 0) (off := 8) (n := 8) (v := .ptr 1 0)
      (by simp [join2, mkCut, words, frameWords]) (x := c.sa.toNat)
      (by
        show ((join2.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]) c.sa.isLt
    rwa [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at this
  have hnf : WordAt st.data.dmem (c.R + 1092#64) 4 (nf + size) := by
    have := PutKit.cut_word hA (r := 0) (off := 1100) (n := 4) (v := .un .trunc .W32 nf'S)
      (by simp [join2, mkCut, words, nf'W]) (x := nf + size)
      (nf'S_eval hg.nf hg.size (by unfold maxCells at hnl; omega))
      (by unfold maxCells at hnl; omega)
    rwa [hb0, FrameAddress.sub8_add _ _ (by decide)] at this
  have hst := (Put.put_next (nf' := nf + size) (hp.at H.sites hs hsr hroom) hO hG hSp H.toHFrame hs hsr.1 hr hdf E1
    (cell := c.fp + ptr) (v := ofK w) (by unfold maxCells at hpl; omega)
    ((hA.m.regs .rbx _ rfl).trans (cellS_eval hg.fp hg.ptr hfp hpt))
    ((hA.m.regs .r14 _ rfl).trans h27) rfl rfl
    ((hA.m.regs .rdi _ rfl).trans (by
      show (join2.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])) hseg hnf)
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 4328) := hA.pc
  subst hpc
  exact hst

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
