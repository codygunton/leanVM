module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Xor
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: to `written(c)`

From `back`'s entry (4567) under `BackPre`, directives 4568 to 4575 store `aa`, `ab`, `ac` at
`32`, `24`, `96(%rsp)` and test the tag; `MUL`'s (`1`) falls to the back-solve (4576, `ObsC.C0`).
The walk is `Back.wX`; its two leaves share their state (`ok_X`).

- `leaf_readsPre`: a leaf of `wX` with those stores, at the machine `c.s`: `ReadsPre` (the
  machine changed since the handler's entry only in the frame, `mid_of_frame`);
- `entry_spec`: from 4567, 4576 under `ObsAPre` at `c.s`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH sub8_add)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back (gB entry limX wX gB_gh entry_at entry_regions
  wordAt_of_bytes ok_X ok_X_aa ok_X_ab ok_X_ac)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {isXor : Bool} {aa ab ac : Nat} {m : MachineData}

/-- **A leaf of `back`'s entry walk with its three stores**: `ReadsPre` at the machine `c.s`, RSP,
R12, RBP and R10 as at the entry. -/
theorem leaf_readsPre (H : OpPre c) (hF : ArithFrame c) (haa : aa < maxCells)
    (hab : ab < maxCells) (hac : ac < maxCells) (hB : BackPre c isXor aa ab ac m)
    (hfit : CountsFit 3 c.s) {S : SState} {st : MachineState}
    (hm : Match (entry.envAt k (gB c m ac) m) S st.data)
    (hW : writesWithin S limX = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (h12 : S.reg .r12 = some (.var 12)) (h7 : S.reg .rbp = some (.var 7))
    (h10 : S.reg .r10 = some (.var 10)) (h15 : S.reg .r15 = some (.var 15))
    (hwa : ∀ i < 8, findWrite 0 (40 + i) S.mem = some (.un .trunc .W32 (.var 12), i))
    (hwb : ∀ i < 8, findWrite 0 (32 + i) S.mem = some (.un .trunc .W32 (.var 7), i))
    (hwc : ∀ i < 8, findWrite 0 (104 + i) S.mem = some (.un (.bytes 0 4) .W64 (.var 34), i)) :
    ReadsPre c isXor aa ab ac c.s st.data := by
  have hmc : maxCells = 268435456 := rfl
  have hA := entry_at (k := k) H hB hac
  have hreg := entry_regions (k := k) (gB_gh hB) (d := m)
  have HF := H.toHFrame
  set env := entry.envAt k (gB c m ac) m
  have hv : ∀ r : Reg64, env.vars r.idx = reg m r := fun r ↦ hA.fixed.regs r
  have hR8 : 8 ≤ c.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- The walk's writes, as numbers.
  have hwalk : SameOutside m.dmem st.data.dmem fun p ↦
      (c.R.toNat + 24 ≤ p.toNat ∧ p.toNat < c.R.toNat + 40) ∨
        (c.R.toNat + 96 ≤ p.toNat ∧ p.toNat < c.R.toNat + 104) := by
    refine (hm.sameOutside_within hA.wf hW).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [hreg] at hb
    simp only [limX, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2 <;> rw [e8] at h1 h2
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  -- A frame word the walk did not write.
  have keepW : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 →
      (o + n ≤ 24 ∨ (40 ≤ o ∧ o + n ≤ 96) ∨ 104 ≤ o) →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n v := fun {o n v} hn hon hsep hw ↦
    hw.of_agree fun i hi ↦ hwalk _ fun hx ↦ by
      have := frame_in HF hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
      omega
  -- The leaf's words.
  have hb40 : c.R - 8#64 + BitVec.ofNat 64 40 = c.R + BitVec.ofNat 64 32 := sub8_add _ _ (by decide)
  have hb32 : c.R - 8#64 + BitVec.ofNat 64 32 = c.R + BitVec.ofNat 64 24 := sub8_add _ _ (by decide)
  have hb104 : c.R - 8#64 + BitVec.ofNat 64 104 = c.R + BitVec.ofNat 64 96 :=
    sub8_add _ _ (by decide)
  have haa' : aa < 2 ^ 32 := by rw [hmc] at haa; omega
  have hab' : ab < 2 ^ 32 := by rw [hmc] at hab; omega
  have hac' : ac < 2 ^ 32 := by rw [hmc] at hac; omega
  have hr12 : (reg m .r12).toNat = aa := hB.r12
  have hr7 : (reg m .rbp).toNat = ab := hB.rbp
  have aaW : WordAt st.data.dmem (c.R + 32#64) 8 aa := by
    have := hm.bytesAt_write (r := 0) (o := 40) (n := 8) (b := c.R - 8#64)
      (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) hwa
    rw [hb40] at this
    refine wordAt_of_bytes this ?_ (by omega)
    simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    rw [show env.vars 12 = reg m .r12 from hv .r12, hr12]
    omega
  have abW : WordAt st.data.dmem (c.R + 24#64) 8 ab := by
    have := hm.bytesAt_write (r := 0) (o := 32) (n := 8) (b := c.R - 8#64)
      (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) hwb
    rw [hb32] at this
    refine wordAt_of_bytes this ?_ (by omega)
    simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    rw [show env.vars 7 = reg m .rbp from hv .rbp, hr7]
    omega
  have acW : WordAt st.data.dmem (c.R + 96#64) 8 ac := by
    have := hm.bytesAt_write (r := 0) (o := 104) (n := 8) (b := c.R - 8#64)
      (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) hwc
    rw [hb104] at this
    refine wordAt_of_bytes this ?_ (by omega)
    show (Sym.bytesOf (gB c m ac 34) 0 4).toNat = ac
    have e34 : gB c m ac 34 = BitVec.ofNat 64 ac := by simp [gB]
    rw [e34]
    simp [Sym.bytesOf]
    omega
  -- The registers.
  have reg_of : ∀ (r : Reg64) (j : Nat), S.reg r = some (.var j) →
      reg st.data r = env.vars j := fun r j h ↦ hm.regs r _ h
  have hrsp' : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = c.R
    rw [show env.base 0 = c.R - 8#64 by simp [Env.base, hreg]]
    exact BitVec.sub_add_cancel _ _
  have r12' : reg st.data .r12 = reg m .r12 := (reg_of .r12 12 h12).trans (hv .r12)
  have r7' : reg st.data .rbp = reg m .rbp := (reg_of .rbp 7 h7).trans (hv .rbp)
  have r10' : reg st.data .r10 = reg m .r10 := (reg_of .r10 10 h10).trans (hv .r10)
  have r15' : reg st.data .r15 = reg m .r15 := (reg_of .r15 15 h15).trans (hv .r15)
  -- Memory since the handler's entry.
  have hk : Kept c.m0.dmem st.data.dmem := fun p hp ↦ hm.kept_ro hA.wf p (hB.kept p hp)
  have hs : SameOutside c.m0.dmem st.data.dmem fun p ↦ cellsW c p ∨
      (c.R.toNat + 24 ≤ p.toNat ∧ p.toNat < c.R.toNat + 40) ∨
        (c.R.toNat + 96 ≤ p.toNat ∧ p.toNat < c.R.toNat + 104) := fun p hp ↦
    (hwalk p fun h ↦ hp (.inr h)).trans (hB.same p fun h ↦ hp (.inl h))
  have hX : ∀ p, (cellsW c p ∨ (c.R.toNat + 24 ≤ p.toNat ∧ p.toNat < c.R.toNat + 40) ∨
      (c.R.toNat + 96 ≤ p.toNat ∧ p.toNat < c.R.toNat + 104)) →
      ∃ q ∈ frontW, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p := by
    rintro p ((h | h) | h | h)
    · exact ⟨(48, 8), by simp [frontW], h⟩
    · exact ⟨(112, 1), by simp [frontW], h⟩
    · obtain ⟨hnw, he, -⟩ := frame_range HF (o := 24) (k := 16) (by decide) (by decide)
      exact ⟨(24, 16), by simp [frontW],
        (ProverX64V3Clmul.Runtime.inRange_iff hnw).2 (by rw [he]; omega)⟩
    · obtain ⟨hnw, he, -⟩ := frame_range HF (o := 96) (k := 8) (by decide) (by decide)
      exact ⟨(96, 8), by simp [frontW],
        (ProverX64V3Clmul.Runtime.inRange_iff hnw).2 (by rw [he]; omega)⟩
  have hmid : Mid c isXor ac c.s st.data :=
    mid_of_frame H hF hrsp' (hm.df.trans hB.df) (r15'.trans hB.r15) hk hs hX hac acW
      (keepW (o := 48) (by decide) (by decide) (by decide) hB.acW)
      (keepW (o := 112) (by decide) (by decide) (by decide) hB.tag)
  refine { hmid with
    aaW := aaW
    abW := abW
    r10 := r10'.trans hB.r10
    r12 := ?_
    rbp := ?_
    nbump := H.pending.2
    fit := hfit }
  · rw [r12', BitVec.toNat_setWidth, hr12]; omega
  · rw [r7', BitVec.toNat_setWidth, hr7]; omega

/-- **From `back`'s entry to `written(c)`** for `MUL`: 4576 under `ObsAPre` at `c.s`. -/
theorem entry_spec (hR : ρ.Ok) (hI : HIn ρ c.toHCtx) (hp : Placed code k) (H : OpPre c) (hF : ArithFrame c) (haa : aa < maxCells)
    (hab : ab < maxCells) (hac : ac < maxCells) (hB : BackPre c false aa ab ac m)
    (hfit : CountsFit 3 c.s) :
    Eventually ρ.tr
      (fun st ↦ st.pc = Host.addrOf (k + 4576) ∧ ObsAPre c aa ab ac c.s st.data)
      ⟨m, Host.addrOf (k + 4567)⟩ := by
  have hA := entry_at (k := k) H hB hac
  refine At2.walkE hR hp hA (hI.cut hR (show (entry.envAt k (gB c m ac) m).regions = _ from entry_regions (gB_gh hB)) _) wX ⟨trivial, trivial, trivial⟩ ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  · -- the tag zero: `XOR`'s path, excluded
    obtain ⟨-, hc, -⟩ := hl
    have h0 := hc.1
    have hv5 : (entry.envAt k (gB c m ac) m).vars 5 = reg m .rdi := hA.fixed.regs .rdi
    have hdil : (reg m .rdi).toNat % 256 = 1 := by simpa [tagOf] using hB.dil
    have hz : (reg m .rdi).setWidth 8 = 1#8 :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, hdil])
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, hv5, hz] at h0
  · -- the tag one: `MUL`'s back-solve
    obtain ⟨hm, -, hpc⟩ := hl
    obtain ⟨hW, hrsp, h12, h7, h10, h15⟩ := ok_X
    have R := leaf_readsPre H hF haa hab hac hB hfit hm hW hrsp h12 h7 h10 h15 ok_X_aa ok_X_ab
      ok_X_ac
    exact .done _ ⟨hpc, { R with aaLt := haa, abLt := hab }⟩

end

#guard_axioms entry_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC
