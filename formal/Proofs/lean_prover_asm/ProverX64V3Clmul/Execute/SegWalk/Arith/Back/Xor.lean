module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Steps
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `XOR`

From `back`'s entry (4567) under `BackPre`, `XOR`'s path stores `aa`, `ab`, `ac` at `32`, `24`,
`96(%rsp)` and jumps to `reads`' entry (8895): there `ReadsPre` at the machine `backRun` leaves,
which for `XOR` is the entry's (`back_xor`). The machine's memory changed since the handler's
entry only in the frame (`cells`' `48` and tag, these three words), so `Mid` comes from
`mid_of_frame`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH known_of_wordAt sub8_add)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (hiOf Gh regions_rs base_rs wf_rs)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **`back`'s ghosts**: the fixed ones of its entry `m` with `fsz = 8`; `cells`' `fp`, program,
pc and op word; `ac` (`34`). -/
def gB [Kraken.Labels] (c : OpCtx) (m : MachineData) (ac : Nat) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j
  else if j = 30 then BitVec.ofNat 64 c.fp else if j = 31 then BitVec.ofNat 64 c.prog
  else if j = 32 then BitVec.ofNat 64 c.pc else if j = 33 then BitVec.ofNat 64 (hiOf c)
  else if j = 34 then BitVec.ofNat 64 ac else 0

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {isXor : Bool} {aa ab ac : Nat} {m : MachineData}

theorem gB_fixed (c : OpCtx) (m : MachineData) (ac : Nat) : Fixed m 8 (gB c m ac) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gB, this, ↓reduceIte]
    exact fixedG_reg m 8 r
  ret := by simp [gB, fixedG]
  base := by simp [gB, fixedG]

theorem gB_gh (hB : BackPre c isXor aa ab ac m) : Gh c.toHCtx (hiOf c) (gB c m ac) where
  base := by
    show fixedG m 8 17 = _
    simp [fixedG, hB.rsp]
  fp := rfl
  prog := rfl
  pc := rfl
  hi := rfl

/-- The frame's region at `back`'s entry. -/
theorem entry_regions {g : Nat → BitVec 64} (hg : Gh c.toHCtx (hiOf c) g) {d : MachineData} :
    (entry.envAt k g d).regions = [(c.R - 8#64, CellsKit.frameBytes + 8)] := by
  rw [regions_rs (k := k) rfl, hg.base]

/-- **`back`'s entry is at the cut `entry`**. -/
theorem entry_at (H : OpPre c) (hB : BackPre c isXor aa ab ac m) (hac : ac < maxCells) :
    At2 k m 8 (fun _ ↦ False) NoH entry (fun _ _ ↦ True) (gB c m ac)
      ⟨m, Host.addrOf (k + 4567)⟩ where
  pc := rfl
  fixed := gB_fixed c m ac
  wf := wf_rs H.toHFrame rfl (gB_gh hB) fun i hi ↦ hB.kept _ (H.frame.mapped i hi)
  m := by
    have hfx := gB_fixed c m ac
    have b0 : (entry.envAt k (gB c m ac) m).base 0 = c.R - 8#64 := by
      rw [base_rs (k := k) rfl]; exact (gB_gh hB).base
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [entry, CellsKit.mkCut, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf m = (entry.envAt k (gB c m ac) m).base 0 + BitVec.ofInt 64 8
        rw [b0, hB.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · exact (hfx.regs .r12).symm
      · exact (hfx.regs .rbp).symm
      · exact (hfx.regs .rdi).symm
      · exact (hfx.regs .r10).symm
      · exact (hfx.regs .r15).symm
    · simp only [entry, CellsKit.mkCut, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      change m.dmem.get? ((entry.envAt k (gB c m ac) m).base 0 + BitVec.ofNat 64 (56 + i)) =
        some (Sym.byteOf (gB c m ac 34) i)
      rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hB.acW) (by
        show (BitVec.ofNat 64 ac).toNat = ac
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold maxCells at hac; omega)]) i hi
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer _ _ _ _ _ _ _ h := h
  born r hr := by cases hr
  p := trivial

omit [Host] in
/-- A word written by a leaf, read back. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64} {n v : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat = v) (hv : v < 256 ^ n) :
    WordAt d a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    rw [h i (by simpa using hi)]
    simp [Sym.byteOf, hx, Nat.pow_mul]

/-- **`back`'s contract for `XOR`**. -/
theorem back_xor (hR : ρ.Ok) (hI : HIn ρ c.toHCtx) (hp : Placed code k) : BackSpec ρ k c true := by
  intro aa ab ac m H hF haa hab hac hB hfit _
  have hmc : maxCells = 268435456 := rfl
  have hA := entry_at (k := k) H hB hac
  have hg := gB_gh hB
  have hreg := entry_regions (k := k) hg (d := m)
  have HF := H.toHFrame
  refine At2.walkE hR hp hA (hI.cut hR (show (entry.envAt k (gB c m ac) m).regions = _ from hreg) _) wX ⟨trivial, trivial, trivial⟩ ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  · -- the tag zero: `reads`' entry
    obtain ⟨hm, -, hpc⟩ := hl
    obtain ⟨hW, hrsp, h12, h7, h10, h15⟩ := ok_X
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
        (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_X_aa
      rw [hb40] at this
      refine wordAt_of_bytes this ?_ (by omega)
      simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
      rw [show env.vars 12 = reg m .r12 from hv .r12, hr12]
      omega
    have abW : WordAt st.data.dmem (c.R + 24#64) 8 ab := by
      have := hm.bytesAt_write (r := 0) (o := 32) (n := 8) (b := c.R - 8#64)
        (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_X_ab
      rw [hb32] at this
      refine wordAt_of_bytes this ?_ (by omega)
      simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
      rw [show env.vars 7 = reg m .rbp from hv .rbp, hr7]
      omega
    have acW : WordAt st.data.dmem (c.R + 96#64) 8 ac := by
      have := hm.bytesAt_write (r := 0) (o := 104) (n := 8) (b := c.R - 8#64)
        (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_X_ac
      rw [hb104] at this
      refine wordAt_of_bytes this ?_ (by omega)
      show (Sym.bytesOf (gB c m ac 34) 0 4).toNat = ac
      have e34 : gB c m ac 34 = BitVec.ofNat 64 ac := by simp [gB]
      rw [e34]
      simp [Sym.bytesOf]
      omega
    -- The registers.
    have reg_of : ∀ (r : Reg64) (j : Nat), wX.S0.reg r = some (.var j) →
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
    have hmid : Mid c true ac c.s st.data :=
      mid_of_frame H hF hrsp' (hm.df.trans hB.df) (r15'.trans hB.r15) hk hs hX hac acW
        (keepW (o := 48) (by decide) (by decide) (by decide) hB.acW)
        (keepW (o := 112) (by decide) (by decide) (by decide) hB.tag)
    refine .done _ (.inl ⟨hpc, c.s, rfl, { hmid with
      aaW := aaW
      abW := abW
      r10 := r10'.trans hB.r10
      r12 := ?_
      rbp := ?_
      nbump := H.pending.2
      fit := hfit }⟩)
    · rw [r12', BitVec.toNat_setWidth, hr12]; omega
    · rw [r7', BitVec.toNat_setWidth, hr7]; omega
  · -- the tag not zero: `MUL`'s path, excluded
    obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 5) (.var 5)) (.lit 0)).eval
        (entry.envAt k (gB c m ac) m) = false := hc.1
    have hv5 : (entry.envAt k (gB c m ac) m).vars 5 = reg m .rdi := hA.fixed.regs .rdi
    have hdil : (reg m .rdi).toNat % 256 = 0 := by simpa [tagOf] using hB.dil
    have hz : (reg m .rdi).setWidth 8 = 0#8 :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, hdil])
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, hv5, hz] at h0

end

#guard_axioms back_xor

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
