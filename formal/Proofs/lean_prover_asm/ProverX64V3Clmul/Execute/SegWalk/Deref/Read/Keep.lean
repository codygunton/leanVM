module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Deref.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Leaf
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the frame kept, `Mid` at the exits

- `cover_D`: every frame offset is off the piece's dirty ranges or `fw`'s;
- `fw_of_num`: a frame byte at an offset of `fw` is `fw`'s;
- `keep_off`, `keep_word`, `keep_fw`: a frame byte (word) off a cut's dirty ranges, or outside
  `fw`, is as at the piece's entry;
- `mid_of_seg`, `mid_at`: `Mid` at a cut without born regions, the machine the read's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 kitDirty)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- Region 0's offset `j` (`R - 8 + j`) is `fw`'s: the return slot or one of `fwL`. -/
def fwOff (j : Nat) : Bool := decide (j < 8) || fwL.any fun q ↦ decide (q.1 + 8 ≤ j ∧ j < q.1 + 8 + q.2)

/-- A dirty range `q` misses region 0's offset `j`, and a range of the segment or the GOT slot
lies inside it. -/
def offOk (j : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (j < q.2.1 ∨ q.2.2 ≤ j)) || (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 8))

/-- **Every frame offset is off the piece's dirty ranges or `fw`'s.** -/
theorem cover_D : ∀ j < 2808, (kitDirty ++ readDirty).all (offOk j) = true ∨ fwOff j = true := by
  -- by blocks of 256 offsets: one `decide` over all 2808 recurses too deep in the kernel
  have h : ∀ i < 11, ∀ j < 256,
      (kitDirty ++ readDirty).all (offOk (256 * i + j)) = true ∨ fwOff (256 * i + j) = true := by
    decide +kernel
  intro j _
  have := h (j / 256) (by omega) (j % 256) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

theorem fwL_ok : fwL.all (fun q ↦ decide (0 < q.2 ∧ q.1 + q.2 ≤ 2800)) = true := by decide

end

public section

variable {c : OpCtx}

/-- **A frame byte at an offset of `fw`** is `fw`'s. -/
theorem fw_of_num (h8 : 8 ≤ c.R.toNat) (htop : c.R.toNat + 2800 ≤ 2 ^ 64) {p : BitVec 64}
    (hp1 : c.R.toNat - 8 ≤ p.toNat) (h : fwOff (p.toNat + 8 - c.R.toNat) = true) : fw c p := by
  have eo : ∀ j, j < 2800 → (c.R + BitVec.ofNat 64 j).toNat = c.R.toNat + j := fun j hj ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.R.toNat + j < 2 ^ 64 by omega)]
  unfold fwOff at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · left
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
    have hnw : NoWrap (c.R - 8#64) 8 := by unfold NoWrap; rw [e8]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8]
    simp only [decide_eq_true_eq] at h
    omega
  · obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 h
    simp only [decide_eq_true_eq] at hq'
    have hok := List.all_eq_true.1 fwL_ok q hq
    simp only [decide_eq_true_eq] at hok
    refine .inr ⟨q, hq, ?_⟩
    have hnw : NoWrap (c.R + BitVec.ofNat 64 q.1) q.2 := by
      unfold NoWrap; rw [eo q.1 (by omega)]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, eo q.1 (by omega)]
    omega

variable [Host] {k : Nat} {r : RC}

/-- **A frame byte off a cut's dirty ranges** (region 0's offset `j`) is as at the piece's
entry. -/
theorem keep_off (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {p : BitVec 64} {j : Nat} (hj : j < 2808)
    (hpj : p.toNat = r.c.R.toNat - 8 + j) (hoff : B.dirty.all (offOk j) = true) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  have hpe : p = r.c.R - 8#64 + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [hpj, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by rw [e8]; omega), e8]
  refine hA.frame p fun h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | (h | h) | h | h
  · rw [RowKit.RC.regions_gh (k := k) hrs hA.p.1] at hb
    have hq' := List.all_eq_true.1 hoff q hq
    simp only [offOk, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨n0, hn0⟩ : ∃ n0, q.1 = n0 := ⟨_, rfl⟩
    rw [hn0] at hb hq'
    have hlt : n0 < 3 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases n0 <;>
      simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · rw [e8] at h1 h2
      omega
    · have hap : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
      unfold Apart at hap
      rw [e8] at hap
      omega
    · have hap := (RowKit.RC.got_facts P.toLoc).2.2.1
      unfold Apart at hap
      rw [e8] at hap
      omega
  all_goals first
    | exact RowKit.RC.out_frame P j hj (hpe ▸ h)
    | exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (by
        have hm := P.fr.mapped j hj
        rwa [show (frameReg r.c.R).1 = r.c.R - 8#64 from rfl, ← hpe] at hm) h

/-- **A frame word off a cut's dirty ranges** is as at the piece's entry. -/
theorem keep_word (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {o n v : Nat} (hon : o + n ≤ 2800)
    (hoff : (List.range n).all (fun i ↦ B.dirty.all (offOk (o + 8 + i))) = true)
    (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  refine hw.of_agree fun i hi ↦ keep_off P hrs hA (j := o + 8 + i) (by omega) ?_
    (List.all_eq_true.1 hoff i (List.mem_range.2 hi))
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.c.R.toNat + o < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.c.R.toNat + o + i < 2 ^ 64 by omega)]
  omega

/-- **A frame byte outside `fw`** at a cut of the piece is as at the piece's entry. -/
theorem keep_fw (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hd : B.dirty = kitDirty ++ readDirty ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {p : BitVec 64}
    (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) (hfw : ¬ fw r.c p) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  have hnw : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
  have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
  rw [e8] at hpn
  rcases cover_D (p.toNat + 8 - r.c.R.toNat) (by omega) with h | h
  · exact keep_off P hrs hA (j := p.toNat + 8 - r.c.R.toNat) (by omega) (by omega)
      (by rw [hd, List.append_nil]; exact h)
  · exact absurd (fw_of_num h8 htop (by omega) h) hfw

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}

/-- **`Mid` at a cut's machine**: on its segment as `sc` (a step from the piece's entry, the rows'
counts as the handler's entry's), `nbump = 1`, `CountsFit 2`, RSP `R`, the direction flag clear,
R15 kept, the frame outside `fw` kept, and `Mid`'s words. -/
theorem mid_of_seg (P : r.Pre) (hfw : r.fw = fw r.c) {d : MachineData}
    (hS : r.Seg σc hc sc tbc d) (hrows : sc.seg.rows = r.c.s.seg.rows)
    (hrows' : sc.seg.rows = r.s.seg.rows) (hnb : sc.seg.nbump = 1) (hfit : CountsFit 2 sc)
    (hrg : SegMem.SameRanges r.c.s sc) (hcs : CacheSound sc)
    (hrsp : rspOf d = r.c.R) (hdf : d.df = false) (hr15 : reg d .r15 = reg r.m .r15)
    (hkeep : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p → ¬ fw r.c p →
      d.dmem.get? p = r.m.dmem.get? p)
    (hsegW : WordAt d.dmem r.c.R 8 r.c.sa.toNat)
    (hpendW : WordAt d.dmem (r.c.R + 176#64) 8 (r.c.sa + 48#64).toNat)
    (hfixW : WordAt d.dmem (r.c.R + 488#64) 8 (r.c.sa + 24#64).toNat)
    (hprogW : WordAt d.dmem (r.c.R + 88#64) 8 r.c.prog)
    (hcacheW : WordAt d.dmem (r.c.R + 496#64) 8 (r.c.sa + 192#64).toNat)
    (hfpW : WordAt d.dmem (r.c.R + 124#64) 4 r.c.fp)
    (hcntW : WordAt d.dmem (r.c.R + 160#64) 8
      (ProverAsm.Model.Segments.segCnt r.c.s (r.c.fp + opWord r.c 4 4))) : Mid r.c sc d := by
  have hrm : rspOf r.m = r.c.R := P.mid.rsp
  have hst : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n
      r.c.gh r.c.tb r.c.W σc hc sc tbc r.c.m0 d := by
    refine (SegStep.trans P.entry.2.1 P.entry.2.2 P.step hS.step P.own
      fun p h1 h2 ↦ ?_).mono fun p hp ↦ ?_
    · refine absurd ?_ h2
      show scratchRet r.m (r.c.S + 8) p
      unfold scratchRet at h1 ⊢
      rw [hrm, ← P.entry.1]
      exact h1
    · rcases hp with hp | hp
      · exact hp
      · rcases hp with hp | ⟨hp, -⟩
        · left
          unfold scratchRet at hp ⊢
          rw [hrm, ← P.entry.1] at hp
          exact hp
        · exact .inr hp
  obtain ⟨hra, hro⟩ := RowKit.RC.Seg.rows P hS hrows'
  obtain ⟨hF, hlk⟩ := RowKit.RC.Seg.frameOk P hS
  have hmk := P.mid.keep
  rw [hfw] at hmk
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hf ↦ (hkeep p hp hf).trans (hmk p hp hf)
    r15 := hr15.trans P.mid.r15
    step := ⟨σc, hc, tbc, hst, hra, RowKit.RC.Seg.on P hS hrsp hdf, hF, hlk, hro⟩
    entry := P.entry
    own := hS.own.trans P.own
    ownPaged := P.op.ownPaged
    ranges := hrg
    cache := hcs
    nbump := hnb
    fit := hfit
    rows := by rw [hrows]
    align := P.align
    segW := hsegW
    pendW := hpendW
    fixW := hfixW
    progW := hprogW
    cacheW := hcacheW
    fpW := hfpW
    cntW := hcntW }

/-- **`Mid` at a cut of the piece** without born regions, its machine on its segment as `sc`. -/
theorem mid_at (P : r.Pre) (hfw : r.fw = fw r.c) {B : Cut2}
    (hrs : B.rs = rs0 ++ []) (hd : B.dirty = kitDirty ++ readDirty ++ [])
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st)
    (hS : r.Seg σc hc sc tbc st.data) (hrows : sc.seg.rows = r.c.s.seg.rows)
    (hrows' : sc.seg.rows = r.s.seg.rows) (hnb : sc.seg.nbump = 1) (hfit : CountsFit 2 sc)
    (hrg : SegMem.SameRanges r.c.s sc) (hcs : CacheSound sc)
    (hprogW : WordAt r.m.dmem (r.c.R + 88#64) 8 r.c.prog)
    (hcacheW : WordAt r.m.dmem (r.c.R + 496#64) 8 (r.c.sa + 192#64).toNat)
    (hfpW : WordAt r.m.dmem (r.c.R + 124#64) 4 r.c.fp)
    (hcntW : WordAt st.data.dmem (r.c.R + 160#64) 8
      (ProverAsm.Model.Segments.segCnt r.c.s (r.c.fp + opWord r.c 4 4))) : Mid r.c sc st.data := by
  have hseg : WordAt st.data.dmem r.c.R 8 r.c.sa.toNat := by
    have h := keep_word P hrs hA (o := 0) (n := 8) (v := r.c.sa.toNat) (by decide)
      (by rw [hd]; decide) (by rw [BitVec.add_zero]; exact P.segW)
    rwa [BitVec.add_zero] at h
  exact mid_of_seg P hfw hS hrows hrows' hnb hfit hrg hcs (RowKit.RC.rsp_at hrs hrsp hA) hA.p.2.1
    ((hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15))
    (fun p hp hf ↦ keep_fw P hrs hd hA hp hf) hseg
    (keep_word P hrs hA (o := 176) (by decide) (by rw [hd]; decide) P.pendW)
    (keep_word P hrs hA (o := 488) (by decide) (by rw [hd]; decide) P.fixW)
    (keep_word P hrs hA (o := 88) (by decide) (by rw [hd]; decide) hprogW)
    (keep_word P hrs hA (o := 496) (by decide) (by rw [hd]; decide) hcacheW)
    (keep_word P hrs hA (o := 124) (by decide) (by rw [hd]; decide) hfpW) hcntW

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
