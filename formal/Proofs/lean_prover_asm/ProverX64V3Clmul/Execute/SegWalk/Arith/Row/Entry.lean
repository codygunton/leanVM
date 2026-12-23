module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Setup
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the entry

- `kept_word`, `pc_word`, `fp_word`: the loop's words outside `fw` at the piece's entry;
- `out_frame`, `out_seg`: the frame and the segment are not the callees' outer memory;
- `entry_wf`, `entry_match`, `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-! ## The frame's words -/

/-- A byte of the frame at `R + o`, `o` outside every range of `fw`, is not `fw`'s. -/
theorem not_fw (P : r.Pre) {o : Nat} (ho : o < 2800)
    (hsep : ∀ q ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32), (192, errBytes),
      (472, 8), (528, 4), (rowsOff 0, 64), (2048, 32)], o < q.1 ∨ q.1 + q.2 ≤ o) :
    ¬ fw r.c (r.c.R + BitVec.ofNat 64 o) := by
  have H := P.op.toHFrame
  have hp := frame_in H (o := o) (k := 1) (by decide) (by omega) (inRange_off0 (by decide) :
    InRange (r.c.R + BitVec.ofNat 64 o) 1 (r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 0))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp
  rintro (h | ⟨q, hq, h⟩)
  · unfold InRange at h
    have e : r.c.R + BitVec.ofNat 64 o - (r.c.R - 8#64) = BitVec.ofNat 64 (o + 8) := by
      rw [BitVec.ofNat_add]; ring
    rw [e, FrameAddress.toNat_ofNat_lt (by omega)] at h
    omega
  · have hq' := hsep q hq
    simp only [rowsOff, errBytes, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · have := frame_in H (by decide) (by decide) h
      omega

/-- **A word of the frame outside `fw`** at the handler's entry, kept at the piece's entry. -/
theorem kept_word (P : r.Pre) {o n v : Nat} (hon : o + n ≤ 2800)
    (hsep : ∀ q ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32), (192, errBytes),
      (472, 8), (528, 4), (rowsOff 0, 64), (2048, 32)], o + n ≤ q.1 ∨ q.1 + q.2 ≤ o)
    (h : WordAt r.c.m0.dmem (r.c.R + BitVec.ofNat 64 o) n v) :
    WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    have e : r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = r.c.R + BitVec.ofNat 64 (o + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    exact P.pre.keep _ ((frame_range P.op.toHFrame (o := o + i) (k := 1) (by decide)
      (by omega)).2.2 _ (by
        have := inRange_off0 (b := r.c.R + BitVec.ofNat 64 (o + i)) (n := 1) (i := 0) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this))
      (not_fw P (by omega) fun q hq ↦ by have := hsep q hq; omega)

/-- The loop's pc at `12(%rsp)` at the piece's entry. -/
theorem pc_word (P : r.Pre) : WordAt r.m.dmem (r.c.R + 12#64) 4 r.c.pc :=
  kept_word P (o := 12) (by decide) (by decide) P.op.opLocals.pc32

/-- The loop's `fp` at `124(%rsp)` at the piece's entry. -/
theorem fp_word (P : r.Pre) : WordAt r.m.dmem (r.c.R + 124#64) 4 r.c.fp :=
  kept_word P (o := 124) (by decide) (by decide) P.op.opLocals.fp32

/-! ## The entry -/

/-- No byte of a region apart from the rows' blocks is one of theirs. -/
theorem not_rows (P : r.Pre) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : ∀ b ∈ rowBlocks r.c.rs, Apart b.1 b.2 a n) :
    ∀ i < n, ¬ InRegions (rowBlocks r.c.rs) (a + BitVec.ofNat 64 i) := fun _ hi ⟨b, hb, hin⟩ ↦
  not_inRange_of_apart' (P.rows.live b hb).2.2 hnw (hap b hb) hin (inRange_off0 hi)

/-- The frame is not the callees' outer memory. -/
theorem out_frame (P : r.Pre) : ∀ i < 2808, ¬ r.O (r.c.R - 8#64 + BitVec.ofNat 64 i) :=
  fun i hi ho ↦ ho.elim (FrameAddress.out_frame P.hf i hi)
    (not_rows P P.fr.noWrap P.rows.frame i hi)

/-- The segment is not the callees' outer memory. -/
theorem out_seg (P : r.Pre) : ∀ i < 272, ¬ r.O (r.c.sa + BitVec.ofNat 64 i) :=
  fun i hi ho ↦ ho.elim (FrameAddress.out_seg P.hf i hi)
    (not_rows P (P.on.held.disj.1 _ List.mem_cons_self)
      (fun b hb ↦ P.off.seg b hb _ List.mem_cons_self) i hi)

/-- **The entry's environment is well formed.** -/
theorem entry_wf (P : r.Pre) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    (hmF : Mapped d.dmem (r.c.R - 8#64) 2808) (hmS : Mapped d.dmem r.c.sa 272)
    (hmG : Mapped d.dmem (gotAddr "malloc") 8) : (entry.envAt k g d).WFRo := by
  have hreg := regions_gh (k := k) (B := entry) (more := []) rfl hg (d := d)
  obtain ⟨-, hgnw, hFG, hSG, -⟩ := got_facts P
  have hFS : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨hmF, P.fr.noWrap⟩, ⟨hmS, P.on.held.disj.1 _ List.mem_cons_self⟩, ⟨hmG, hgnw⟩,
      trivial⟩) ?_
  intro i j b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hi : i < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hj : j < 3 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases i <;> interval_cases j <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact hFS | exact hFS.symm | exact hFG | exact hFG.symm
    | exact hSG | exact hSG.symm

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (P : r.Pre) : Match (entry.envAt k r.gE r.m) entry.S r.m := by
  have hg := gE_gh P
  have hfx : Fixed r.m 8 r.gE := gE_fixed
  have M := P.pre.toMid
  obtain ⟨b0, b1, b2⟩ := base_gh (k := k) (B := entry) (more := []) rfl hg (d := r.m)
  obtain ⟨hgw, -⟩ := got_facts P
  have hacl : r.ac < 268435456 := M.acLt
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf r.m = (entry.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg r.m .rbx = (Sym.bin .add .W64 acS (.lit 1)).eval (entry.envAt k _ r.m)
      have h30 : (entry.envAt k r.gE r.m).vars 30 = BitVec.ofNat 64 r.ac := hg.ac
      simp only [acS, Sym.eval, h30]
      rw [Reads.add1_64]
      apply BitVec.eq_of_toNat_eq
      rw [P.pre.rbx, FrameAddress.toNat_ofNat_lt (x := r.ac + 1) (by omega)]
    · exact (hfx.regs .r15).symm
  · simp only [entry, mkCut, baseWords, acWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((entry.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k _ r.m)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.tag)
        (by show (r.gE 32).toNat = _; rw [hg.tag]
            exact toNat_ofNat_of_wordAt M.tag (by decide)) i hi
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW M.pendW) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 48).toNat = _
      rw [b1]; rfl
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW M.fixW) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 24).toNat = _
      rw [b1]; rfl
    · rw [b2]
      exact known_of_wordAt (off := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgw) rfl i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW (pc_word P))
        (by show (r.gE 33).toNat = _; rw [hg.pc]
            exact toNat_ofNat_of_wordAt (pc_word P) (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.acW48)
        (by show (r.gE 30).toNat = _; rw [hg.ac]
            exact toNat_ofNat_of_wordAt M.acW48 le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.acW)
        (by show (r.gE 30).toNat = _; rw [hg.ac]
            exact toNat_ofNat_of_wordAt M.acW le_rfl) i hi
  · simp only [entry, mkCut, List.mem_singleton] at hp
    subst hp
    exact b2

/-- **The entry is at the cut `entry`**, the facts `Q` given. -/
theorem entry_at (P : r.Pre) {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : Q r.gE r.m) :
    r.At k entry Q r.gE ⟨r.m, Host.addrOf (k + 9257)⟩ where
  pc := rfl
  fixed := gE_fixed
  wf := entry_wf P (gE_gh P) P.fr.mapped (P.on.held.mapped _ List.mem_cons_self)
    (got_facts P).1.1
  m := entry_match P
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer i b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry) (more := []) rfl (gE_gh P) (d := r.m)
    have hr' : (entry.envAt k r.gE r.m).regions[i]? = some (b, n) := hr
    rw [hreg] at hr'
    have hi3 : i < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases i <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame P
    · exact out_seg P
    · exact (got_facts P).2.2.2.2
  born i hi := by simp [entry, mkCut] at hi
  p := ⟨gE_gh P, P.pre.df, hQ⟩

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
