module

public import ProverAsm.Witness.X64.BlockLanes.LanesWord
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `block_lanes_into`'s `lanes` closure meets its contract

`blLanes_spec`: with a scratch budget of at least `744` bytes, the closure meets `BlLanesSpec`. The
prologue (`prologue_spec`) reaches the lane loop's head for lane `0`; each lane's head
(`laneHead_spec`) the word loop's head for word `0`; each word (`word_spec`: the gather, the swap
loops, the fix and the stores) the latch with the word's run written; the latch (`back_spec`, the
walk `wB`) goes to the next word, the next lane or the return. Induction on the words left
(`loop`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1 ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Tpl sub_add_ofNat)
open ProverAsm.Witness.X64.Transpose (FrameRange)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt wordOf_lt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The latch's environment at `d`. -/
def bEnv (c : Call) (d : MachineData) : Env := bT.env d (pRegions c) fun _ ↦ 0

end

end

public section

/-- A stage's source, as `srcW` says it. -/
theorem srcW_get {S : SState} (h : Transpose.SrcAll S 128 128 = true) {z b : Nat} (hz : z < 64)
    (hb : b < 64) : (Transpose.srcW S 128 128 z b).1 < 64 ∧ (Transpose.srcW S 128 128 z b).2 < 64 :=
  ⟨(Transpose.srcAll_get h hz hb).2.1, (Transpose.srcAll_get h hz hb).2.2⟩

/-- The fix's source of a destination bit. -/
theorem dstSrc_get {S : SState} (h : DstSrcAll S = true) {z b : Nat} (hz : z < 64) (hb : b < 64) :
    dstSrcOf S (8 * z) b = some (0, 128 + 8 * (dstSrcW S z b).1, (dstSrcW S z b).2) ∧
      (dstSrcW S z b).1 < 64 ∧ (dstSrcW S z b).2 < 64 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h z (List.mem_range.mpr hz)) b
    (List.mem_range.mpr hb)
  unfold dstSrcW
  revert this
  cases hs : dstSrcOf S (8 * z) b with
  | none => simp
  | some t =>
    obtain ⟨r, o', c'⟩ := t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨by rw [show 128 + 8 * ((o' - 128) / 8) = o' by omega], by omega, h4⟩

/-- A word of the destination run. -/
theorem blDst_eq (c : Call) (l w z : Nat) : blDst c.dst c.mm l w z = c.D l w + BitVec.ofNat 64 (8 * z) := by
  unfold Call.D blDst
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  ring

/-- A row's word, as `RunOk` reads it. -/
theorem rows_eq (c : Call) (l w b : Nat) :
    c.rows l w + BitVec.ofNat 64 (64 * b) = c.st + BitVec.ofNat 64 (8 * (8 * (64 * l + b) + w)) := by
  unfold Call.rows
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  ring

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

/-- A byte of the state does not change. -/
theorem state_notChanges {p : BitVec 64} (hp : InRange c.st 102400 p) : ¬ c.Changes p := by
  rintro (hc | hc)
  · exact (h.dsts p hc).1 hp
  · exact (h.stack p (scratchRet_of_scratch hc)).1 hp

/-- A word of the state at a state whose memory is the entry's outside `Changes`. -/
theorem state_word {d : MachineData} (hb : c.Base d) {o : Nat} (ho : o + 8 ≤ 102400) :
    word d.dmem (c.st + BitVec.ofNat 64 o) = BitVec.ofNat 64 (wordOf c.m0.dmem (c.st + BitVec.ofNat 64 o) 8) := by
  have hnw := h.stNW; unfold NoWrap at hnw
  have hagree : ∀ i < 8, d.dmem.get? (c.st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
    hb.same _ (h.state_notChanges (by
      rw [inRange_iff hnw, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega))
  have hmap : Mapped d.dmem (c.st + BitVec.ofNat 64 o) 8 := fun i hi ↦ by
    rw [hagree i hi, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.stM _ (by omega)
  rw [Lanes.Call.word_eq hmap, ProverAsm.Runtime.wordOf_congr fun i hi ↦ (hagree i hi)]

/-- A destination run's bytes are none of another's, the frame's or the stack's. -/
theorem run_keep {l w l' w' : Nat} (hl : l < 25) (hw : w < 8) (hl' : l' < 25) (hw' : w' < 8)
    (hne : (l', w') ≠ (l, w)) {d d' : DataMem}
    (hs : SameOutside d d' fun p ↦ InRange (c.D l w) 512 p ∨
      (c.rsp0.toNat - c.S ≤ p.toNat ∧ p.toNat < c.rsp0.toNat + 8))
    (hr : c.RunOk d l' w') : c.RunOk d' l' w' :=
  hr.of_agree fun z hz i hi ↦ hs _ fun hp ↦ by
    have hin := h.dst_word hl' hw' hz hi
    rcases hp with hp | hp
    · have hap := h.runs_apart hl' hw' hl hw hne
      obtain ⟨e, -⟩ := h.toNat_dst hl' hw' hz
      obtain ⟨e0, -⟩ := h.toNat_dst hl' hw' (show 0 < 64 by decide)
      obtain ⟨e', -, -⟩ := h.D_toNat hl hw
      obtain ⟨-, hnw', -⟩ := h.D_toNat hl' hw'
      obtain ⟨-, hnw, -⟩ := h.D_toNat hl hw
      have eD : (c.D l' w').toNat = (blDst c.dst c.mm l' w' 0).toNat := rfl
      rw [inRange_iff hnw] at hp
      unfold Apart at hap
      rw [toNat_add_ofNat _ _ (by rw [e]; omega)] at hp
      generalize (blDst c.dst c.mm l' w' z).toNat = X at e hp
      generalize (blDst c.dst c.mm l' w' 0).toNat = X0 at e0 eD
      generalize (c.D l' w').toNat = Y at eD hap hnw'
      generalize (c.D l w).toNat = Y' at e' hap hp hnw
      generalize c.dst.toNat = D at *
      omega
    · have := h.dst_not_stack hin
      omega

end Call.Ok

/-! ## A word -/

section
variable [Host] {c : Call} {k : Nat}

/-- **A word**: from the word loop's head for lane `l` and word `w`, the machine reaches the latch
with the word's run written. -/
theorem word_spec (hp : Placed code k) (h : c.Ok) {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + latchAt) ∧ c.Latch l w st.data)
      ⟨d, Host.addrOf (k + wordAt)⟩ := by
  have hb := hi.base
  have hl := hi.hl; have hw := hi.hw
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  have hwf := h.gEnv_wf hi
  obtain ⟨hrax, hr13, hrcx, hr9, hkeepG⟩ := wG_regs
  /- The gather. -/
  refine walk_then hp wG hwf ⟨trivial, trivial⟩ rfl (h.gEnv_match hi) ⟨fun st1 hst1 ↦ ?_, trivial⟩
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hm1, -, hpc1⟩ := hst1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hs1 : Transpose.StageOk blT d1 (stageRegs 384) vregs8 :=
    Transpose.stageOk_of_leaf (h.frameOk hb) hwf hm1 wG_next (by decide)
  have hend : rspOf d1 = rspOf d ∧ SameOutside d.dmem d1.dmem (FrameRange (rspOf d) 32 640) :=
    Transpose.end_of_leaf hwf hm1 (by
      have := wG_next; simp only [Transpose.NextOk, Bool.and_eq_true] at this; exact this.1.1)
  obtain ⟨hrsp1, hso1⟩ := hend
  /- The swap loops. -/
  refine (Transpose.stage_step (T := blT) hp w8 w8_next (by decide) (by decide) hs1).bind
    fun st2 ⟨hpc2, hm2, hs2, hrsp2, hr2, hso2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hm2 hs2 hrsp2 hr2 hso2
  subst hpc2
  refine (Transpose.stage_step (T := blT) hp w4 w4_next (by decide) (by decide) hs2).bind
    fun st3 ⟨hpc3, hm3, hs3, hrsp3, hr3, hso3⟩ ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  simp only at hpc3 hm3 hs3 hrsp3 hr3 hso3
  subst hpc3
  refine (Transpose.stage_step (T := blT) hp w2 w2_next (by decide) (by decide) hs3).bind
    fun st4 ⟨hpc4, hm4, hs4, hrsp4, hr4, hso4⟩ ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  simp only at hpc4 hm4 hs4 hrsp4 hr4 hso4
  subst hpc4
  refine (Transpose.stage_last (T := blT) hp w1 w1_end (by decide) hs4).bind
    fun st5 ⟨hpc5, hm5, hrsp5, hr5, hso5⟩ ↦ ?_
  obtain ⟨d5, pc5⟩ := st5
  simp only at hpc5 hm5 hrsp5 hr5 hso5
  subst hpc5
  -- The frame stays at `c.F`; the stages keep `stageKeep`.
  have hF1 : rspOf d1 = c.F := hrsp1.trans hb.rsp
  have hF2 : rspOf d2 = c.F := hrsp2.trans hF1
  have hF3 : rspOf d3 = c.F := hrsp3.trans hF2
  have hF4 : rspOf d4 = c.F := hrsp4.trans hF3
  have hF5 : rspOf d5 = c.F := hrsp5.trans hF4
  have hkeep : ∀ r ∈ stageKeep, d5.regs.get64 r = d1.regs.get64 r := fun r hr ↦ by
    rw [hr5 r (Transpose.keeps_get w1_keeps.1 hr), hr4 r (Transpose.keeps_get w2_keeps hr),
      hr3 r (Transpose.keeps_get w4_keeps hr), hr2 r (Transpose.keeps_get w8_keeps hr)]
  have hG : ∀ r ∈ [Reg64.rsi, .rdi, .rbp, .r12, .r15], d1.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (Transpose.keeps_get hkeepG hr)
  have hk5 : ∀ r ∈ [Reg64.rsi, .rdi, .rbp, .r12, .r15], d5.regs.get64 r = d.regs.get64 r := by
    intro r hr
    have hr' : r ∈ stageKeep := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [stageKeep]
    exact (hkeep r hr').trans (hG r hr)
  -- Memory changes only in the frame's bytes `[32, 640)`.
  have hso15 : SameOutside d.dmem d5.dmem (FrameRange c.F 32 640) := by
    rw [hb.rsp] at hso1
    rw [hF1] at hso2; rw [hF2] at hso3; rw [hF3] at hso4; rw [hF4] at hso5
    exact (((hso1.trans hso2).trans hso3).trans hso4).trans hso5 |>.mono fun p hp ↦ by
      simp only [FrameRange] at hp ⊢; omega
  have hkept15 : Kept d.dmem d5.dmem :=
    ((((hm1.kept_ro hwf).trans (hm2.kept_ro (Transpose.stage_wf hs1))).trans
      (hm3.kept_ro (Transpose.stage_wf hs2))).trans (hm4.kept_ro (Transpose.stage_wf hs3))).trans
      (hm5.kept_ro (Transpose.stage_wf hs4))
  have hdf15 : d5.df = d.df :=
    hm5.df.trans (hm4.df.trans (hm3.df.trans (hm2.df.trans hm1.df)))
  -- The fix's start.
  have hfr : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d5.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun ho hw' ↦
    Lanes.Call.wordAt_keep hso15 (by rw [h.toNat_F_add (by omega)]; omega) (fun p hp ↦ by
      rw [h.toNat_F_add (by omega)]; simp only [FrameRange] at hp; omega) hw'
  have hfs : SameOutside d.dmem d5.dmem (FrameRange c.F 0 672) := hso15.mono fun p hp ↦ by
    simp only [FrameRange] at hp ⊢; omega
  have hb5 : c.Base d5 := by
    refine ⟨hF5, (hk5 .rbp (by simp)).trans hb.rbp, h.push_keep hfs (by decide) (by decide) hb.pRbx,
      h.push_keep hfs (by decide) (by decide) hb.pR12, h.push_keep hfs (by decide) (by decide) hb.pR13,
      h.push_keep hfs (by decide) (by decide) hb.pR14, h.push_keep hfs (by decide) (by decide) hb.pR15,
      h.push_keep hfs (by decide) (by decide) hb.pRbp, hfr (by decide) hb.f24, fun p hp ↦ ?_,
      (hk5 .rdi (by simp)).trans hb.rdi, (hk5 .rsi (by simp)).trans hb.rsi, ?_,
      (hb.same.trans hso15).mono fun p hp ↦ hp.elim id fun hp ↦ .inr (h.frame_scratch (by
        simp only [FrameRange] at hp ⊢; omega)), hb.kept.trans hkept15, hdf15.trans hb.df⟩
    · rw [← hF4]
      have hp' : p ∈ stageRegs 160 := List.mem_append_left _ hp
      rw [hr5 p.1 (by
        have := w1_keeps.2
        simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact Transpose.keeps_get this (by simp))]
      exact hs4.regs p hp'
    · rw [hkeep .rcx (by simp [stageKeep]), hm1.regs _ _ hrcx]; rfl
  have hfix : Call.Ok.FixOk c l w d5 := ⟨hb5, hl, hw, by
      rw [hkeep .rax (by simp [stageKeep]), hm1.regs _ _ hrax]; rfl,
    (hk5 .r12 (by simp)).trans hi.lane.r12⟩
  /- The fix and the stores. -/
  have hwf5 := h.fEnv_wf hb5 hl hw
  refine walk_then hp wFix hwf5 ⟨trivial, trivial, trivial, trivial⟩ rfl (h.fEnv_match hfix)
    ⟨fun _ hst ↦ ?_, fun _ hst ↦ ?_, fun st6 hst6 ↦ ?_, trivial⟩
  · have h1 := hst.2.1.1
    change (SBool.cmp .ult .W64 (.var 22) xS).eval (fEnv c l w d5) = true at h1
    rw [h.fix_fail1 hl hw] at h1
    exact absurd h1 (by decide)
  · have h1 := hst.2.1.1
    change (SBool.or (.cmp .ult .W64 restS (.lit 63)) (.cmp .eq .W64 restS (.lit 63))).eval
      (fEnv c l w d5) = true at h1
    rw [h.fix_fail2 hl hw] at h1
    exact absurd h1 (by decide)
  obtain ⟨d6, pc6⟩ := st6
  obtain ⟨hm6, -, hpc6⟩ := hst6
  simp only [Stop.Ok] at hpc6
  subst hpc6
  refine .done _ ⟨rfl, ?_⟩
  obtain ⟨hrsp6, hkeep6, hlim6⟩ := wFix_leaf
  have hk6 : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      d6.regs.get64 r = d5.regs.get64 r := fun r hr ↦ hm6.regs r _ (Transpose.keeps_get hkeep6 hr)
  obtain ⟨eD, hDnw, -⟩ := h.D_toNat hl hw
  have hso56 : SameOutside d5.dmem d6.dmem fun p ↦ FrameRange c.F 32 128 p ∨ InRange (c.D l w) 512 p :=
    (hm6.sameOutside_within hwf5 hlim6).mono fun a ⟨q, hq, b, sz, hb', h1, h2⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [Call.Ok.fEnv_base0 d5] at hb'
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [hF5] at h1 h2
        exact .inl ⟨h1, h2⟩
      · rw [Call.Ok.fEnv_dst d5] at hb'
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr (by rw [inRange_iff hDnw]; simp only at h1 h2; omega)
  have hfs6 : SameOutside d5.dmem d6.dmem fun p ↦ InRange (c.D l w) 512 p ∨
      (c.rsp0.toNat - c.S ≤ p.toNat ∧ p.toNat < c.rsp0.toNat + 8) := hso56.mono fun p hp ↦ by
    rcases hp with hp | hp
    · exact .inr (by simp only [FrameRange] at hp; omega)
    · exact .inl hp
  have hD_notStack : ∀ p, InRange (c.D l w) 512 p → p.toNat < c.rsp0.toNat - c.S ∨
      c.rsp0.toNat + 8 ≤ p.toNat := fun p hp ↦ h.dst_not_stack ⟨l, hl, w, hw, hp⟩
  have hkeepW : ∀ {a : BitVec 64} {v : Nat}, c.rsp0.toNat - c.S ≤ a.toNat → a.toNat + 8 ≤ c.rsp0.toNat + 8 →
      (a.toNat + 8 ≤ c.F.toNat + 32 ∨ c.F.toNat + 128 ≤ a.toNat) →
      WordAt d5.dmem a 8 v → WordAt d6.dmem a 8 v := fun h1 h2 h3 hw' ↦
    Lanes.Call.wordAt_keep hso56 (by omega) (fun p hp ↦ by
      rcases hp with hp | hp
      · simp only [FrameRange] at hp; omega
      · have := hD_notStack p hp; omega) hw'
  have hP := h.toNat_push
  have hpush : ∀ {o v : Nat}, 8 ≤ o → o ≤ 48 → WordAt d5.dmem (c.rsp0 - BitVec.ofNat 64 o) 8 v →
      WordAt d6.dmem (c.rsp0 - BitVec.ofNat 64 o) 8 v := fun h8 h48 hw' ↦ by
    have e := h.toNat_rsp0_sub h48
    exact hkeepW (by rw [e]; omega) (by rw [e]; omega) (.inr (by rw [e]; omega)) hw'
  refine ⟨⟨?_, (hk6 .rbp (by simp)).trans hb5.rbp, hpush (by decide) (by decide) hb5.pRbx,
    hpush (by decide) (by decide) hb5.pR12, hpush (by decide) (by decide) hb5.pR13,
    hpush (by decide) (by decide) hb5.pR14, hpush (by decide) (by decide) hb5.pR15,
    hpush (by decide) (by decide) hb5.pRbp,
    hkeepW (by rw [h.toNat_F_add (by decide)]; omega) (by rw [h.toNat_F_add (by decide)]; omega)
      (.inl (by have := h.toNat_F_add (o := 24) (by decide); omega)) hb5.f24, fun p hp ↦ ?_,
    (hk6 .rdi (by simp)).trans hb5.rdi, (hk6 .rsi (by simp)).trans hb5.rsi,
    (hk6 .rcx (by simp)).trans hb5.rcx, (hb5.same.trans hso56).mono fun p hp ↦ ?_,
    hb5.kept.trans (hm6.kept_ro hwf5), hm6.df.trans hb5.df⟩,
    ⟨?_, ?_, ?_⟩, hl, hw, ?_, fun l' hl' w' hw' hlt ↦ ?_⟩
  · rw [rspOf, hm6.regs _ _ hrsp6]
    show (fEnv c l w d5).base 0 + BitVec.ofInt 64 0 = c.F
    rw [show (fEnv c l w d5).base 0 = rspOf d5 from rfl, hF5]; simp
  · rw [← hb5.ptrs p hp]
    simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact hk6 _ (by rcases hp with rfl | rfl | rfl | rfl <;> simp)
  · rcases hp with hp | hp
    · exact hp
    rcases hp with hp | hp
    · exact .inr (h.frame_scratch (by simp only [FrameRange] at hp ⊢; omega))
    · exact .inl ⟨l, hl, w, hw, hp⟩
  · rw [hk6 .r13 (by simp), hkeep .r13 (by simp [stageKeep]), hm1.regs _ _ hr13]; rfl
  · rw [hk6 .r15 (by simp), hk5 .r15 (by simp)]; exact hi.lane.r15
  · rw [hk6 .r12 (by simp), hk5 .r12 (by simp)]; exact hi.lane.r12
  · rw [hk6 .r9 (by simp), hkeep .r9 (by simp [stageKeep]), hm1.regs _ _ hr9]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (gEnv c l w d).vars 18 = BitVec.ofNat 64 w from rfl, ← BitVec.ofNat_add]
  · -- The runs: the old ones stay, the word's is the transpose of its rows.
    by_cases hne : (l', w') = (l, w)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hne
      rw [e1, e2]
      intro z hz
      have hDm : Mapped d6.dmem (blDst c.dst c.mm l w z) 8 := fun i hi' ↦
        hm6.kept_ro hwf5 _ (hb5.kept _ (by
          obtain ⟨e, hle⟩ := h.toNat_dst hl hw hz
          have : blDst c.dst c.mm l w z + BitVec.ofNat 64 i =
              c.dst + BitVec.ofNat 64 (8 * ((25 * c.mm + l) * 512 + 64 * w + z) + i) := by
            unfold blDst; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [this]
          exact h.dstM _ (by omega)))
      refine ⟨word d6.dmem (blDst c.dst c.mm l w z), ⟨hDm, ?_⟩, fun b hb' ↦ ?_⟩
      · rw [Lanes.Call.word_eq hDm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _)]
      obtain ⟨e1, a1, b1⟩ := dstSrc_get wFix_src hz hb'
      have hc1 := h.dst_bit hfix hm6 hz hb' e1 (by omega)
      obtain ⟨a2, b2⟩ := srcW_get w1_src a1 b1
      obtain ⟨a3, b3⟩ := srcW_get w2_src a2 b2
      obtain ⟨a4, b4⟩ := srcW_get w4_src a3 b3
      obtain ⟨a5, b5⟩ := srcW_get w8_src a4 b4
      have e5 := Transpose.stage_bits hs4 (by decide) hm5 w1_src (by decide) (by decide) a1 b1
      have e4 := Transpose.stage_bits hs3 (by decide) hm4 w2_src (by decide) (by decide) a2 b2
      have e3 := Transpose.stage_bits hs2 (by decide) hm3 w4_src (by decide) (by decide) a3 b3
      have e2 := Transpose.stage_bits hs1 (by decide) hm2 w8_src (by decide) (by decide) a4 b4
      have e1' := h.gather_bit hi hm1 a5 b5
      rw [hF4] at e5; rw [hF3] at e4; rw [hF2] at e3; rw [hF1] at e2; rw [hb.rsp] at e1'
      rw [hF5] at hc1
      have hT := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok z (List.mem_range.mpr hz)) b
        (List.mem_range.mpr hb')
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT
      obtain ⟨-, hT⟩ := hT
      rw [blDst_eq, hc1, e5, e4, e3, e2, e1']
      unfold chainSrc at hT
      simp only at hT
      unfold srcW at hT
      rw [hT, rows_eq, h.state_word hb (by omega)]
    · rcases hlt with hlt | ⟨rfl, hle⟩
      · exact h.run_keep hl hw hl' hw' hne (hfs6.mono fun p hp ↦ hp) (by
          refine (hi.runs l' hl' w' hw' (.inl hlt)).of_agree fun z hz i hi' ↦ hso15 _ fun hp ↦ ?_
          have := h.dst_not_stack (h.dst_word hl' hw' hz hi')
          simp only [FrameRange] at hp; omega)
      · have hlt' : w' < w := by
          rcases Nat.lt_or_eq_of_le hle with h' | rfl
          · exact h'
          · exact absurd rfl hne
        exact h.run_keep hl hw hl' hw' hne (hfs6.mono fun p hp ↦ hp) (by
          refine (hi.runs l' hl' w' hw' (.inr ⟨rfl, hlt'⟩)).of_agree fun z hz i hi' ↦ hso15 _ fun hp ↦ ?_
          have := h.dst_not_stack (h.dst_word hl' hw' hz hi')
          simp only [FrameRange] at hp; omega)

end

/-! ## The latch -/

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

omit h in
theorem bEnv_match {d : MachineData} (hb : c.Base d) : Match (bEnv c d) bT.S d := by
  refine Tpl.match_of (by simp [RegionsOk, pRegions, bT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [bT] at hp)
    (fun p hp ↦ by simp [bT] at hp) (fun p hp ↦ by simp [bT] at hp) (fun wr hw ↦ by simp [bT] at hw)
    (fun p hp ↦ by simp [bT] at hp)
  simp only [bT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show rspOf d = c.F + BitVec.ofInt 64 0
    rw [hb.rsp]; simp
  · show d.regs.get64 .rbp = (c.rsp0 - 48#64) + BitVec.ofInt 64 40
    rw [hb.rbp, BitVec.ofInt_ofNat]
    exact (sub_add_ofNat (a := 48) (b := 40) (by decide) (by decide)).symm

/-- A leaf without writes leaves memory as it was. -/
theorem back_mem {d d' : MachineData} (hb : c.Base d) {S : SState} (hm : Match (bEnv c d) S d')
    (hmem : S.mem = []) : ∀ a, d'.dmem.get? a = d.dmem.get? a :=
  fun a ↦ hm.sameOutside_within (h.pRegions_wf hb.kept) (lim := []) (by simp [writesWithin, hmem]) a
    (by simp)

/-- **A back edge's leaf** keeps `Base`. -/
theorem back_base {d d' : MachineData} (hb : c.Base d) {S : SState} (hm : Match (bEnv c d) S d')
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrbp : S.reg .rbp = some (.ptr 1 40))
    (hk : Transpose.Keeps S [.rbx, .rcx, .rsi, .rdi, .r10, .r11, .r14] = true)
    (hmem : S.mem = []) : c.Base d' := by
  have heq := h.back_mem hb hm hmem
  have hkeep : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .r10, .r11, .r14], d'.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ hm.regs _ _ (Transpose.keeps_get hk hr)
  refine ⟨?_, ?_, hb.pRbx.of_agree fun i _ ↦ heq _, hb.pR12.of_agree fun i _ ↦ heq _,
    hb.pR13.of_agree fun i _ ↦ heq _, hb.pR14.of_agree fun i _ ↦ heq _,
    hb.pR15.of_agree fun i _ ↦ heq _, hb.pRbp.of_agree fun i _ ↦ heq _,
    hb.f24.of_agree fun i _ ↦ heq _, fun p hp ↦ ?_, (hkeep .rdi (by simp)).trans hb.rdi,
    (hkeep .rsi (by simp)).trans hb.rsi, (hkeep .rcx (by simp)).trans hb.rcx,
    fun a ha ↦ (heq a).trans (hb.same a ha), fun a ha ↦ by rw [heq]; exact hb.kept a ha,
    hm.df.trans hb.df⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show c.F + BitVec.ofInt 64 0 = c.F
    simp
  · rw [hm.regs _ _ hrbp]
    show c.rsp0 - 48#64 + BitVec.ofInt 64 40 = _
    rw [BitVec.ofInt_ofNat]
    exact sub_add_ofNat (by decide) (by decide)
  · rw [← hb.ptrs p hp]
    simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact hkeep _ (by rcases hp with rfl | rfl | rfl | rfl <;> simp)

omit h in
/-- A pushed word, as the latch's environment loads it. -/
theorem bEnv_pload {d : MachineData} {o a v : Nat} (ho : o ≤ 48) (hoa : 48 - o = a)
    (hw : WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 v) : (bEnv c d).load 1 o 8 = BitVec.ofNat 64 v := by
  refine load_of_wordAt ?_
  rw [show (bEnv c d).base 1 = c.rsp0 - 48#64 from rfl, sub_add_ofNat (a := 48) (b := o) ho (by decide),
    hoa]
  exact hw

/-- The return address is not changed. -/
theorem notChanges_ret {p : BitVec 64} (hp : c.rsp0.toNat ≤ p.toNat ∧ p.toNat < c.rsp0.toNat + 8) :
    ¬ c.Changes p := by
  have := h.rsp0_ge; have := h.rsp0_top
  rintro (hc | hc)
  · exact (h.dsts p hc).2.2 (h.scratchRet_of (by omega) (by omega))
  · unfold scratch at hc
    rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack] at hc
    omega

/-- **The return**: RSP past the return address, the callee-saved registers the entry's, the return
address the entry's. -/
theorem back_ret {d d' : MachineData} (hb : c.Base d) (hm : Match (bEnv c d) wB.S2 d') :
    rspOf d' = c.rsp0 + 8#64 ∧ (∀ r, calleeSaved r = true → d'.regs.get64 r = c.m0.regs.get64 r) ∧
      (∀ a, d'.dmem.get? a = d.dmem.get? a) ∧
      (Sym.load 1 48 8).eval (bEnv c d) = word c.m0.dmem (rspOf c.m0) := by
  have := h.rsp0_ge; have := h.rsp0_top; have := h.budget
  have hP := h.toNat_push
  obtain ⟨hrsp, hrbx, hr12, hr13, hr14, hr15, hrbp, hmem⟩ := wB_ret
  have heq := h.back_mem hb hm hmem
  have hpop : ∀ {r : Reg64} {o a : Nat}, o ≤ 48 → 48 - o = a → wB.S2.reg r = some (.load 1 o 8) →
      WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 (c.m0.regs.get64 r).toNat →
      d'.regs.get64 r = c.m0.regs.get64 r := fun ho hoa hr hw ↦ by
    rw [hm.regs _ _ hr]
    show (bEnv c d).load 1 _ 8 = _
    rw [bEnv_pload ho hoa hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, fun r hr ↦ ?_, heq, ?_⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show c.rsp0 - 48#64 + BitVec.ofInt 64 56 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_ofNat, BitVec.toNat_add, BitVec.toNat_add, hP, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · have hr' := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpop (o := 0) (by decide) rfl hrbx hb.pRbx
    · exact hpop (o := 40) (by decide) rfl hrbp hb.pRbp
    · exact hpop (o := 8) (by decide) rfl hr12 hb.pR12
    · exact hpop (o := 16) (by decide) rfl hr13 hb.pR13
    · exact hpop (o := 24) (by decide) rfl hr14 hb.pR14
    · exact hpop (o := 32) (by decide) rfl hr15 hb.pR15
  · have hmap : Mapped c.m0.dmem c.rsp0 8 := h.mapped_stack (by omega) (by omega)
    have hw : WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 0) 8 (wordOf c.m0.dmem c.rsp0 8) := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      refine WordAt.of_agree ⟨hmap, rfl⟩ fun i hi ↦ hb.same _ (h.notChanges_ret ?_)
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    show (bEnv c d).load 1 48 8 = _
    rw [bEnv_pload (o := 48) (by decide) rfl hw]
    exact (Lanes.Call.word_eq hmap).symm

end Call.Ok

section
variable [Host] {c : Call} {k : Nat}

/-- **The latch**: after lane `l`'s word `w`, the word loop's head for the next word, the lane loop's
head for the next lane, or the return. -/
theorem back_spec (hp : Placed code k) (h : c.Ok) {l w : Nat} {d : MachineData} (hl : c.Latch l w d)
    (ihw : w + 1 < 8 → ∀ d', c.WordInv l (w + 1) d' →
      Eventually (step1 Host.exe) c.Post ⟨d', Host.addrOf (k + wordAt)⟩)
    (ihl : w = 7 → l + 1 < 25 → ∀ d', c.LaneInv (l + 1) d' →
      Eventually (step1 Host.exe) c.Post ⟨d', Host.addrOf (k + laneAt)⟩) :
    Eventually (step1 Host.exe) c.Post ⟨d, Host.addrOf (k + latchAt)⟩ := by
  have hb := hl.base
  have hwf : (bEnv c d).WFRo := h.pRegions_wf hb.kept
  have hlt := hl.hl; have hwt := hl.hw
  have c15 := cmp_eval (env := bEnv c d) (r := .r15) (b := 25) hl.lane.r15 (by omega) (by decide)
  have c9 := cmp_eval (env := bEnv c d) (r := .r9) (b := 8) hl.r9 (by omega) (by decide)
  refine walk_then hp wB hwf ⟨trivial, trivial, trivial, trivial⟩ rfl (Call.Ok.bEnv_match hb)
    ⟨fun st hst ↦ ?_, fun st hst ↦ ?_, fun st hst ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hst
    have hw8 : w + 1 ≠ 8 := by
      have := hc.1
      change (!(SBool.cmp .eq .W64 (.reg .r9) (.lit 8)).eval (bEnv c d)) = true at this
      rw [c9] at this
      simpa using this
    obtain ⟨hrax, hrsp, hrbp, hmem, hkeep⟩ := wB_word
    obtain ⟨d', pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    have hk : ∀ r ∈ [Reg64.r12, .r13, .r15], d'.regs.get64 r = d.regs.get64 r :=
      fun r hr ↦ hm.regs _ _ (Transpose.keeps_get hkeep (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp))
    refine ihw (by omega) d' ⟨h.back_base hb hm hrsp hrbp (by
        simp only [Transpose.Keeps, List.all_eq_true] at hkeep ⊢
        exact fun r hr ↦ hkeep r (by simp only [List.mem_cons] at hr ⊢; tauto)) hmem,
      ⟨(hk .r13 (by simp)).trans hl.lane.r13, (hk .r15 (by simp)).trans hl.lane.r15,
        (hk .r12 (by simp)).trans hl.lane.r12⟩, hlt, by omega, ?_, fun l' hl' w' hw' hlt' ↦ ?_⟩
    · rw [hm.regs _ _ hrax]; exact hl.r9
    · exact (hl.runs l' hl' w' hw' (by omega)).of_agree fun z _ i _ ↦ h.back_mem hb hm hmem _
  · obtain ⟨hm, hc, hpc⟩ := hst
    have hl1 : l + 1 ≠ 25 := by
      have := hc.1
      change (!(SBool.cmp .eq .W64 (.reg .r15) (.lit 25)).eval (bEnv c d)) = true at this
      rw [c15] at this
      simpa using this
    have hw7 : w + 1 = 8 := by
      have := hc.2.1
      change (!(SBool.cmp .eq .W64 (.reg .r9) (.lit 8)).eval (bEnv c d)) = false at this
      rw [c9] at this
      simpa using this
    obtain ⟨hrsp, hrbp, hmem, hkeep⟩ := wB_lane
    obtain ⟨d', pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine ihl (by omega) (by omega) d' ⟨h.back_base hb hm hrsp hrbp (by
        simp only [Transpose.Keeps, List.all_eq_true] at hkeep ⊢
        exact fun r hr ↦ hkeep r (by simp only [List.mem_cons] at hr ⊢; tauto)) hmem, by omega,
      (hm.regs _ _ (Transpose.keeps_get hkeep (by simp))).trans hl.lane.r15,
      fun l' hl' w' hw' ↦ ?_⟩
    exact (hl.runs l' (by omega) w' hw' (by omega)).of_agree fun z _ i _ ↦ h.back_mem hb hm hmem _
  · obtain ⟨hm, hc, hpc⟩ := hst
    have hl25 : l + 1 = 25 := by
      have := hc.1
      change (!(SBool.cmp .eq .W64 (.reg .r15) (.lit 25)).eval (bEnv c d)) = false at this
      rw [c15] at this
      simpa using this
    have hw7 : w + 1 = 8 := by
      have := hc.2.1
      change (!(SBool.cmp .eq .W64 (.reg .r9) (.lit 8)).eval (bEnv c d)) = false at this
      rw [c9] at this
      simpa using this
    obtain ⟨hrsp, hsaved, heq, hret⟩ := h.back_ret hb hm
    refine .done _ ⟨?_, hrsp, fun l' hl' w' hw' ↦ ?_, fun a ha ↦ (heq a).trans (hb.same a ha),
      ⟨hsaved, fun a ha ↦ by rw [heq]; exact hb.kept a ha⟩, hm.df.trans hb.df⟩
    · simp only [Stop.Ok] at hpc
      rw [hpc, hret, retOf_eq_word]
    · exact (hl.runs l' hl' w' hw' (by omega)).of_agree fun z _ i _ ↦ heq _

/-- **The loops**, by induction on the words left. -/
theorem loop (hp : Placed code k) (h : c.Ok) :
    ∀ n l w d, 8 * l + w + n = 199 → c.WordInv l w d →
      Eventually (step1 Host.exe) c.Post ⟨d, Host.addrOf (k + wordAt)⟩ := by
  intro n
  induction n with
  | zero =>
    intro l w d hn hi
    have := hi.hl; have := hi.hw
    refine (word_spec hp h hi).bind fun ⟨d', pc⟩ ⟨hpc, hl⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact back_spec hp h hl (fun hw ↦ absurd hw (by omega)) (fun _ hl1 ↦ absurd hl1 (by omega))
  | succ n ih =>
    intro l w d hn hi
    refine (word_spec hp h hi).bind fun ⟨d', pc⟩ ⟨hpc, hl⟩ ↦ ?_
    simp only at hpc
    subst hpc
    exact back_spec hp h hl (fun _ d'' hi' ↦ ih l (w + 1) d'' (by omega) hi')
      (fun hw7 _ d'' hi' ↦ (laneHead_spec hp h hi').bind fun ⟨d3, pc3⟩ ⟨hpc3, hi3⟩ ↦ by
        simp only at hpc3
        subst hpc3
        exact ih (l + 1) 0 d3 (by omega) hi3)

end

/-- **`block_lanes_into`'s `lanes` closure meets its contract**, with a scratch budget of at least
`744` bytes. -/
theorem blLanes_spec [Host] {k S : Nat} (hp : Placed code k) (hS : 744 ≤ S) : BlLanesSpec S := by
  intro dst st len mm m hpre
  let c : Call := ⟨m, S, dst, st, len, mm⟩
  have h : c.Ok := Call.ok_of_pre hpre hS
  have hentry : Kraken.label! blLanesLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine ((prologue_spec hp h).bind fun ⟨d, pc⟩ ⟨hpc, hi⟩ ↦ ?_).mono fun st (hst : c.Post st) ↦
    ⟨hst.1, hst.2.1, hst.2.2⟩
  simp only at hpc
  subst hpc
  refine (laneHead_spec hp h hi).bind fun ⟨d', pc'⟩ ⟨hpc', hi'⟩ ↦ ?_
  simp only at hpc'
  subst hpc'
  exact loop hp h 199 0 0 d' rfl hi'

end

end ProverAsm.Witness.X64.BlockLanes
