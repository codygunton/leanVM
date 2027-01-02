module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksProbe

/-!
# `merge`'s links in `segments::run` (x86-64): the find

`m.links.entry(k)`'s probe in memory's links (`2882` to `2949`, `2914` or `reserve_rehash`):

- `LX.Ml.cut`, `LX.Mc.cut`: the templates `cMlProbe`, `cMlCand` from the states;
- `LX.Ml.step`, `LX.Mc.step`: a group, a matching byte's bucket;
- `LX.find_walk`: the whole probe.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links hiding grpL zeroOf eval_zeroOf toNat_ofNat_toNat

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

open ProverX64V3Clmul.Execute.SegWalk.GLog (BitInv HasEmpty bitInv_start)

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL zeroOf eval_zeroOf)

open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt toNat_ofNat_toNat)

public section

variable [Host] {X : LX} {s : LG} {F n pos stride R0 j0 : Nat} {st : MachineState} {R : MachineState → Prop}

/-- **The template of a group.** -/
theorem LX.Ml.cut (hL : Layout X.c) (hX : X.S) (h : X.Ml s F n pos stride st) : ∃ a, H2W a X.key.toNat ∧
    let g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data [(46, s.ctrl + BitVec.ofNat 64 pos),
      (74, st.data.regs.get64 .rsi), (75, st.data.regs.get64 .rdx), (76, st.data.regs.get64 .rbp), (81, a)])
    At2 X.c.k X.c.m0 Serial.frameSize (Out X.c) NoH cMlProbe (fun _ _ ↦ True) g st X.c.rel ∧
      Cur X.c cMlProbe [(46, 16)] X.o g st.data := by
  obtain ⟨a, hv, ha⟩ := h.h2
  have hax := h.rg.rax
  have hcx := h.rg.rcx
  refine ⟨a, ha, at_lk1 hL h.inn.mask_lt (h.inn.facts hL hX h.at') _ (C := cMlProbe) rfl (by lkregs)
    (fun p hp E hE ↦ ?_) (fun E hE ↦ ?_) (h.inn.grp hL hX h.pr.le) (fun h' ↦ absurd (List.mem_singleton_self 16) h')
    fun q hq ↦ absurd hq List.not_mem_nil⟩
  · obtain rfl := List.mem_singleton.mp hp
    have e : E.vars 81 = a := by rw [hE]; exact lkG_e (by decide)
    exact hv.vecOk e e
  · have e : E.vars 74 = BitVec.ofNat 64 pos := by rw [hE]; exact (lkG_e (by decide)).trans h.rsi
    show BinOp.apply .add .W64 (E.vars 90) (E.vars 74) = _
    rw [e, show E.vars 90 = s.ctrl by rw [hE]; exact lkG_90, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm

/-- **The template of a matching byte's bucket.** -/
theorem LX.Mc.cut (hL : Layout X.c) (hX : X.S) (h : X.Mc s F n pos stride R0 j0 st) :
    ∃ a b b', H2W a X.key.toNat ∧ (∀ q < 16,
      (if q / 8 = 0 then b else b').toNat / 2 ^ (8 * (q % 8)) % 256 = (s.g.ctrl (pos + q)).toNat) ∧
    let g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl (idxG s.g.mask pos R0)), (74, st.data.regs.get64 .rsi),
        (75, st.data.regs.get64 .rdx), (76, st.data.regs.get64 .rbp), (77, st.data.regs.get64 .r13),
        (81, a), (82, st.data.regs.get64 .rdi), (86, b), (87, b')])
    At2 X.c.k X.c.m0 Serial.frameSize (Out X.c) NoH cMlCand (fun _ _ ↦ True) g st X.c.rel ∧
      Cur X.c cMlCand [(46, 32)] X.o g st.data := by
  obtain ⟨a, hv, ha⟩ := h.h2
  obtain ⟨b, b', hv', hb⟩ := h.grp
  have hax := h.rg.rax
  have hcx := h.rg.rcx
  obtain ⟨hI, hf⟩ := h.cd.full h.inn.lh.tab.rep.shape h.pr.le (foldHash32_lt _)
  have hw := h.inn.bkt hL hX (h.inn.lh.mask_ne hI hf) hI
  refine ⟨a, b, b', ha, hb, at_lk1 hL h.inn.mask_lt (h.inn.facts hL hX h.at') _ (C := cMlCand) rfl (by lkregs)
    (fun p hp E hE ↦ ?_) (fun E hE ↦ ?_) hw.win.ok (fun _ ↦ hw) fun q hq ↦ absurd hq List.not_mem_nil⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have e : E.vars 81 = a := by rw [hE]; exact lkG_e (by decide)
      exact hv.vecOk e e
    · exact hv'.vecOk (by rw [hE]; exact lkG_e (by decide)) (by rw [hE]; exact lkG_e (by decide))
  · show E.vars 77 = _
    rw [hE]
    exact (lkG_e (by decide)).trans h.r13

/-- **A group** (`2882`): a matching byte (`kC`), the next group (`kN`), no such key with a slot free (`kM`) or
without (`kF`). -/
theorem LX.Ml.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.Ml s F n pos stride st)
    (kC : ∀ R0 st', X.Mc s F n pos stride R0 0 st' → Eventually (step1 Host.exe) R st')
    (kN : ∀ F' n' st', n = n' + 1 → X.Ml s F' n' ((pos + stride + 16) &&& s.g.mask) (stride + 16) st' →
      Eventually (step1 Host.exe) R st')
    (kM : ∀ st', X.Miss s st' → R st') (kF : ∀ st', X.NoRoom s st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨a, ha, hA, K⟩ := h.cut hL hX
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data [(46, s.ctrl + BitVec.ofNat 64 pos),
      (74, st.data.regs.get64 .rsi), (75, st.data.regs.get64 .rdx), (76, st.data.regs.get64 .rbp), (81, a)]) with hg
  have g70 : g 70 = st.data.regs.get64 .r12 := lkG_e (by decide)
  have g71 : g 71 = st.data.regs.get64 .rbx := lkG_e (by decide)
  have g72 : g 72 = st.data.regs.get64 .r15 := lkG_e (by decide)
  have g74 : g 74 = BitVec.ofNat 64 pos := (lkG_e (by decide)).trans h.rsi
  have g75 : g 75 = st.data.regs.get64 .rdx := lkG_e (by decide)
  have g76 : g 76 = BitVec.ofNat 64 (foldHash32 X.key) := (lkG_e (by decide)).trans h.rg.rbp
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.rg.r14
  have g81 : g 81 = a := lkG_e (by decide)
  have g90 : g 90 = s.ctrl := lkG_90
  have g91 : g 91 = BitVec.ofNat 64 s.g.mask := lkG_91
  have hm64 := h.inn.mask_lt
  set E := cMlProbe.envAt X.c.k g st.data with hE
  have hb16 : E.base 16 = s.ctrl + BitVec.ofNat 64 pos :=
    (K.base (r := 16) (n := 16) rfl).trans (lkG_e (by decide))
  have hgB := h.inn.group (E := E) rfl hb16 h.pr.le
  have hRlt : ((hitL 81).eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
  have hbI : BitInv foldHash32 s.g X.key pos ((hitL 81).eval E).toNat 0 :=
    bitInv_start (mask_bits hgB fun q hq ↦ byteV_h2 (E := E) (v := 81)
        (by rw [show E.vars 81 = a from g81]; exact ha) hq)
  have hz : (zeroOf (hitL 81)).eval E = decide (((hitL 81).eval E).toNat = 0) := eval_zeroOf hRlt
  have he : (zeroOf emptyL).eval E = decide ((emptyL.eval E).toNat = 0) := eval_zeroOf (movmsk_cmpeq_lt _ _)
  have hE0 : (emptyL.eval E).toNat = 0 ↔ ¬ HasEmpty s.g pos := noEmpty_iff hgB
  have hgr : (SBool.cmp .eq .W64 (.load 3 712 8) (.lit 0)).eval E = decide (s.g.growth = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 3 712 8).eval E) (BitVec.ofNat 64 0) = _
    rw [load_of (env := E) K.b3 h.inn.growthW, eq64 (wordAt8_lt h.inn.growthW) (by norm_num)]
  have miss : (SBool.not (zeroOf emptyL)).eval E = true → (zeroOf (hitL 81)).eval E = true →
      s.mp X.key = none := fun h1 h2 ↦ by
    have h1' : (!(zeroOf emptyL).eval E) = true := h1
    rw [he, Bool.not_eq_true', decide_eq_false_iff_not] at h1'
    rw [hz, decide_eq_true_eq] at h2
    rw [h2] at hbI
    exact h.inn.missing (h.pr.miss hbI (Classical.byContradiction fun h ↦ h1' (hE0.mpr h)))
  obtain ⟨l0, l1, ⟨l2, v2⟩, l3, v3, v3'⟩ := wMlProbe_leaf
  refine At2.walkB hp hA wMlProbe ⟨rfl, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no such key, no slot free
    obtain ⟨hrsp, hI, -, hr⟩ := LX.leafC hX h.inn K g70 g71 g72 hm l0
    refine .done _ (kF st' ⟨hpc.1, hpc.2, hrsp, hI, miss hc.2.1 hc.2.2.1, ?_, (hr .rbp rfl).trans g76,
      (hr .r14 rfl).trans g80⟩)
    exact (hr .rdi rfl).trans (congrArg (· + BitVec.ofInt 64 696) K.b3)
  · -- no such key
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l1 hpc
    have hc1 := hgr.symm.trans hc.1
    rw [decide_eq_false_iff_not] at hc1
    exact .done _ (kM st' ⟨hat, hI, ⟨(hr .rax rfl).trans g90, (hr .rcx rfl).trans g91,
      (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩, miss hc.2.1 hc.2.2.1,
      Nat.pos_of_ne_zero hc1⟩)
  · -- the next group
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l2 hpc
    have h1 : (!(zeroOf emptyL).eval E) = false := hc.1
    have h2 : (zeroOf (hitL 81)).eval E = true := hc.2.1
    rw [he, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [hz, decide_eq_true_eq] at h2
    rw [h2] at hbI
    obtain ⟨n', F', hn', hP'⟩ := h.pr.next hbI (hE0.mp h1)
    refine kN F' n' st' hn' ⟨hat, hI, ⟨(hr .rax rfl).trans g90, (hr .rcx rfl).trans g91,
      (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩, ⟨a, ?_, ha⟩, hP', ?_, ?_⟩
    · have hv := Vec2.of_match hm v2
      rwa [show (Sym.var 81).eval E = a from g81] at hv
    · refine (hr .rsi rfl).trans ?_
      exact and_pos g91 hm64 (next_pos g74 ((congrArg BitVec.toNat g75).trans h.rdx) hm64)
    · refine (congrArg BitVec.toNat (hr .rdx rfl)).trans ?_
      exact next_stride ((congrArg BitVec.toNat g75).trans h.rdx)
  · -- a matching byte
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l3 hpc
    have h2 : (zeroOf (hitL 81)).eval E = false := hc.1
    rw [hz, decide_eq_false_iff_not] at h2
    have hix : (idxS (.var 74) (hitL 81) (.var 91)).eval E =
        BitVec.ofNat 64 (idxG s.g.mask pos ((hitL 81).eval E).toNat) :=
      eval_idxS g74 (toNat_ofNat_toNat _).symm g91 hm64
    refine kC ((hitL 81).eval E).toNat st' ⟨hat, hI, ⟨(hr .rax rfl).trans g90,
      (hr .rcx rfl).trans g91, (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩,
      ⟨a, ?_, ha⟩, h.pr, (hr .rsi rfl).trans g74,
      (congrArg BitVec.toNat ((hr .rdx rfl).trans g75)).trans h.rdx, ⟨h2, hRlt, hbI⟩,
      (hr .rdi rfl).trans (toNat_ofNat_toNat _).symm, ?_,
      ⟨_, _, Vec2.of_match hm v3', fun q hq ↦ ?_⟩⟩
    · have hv := Vec2.of_match hm v3
      rwa [show (Sym.var 81).eval E = a from g81] at hv
    · refine (hr .r13 rfl).trans ((eval_bktL hix).trans ?_)
      rw [show E.vars 90 = s.ctrl from g90]
    · rw [← hgB q hq]
      exact (byteV_pair _ _ hq).symm

/-- **A matching byte's bucket** (`2894`): the key (`kH`), another matching byte (`kC`), or none left: the next
group, no such key. -/
theorem LX.Mc.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.Mc s F n pos stride R0 j0 st)
    (kH : ∀ I st', X.Hit s I st' → R st')
    (kC : ∀ R1 j1 st', 16 - j1 < 16 - j0 → X.Mc s F n pos stride R1 j1 st' → Eventually (step1 Host.exe) R st')
    (kN : ∀ F' n' st', n = n' + 1 → X.Ml s F' n' ((pos + stride + 16) &&& s.g.mask) (stride + 16) st' →
      Eventually (step1 Host.exe) R st')
    (kM : ∀ st', X.Miss s st' → R st') (kF : ∀ st', X.NoRoom s st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨a, b, b', ha, hb, hA, K⟩ := h.cut hL hX
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl (idxG s.g.mask pos R0)), (74, st.data.regs.get64 .rsi),
        (75, st.data.regs.get64 .rdx), (76, st.data.regs.get64 .rbp), (77, st.data.regs.get64 .r13),
        (81, a), (82, st.data.regs.get64 .rdi), (86, b), (87, b')]) with hg
  have g70 : g 70 = st.data.regs.get64 .r12 := lkG_e (by decide)
  have g71 : g 71 = st.data.regs.get64 .rbx := lkG_e (by decide)
  have g72 : g 72 = st.data.regs.get64 .r15 := lkG_e (by decide)
  have g74 : g 74 = BitVec.ofNat 64 pos := (lkG_e (by decide)).trans h.rsi
  have g75 : g 75 = st.data.regs.get64 .rdx := lkG_e (by decide)
  have g76 : g 76 = BitVec.ofNat 64 (foldHash32 X.key) := (lkG_e (by decide)).trans h.rg.rbp
  have g77 : g 77 = linkBucket s.ctrl (idxG s.g.mask pos R0) + 32#64 := (lkG_e (by decide)).trans h.r13
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.rg.r14
  have g81 : g 81 = a := lkG_e (by decide)
  have g82 : g 82 = BitVec.ofNat 64 R0 := (lkG_e (by decide)).trans h.rdi
  have g86 : g 86 = b := lkG_e (by decide)
  have g87 : g 87 = b' := lkG_e (by decide)
  have g90 : g 90 = s.ctrl := lkG_90
  have g91 : g 91 = BitVec.ofNat 64 s.g.mask := lkG_91
  have hm64 := h.inn.mask_lt
  have hR1 : 1 ≤ R0 := Nat.one_le_iff_ne_zero.mpr h.cd.nz
  obtain ⟨hle, hfull⟩ := h.cd.full h.inn.lh.tab.rep.shape h.pr.le (foldHash32_lt _)
  set E := cMlCand.envAt X.c.k g st.data with hE
  have hb16 : E.base 16 = linkBucket s.ctrl (idxG s.g.mask pos R0) :=
    (K.base (r := 16) (n := 32) rfl).trans (lkG_e (by decide))
  have hkey : (Sym.load 16 0 4).eval E = BitVec.ofNat 64 (s.g.key (idxG s.g.mask pos R0)).toNat :=
    load_of (env := E) hb16 (by
      rw [show linkBucket s.ctrl (idxG s.g.mask pos R0) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _]
      exact h.inn.keyW hle hfull)
  have hkc : (SBool.cmp .eq .W32 (.load 16 0 4) (.var 80)).eval E =
      decide (s.g.key (idxG s.g.mask pos R0) = X.key) := by
    show CmpOp.apply .eq .W32 ((Sym.load 16 0 4).eval E) (g 80) = _
    rw [hkey, g80, eq32_apply (UInt32.toNat_lt _) (UInt32.toNat_lt _)]
    exact decide_eq_decide.mpr UInt32.toNat_inj
  have hmo : (moreS 82).eval E = !decide (R0 &&& (R0 - 1) = 0) := eval_moreS g82 hR1 h.cd.lt
  have hclr : (clrS 82).eval E = BitVec.ofNat 64 (R0 &&& (R0 - 1)) := eval_clrS g82 hR1 h.cd.lt
  have hgB : ∀ q < 16, byteV E [.var 86, .var 87] q = (s.g.ctrl (pos + q)).toNat := fun q hq ↦ by
    refine (byteV_pair _ _ hq).trans ?_
    rw [show (Sym.var 86).eval E = b from g86, show (Sym.var 87).eval E = b' from g87]
    exact hb q hq
  have he : (zeroOf emptyW).eval E = decide ((emptyW.eval E).toNat = 0) := eval_zeroOf (movmsk_cmpeq_lt _ _)
  have hE0 : (emptyW.eval E).toNat = 0 ↔ ¬ HasEmpty s.g pos := noEmpty_iff hgB
  have hgr : (SBool.cmp .eq .W64 (.load 3 712 8) (.lit 0)).eval E = decide (s.g.growth = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 3 712 8).eval E) (BitVec.ofNat 64 0) = _
    rw [load_of (env := E) K.b3 h.inn.growthW, eq64 (wordAt8_lt h.inn.growthW) (by norm_num)]
  have rest : (SBool.cmp .eq .W32 (.load 16 0 4) (.var 80)).eval E = false →
      ∃ j1, 16 - j1 < 16 - j0 ∧ BitInv foldHash32 s.g X.key pos (R0 &&& (R0 - 1)) j1 := fun h' ↦ by
    rw [hkc, decide_eq_false_iff_not] at h'
    exact h.cd.rest h'
  have miss : (SBool.not (zeroOf emptyW)).eval E = true → (moreS 82).eval E = false →
      (SBool.cmp .eq .W32 (.load 16 0 4) (.var 80)).eval E = false → s.mp X.key = none := fun h1 h2 h3 ↦ by
    have h1' : (!(zeroOf emptyW).eval E) = true := h1
    obtain ⟨j1, -, hb1⟩ := rest h3
    rw [he, Bool.not_eq_true', decide_eq_false_iff_not] at h1'
    rw [hmo, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [h2] at hb1
    exact h.inn.missing (h.pr.miss hb1 (Classical.byContradiction fun h ↦ h1' (hE0.mpr h)))
  obtain ⟨l0, ⟨l1, v1, v1'⟩, l2, l3, l4, v4⟩ := wMlCand_leaf
  refine At2.walkB hp hA wMlCand ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the key
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l0 hpc
    have h1 := hkc.symm.trans hc.1
    rw [decide_eq_true_eq] at h1
    exact .done _ (kH _ st' ⟨hat, hI, hle, hfull, h1, (hr .r13 rfl).trans g77⟩)
  · -- another matching byte
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l1 hpc
    have h1 : (moreS 82).eval E = true := hc.1
    obtain ⟨j1, hj1, hb1⟩ := rest hc.2.1
    rw [hmo, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hix : (idxS (.var 74) (clrS 82) (.var 91)).eval E =
        BitVec.ofNat 64 (idxG s.g.mask pos (R0 &&& (R0 - 1))) := eval_idxS g74 hclr g91 hm64
    refine kC _ j1 st' hj1 ⟨hat, hI, ⟨(hr .rax rfl).trans g90, (hr .rcx rfl).trans g91,
      (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩, ⟨a, ?_, ha⟩, h.pr,
      (hr .rsi rfl).trans g74, (congrArg BitVec.toNat ((hr .rdx rfl).trans g75)).trans h.rdx,
      ⟨h1, Nat.lt_of_le_of_lt Nat.and_le_left h.cd.lt, hb1⟩, (hr .rdi rfl).trans hclr, ?_,
      ⟨b, b', ?_, hb⟩⟩
    · have hv := Vec2.of_match hm v1
      rwa [show (Sym.var 81).eval E = a from g81] at hv
    · refine (hr .r13 rfl).trans ((eval_bktL hix).trans ?_)
      rw [show E.vars 90 = s.ctrl from g90]
    · have hv := Vec2.of_match hm v1'
      rwa [show (Sym.var 86).eval E = b from g86, show (Sym.var 87).eval E = b' from g87] at hv
  · -- no such key, no slot free
    obtain ⟨hrsp, hI, -, hr⟩ := LX.leafC hX h.inn K g70 g71 g72 hm l2
    refine .done _ (kF st' ⟨hpc.1, hpc.2, hrsp, hI, miss hc.2.1 hc.2.2.1 hc.2.2.2.1, ?_,
      (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩)
    exact (hr .rdi rfl).trans (congrArg (· + BitVec.ofInt 64 696) K.b3)
  · -- no such key
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l3 hpc
    have hc1 := hgr.symm.trans hc.1
    rw [decide_eq_false_iff_not] at hc1
    exact .done _ (kM st' ⟨hat, hI, ⟨(hr .rax rfl).trans g90, (hr .rcx rfl).trans g91,
      (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩, miss hc.2.1 hc.2.2.1 hc.2.2.2.1,
      Nat.pos_of_ne_zero hc1⟩)
  · -- the next group
    obtain ⟨hat, hI, -, hr⟩ := LX.leafQ h.inn K g70 g71 g72 hm l4 hpc
    have h1 : (!(zeroOf emptyW).eval E) = false := hc.1
    have h2 : (moreS 82).eval E = false := hc.2.1
    obtain ⟨j1, -, hb1⟩ := rest hc.2.2.1
    rw [he, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [hmo, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [h2] at hb1
    obtain ⟨n', F', hn', hP'⟩ := h.pr.next hb1 (hE0.mp h1)
    refine kN F' n' st' hn' ⟨hat, hI, ⟨(hr .rax rfl).trans g90, (hr .rcx rfl).trans g91,
      (hr .rbp rfl).trans g76, (hr .r14 rfl).trans g80⟩, ⟨a, ?_, ha⟩, hP', ?_, ?_⟩
    · have hv := Vec2.of_match hm v4
      rwa [show (Sym.var 81).eval E = a from g81] at hv
    · refine (hr .rsi rfl).trans ?_
      exact and_pos g91 hm64 (next_pos g74 ((congrArg BitVec.toNat g75).trans h.rdx) hm64)
    · refine (congrArg BitVec.toNat (hr .rdx rfl)).trans ?_
      exact next_stride ((congrArg BitVec.toNat g75).trans h.rdx)

/-- **The whole probe** from a group: the key's bucket, no such key with a slot free, or without. -/
theorem LX.find_walk (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (kH : ∀ I st', X.Hit s I st' → R st')
    (kM : ∀ st', X.Miss s st' → R st') (kF : ∀ st', X.NoRoom s st' → R st') : ∀ n F pos stride st,
    X.Ml s F n pos stride st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro F pos stride st h
    have kN : ∀ F' n' st', 0 = n' + 1 → X.Ml s F' n' ((pos + stride + 16) &&& s.g.mask) (stride + 16) st' →
        Eventually (step1 Host.exe) R st' := fun _ n' _ h ↦ by cases h
    have hc : ∀ N R0 j0 st', 16 - j0 < N → X.Mc s F 0 pos stride R0 j0 st' → Eventually (step1 Host.exe) R st' := by
      intro N
      induction N with
      | zero => exact fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        exact fun R0 j0 st' hN h2 ↦ h2.step hp hL hX kH (fun R1 j1 st1 hj ↦ ih R1 j1 st1 (by omega)) kN kM kF
    exact h.step hp hL hX (fun R0 st' ↦ hc 17 R0 0 st' (by decide)) kN kM kF
  | succ n ihn =>
    intro F pos stride st h
    have kN : ∀ F' n' st', n + 1 = n' + 1 → X.Ml s F' n' ((pos + stride + 16) &&& s.g.mask) (stride + 16) st' →
        Eventually (step1 Host.exe) R st' := fun F' n' st' h ↦ by
      obtain rfl := Nat.succ.inj h
      exact ihn F' _ _ st'
    have hc : ∀ N R0 j0 st', 16 - j0 < N → X.Mc s F (n + 1) pos stride R0 j0 st' →
        Eventually (step1 Host.exe) R st' := by
      intro N
      induction N with
      | zero => exact fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        exact fun R0 j0 st' hN h2 ↦ h2.step hp hL hX kH (fun R1 j1 st1 hj ↦ ih R1 j1 st1 (by omega)) kN kM kF
    exact h.step hp hL hX (fun R0 st' ↦ hc 17 R0 0 st' (by decide)) kN kM kF

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
