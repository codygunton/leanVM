module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountCell
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndCurs
public import ProverX64V3Clmul.Execute.WalkMem.CellStore

/-!
# The merge's end in `segments::run` (x86-64): `3551` to `3614`

- `endCtx`: `EndCtx` from the merge's facts;
- `cend_walk`: the counts' maximum, the run's `fp` and `next_free` stored, then the cursors' loops, to `AtEndFree`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Start Prediction Arg)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply mul_apply ofNat_toNat')
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Execute.SegRun (runBytes slot outBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of ult64 ult32 eq32)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.Ends (cT_eval)

public section

/-- A 32-bit truncation keeps the low `u32`. -/
theorem trunc32_mod (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- **The counts' maximum.** -/
theorem endMax_eval [Host] {E : Env} {u w : Nat} (hu : (Sym.load 13 548 4).eval E = BitVec.ofNat 64 u)
    (hw : (Sym.load 3 760 4).eval E = BitVec.ofNat 64 w) (hu32 : u < 2 ^ 32) (hw32 : w < 2 ^ 32) :
    (endMaxS.eval E).toNat = max w u := by
  have hc : (SBool.and (.not (.cmp .ult .W32 (.load 13 548 4) (.load 3 760 4)))
      (.not (.cmp .eq .W32 (.load 13 548 4) (.load 3 760 4)))).eval E = decide (w < u) := by
    simp only [SBool.eval, hu, hw]
    rw [ult32 (low32_ofNat u) (low32_ofNat w) hu32 hw32, eq32 (low32_ofNat u) (low32_ofNat w) hu32 hw32]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_false_iff_not, decide_eq_true_iff]
    omega
  show (UnOp.apply .trunc .W32 (if (SBool.and (.not (.cmp .ult .W32 (.load 13 548 4) (.load 3 760 4)))
    (.not (.cmp .eq .W32 (.load 13 548 4) (.load 3 760 4)))).eval E = true then (Sym.load 13 548 4).eval E
      else (Sym.load 3 760 4).eval E)).toNat = _
  rw [hc, hu, hw]
  by_cases h : w < u
  · rw [ite_eq_left (decide_eq_true h), trunc32_ofNat hu32, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by simpa using h), trunc32_ofNat hw32, BitVec.toNat_ofNat]
    omega

/-! ## What the loops need -/

section
variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j L b m : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState} {ob : BitVec 64} {h : VecHdr}

/-- **A window of `end`'s block.** -/
theorem MergeEnv.winEnd (hL : Layout c) (hE : MergeEnv c i s t yp p n bl own ab σ tb st)
    (hob : (ob, outBytes * L) ∈ own) (hj : j < L) {b : BitVec 64} {N : Nat} (hK : (b, N) ∈ ab) {x sz : Nat}
    (hsz : 0 < sz) (hx : x + sz ≤ N) : WinW c st.data.dmem (slot ob j) (b + BitVec.ofNat 64 x) sz := by
  have hso := hE.base.sofar
  have hlv : (b, N) ∈ bl ++ own ++ ab := List.mem_append_right _ hK
  have hlive := hso.live_of_lv hlv
  obtain ⟨hnwL, hpw⟩ := hE.objs.1
  have p2 := List.pairwise_append.mp hpw
  have hwrs : ∀ w ∈ wrs c, Apart w.1 w.2 b N := fun w hw ↦
    p2.2.2 w (List.mem_append_left _ (List.mem_append_left _ (wrs_eq c ▸ hw))) _ hK
  have hw := win_of_live hL hso hlv hlive hwrs hsz hx
  have nwB : NoWrap b N := (hso.apart.2.2 _ hlive).2.1
  have nwO : NoWrap ob (outBytes * L) := hnwL _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hap : Apart ob (outBytes * L) b N := p2.2.2 _ (List.mem_append_right _ hob) _ hK
  have hOw : 584 * j + 584 ≤ outBytes * L := by
    show 584 * j + 584 ≤ 584 * L
    omega
  have hO : Apart (slot ob j) 584 b N := apart_win nwO (by decide) hOw hap
  exact ⟨⟨hw.1, hw.2.1, fun r hr ↦ apart_win nwB hsz hx (apart_swap (hwrs r hr)), hw.2.2.2,
    apart_win nwB hsz hx (apart_swap hO)⟩, hw.2.2.1⟩

omit [Host] in
/-- A `Vec` with an element has a block. -/
theorem vec_block_mem {d : DataMem} {a : BitVec 64} {size : Nat} (hv : VecHdrAt d a h m) (hm : 0 < m) :
    (h.ptr, size * h.cap.toNat) ∈ h.block size := by
  have hle : m ≤ h.cap.toNat := hv.2.2.2
  have hne : h.cap ≠ 0 := fun e ↦ by
    rw [e] at hle
    exact absurd (Nat.lt_of_lt_of_le hm hle) (Nat.not_lt_zero _)
  unfold VecHdr.block
  rw [ite_eq_right hne]
  exact List.mem_singleton_self _

/-- **What the end writes is off the frame and the function's blocks.** -/
theorem MergeEnv.endOff (hE : MergeEnv c i s t yp p n bl own ab σ tb st) (hv : VecHdrAt st.data.dmem c.ra h m)
    (hb : h.block 40 ⊆ bl) {r : Region} (hr : r = (c.R - 8#64, 2456) ∨ r ∈ own ++ ab) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ RunEndW c h m q := fun hw ↦ by
  obtain ⟨hnwL, hpw⟩ := hE.objs.1
  simp only [List.append_assoc] at hpw hnwL
  have p1 := List.pairwise_append.mp hpw
  have p2 := List.pairwise_append.mp p1.2.1
  have h5 := p1.1
  simp only [List.pairwise_cons] at h5
  have hmem : r ∈ [(c.R - 8#64, 2456), (c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++
      (bl ++ (own ++ ab)) := hr.elim (fun h ↦ List.mem_append_left _ (by simp [h])) fun h ↦
    List.mem_append_right _ (List.mem_append_right _ h)
  -- every region the end writes is apart from `r`
  have key : ∀ y ∈ [(c.R - 8#64, 2456), (c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++
      (bl ++ (own ++ ab)), Apart r.1 r.2 y.1 y.2 → ¬ InRange y.1 y.2 q := fun y hy ha hin ↦
    not_inRange_of_apart' (hnwL r hmem) (hnwL y hy) ha hq hin
  rcases runEndW_wable hv hb hw with h | h | ⟨-, y, hy, h⟩
  · refine key (c.ma, memBytes) (by simp) ?_ h
    rcases hr with rfl | hr
    · exact h5.1 (c.ma, memBytes) (by simp)
    · exact apart_swap (p1.2.2 (c.ma, memBytes) (by simp) r (List.mem_append_right _ hr))
  · refine key (c.ra, runBytes) (by simp) ?_ h
    rcases hr with rfl | hr
    · exact h5.1 (c.ra, runBytes) (by simp)
    · exact apart_swap (p1.2.2 (c.ra, runBytes) (by simp) r (List.mem_append_right _ hr))
  · refine key y (List.mem_append_right _ (List.mem_append_left _ hy)) ?_ h
    rcases hr with rfl | hr
    · exact p1.2.2 (c.R - 8#64, 2456) (by simp) y (List.mem_append_left _ hy)
    · exact apart_swap (p2.2.2 y hy r hr)

/-- **`EndCtx`** from the merge's facts at `3551`. -/
theorem MergeEnv.endCtx (hL : Layout c) (hE : MergeEnv c i s t yp p n bl own ab σ tb st)
    (hob : (ob, outBytes * L) ∈ own) (hj : j < L) (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (slot ob j).toNat)
    (hAE : AEnd c p b ab st.data.dmem) (hv : VecHdrAt st.data.dmem c.ra h m) (hb : h.block 40 ⊆ bl) :
    ∃ a, EndCtx c (slot ob j) a h m (p.start b) st.data.dmem := by
  obtain ⟨a, w128, -, h1, hc⟩ := hAE
  rw [← start_len p b] at h1 hc
  have h60 := hE.setup.1
  rw [← start_len p b] at h60
  obtain ⟨hnwL, hpw⟩ := id hE.objs.1
  have p2 := List.pairwise_append.mp hpw
  have p3 := List.pairwise_append.mp p2.1
  have p4 := List.pairwise_append.mp p3.1
  have h5 := p4.1
  simp only [List.pairwise_cons] at h5
  have hblk : 0 < m → (h.ptr, 40 * h.cap.toNat) ∈ bl := fun hm ↦ hb (vec_block_mem hv hm)
  have hA : 0 < (p.start b).cursors.length → (a, 8 * (p.start b).cursors.length) ∈ ab := fun h0 ↦ by
    rw [h1 h0]
    exact List.mem_singleton_self _
  exact ⟨a, {
    le := hv.2.2.2
    noWrap := fun hm ↦ hnwL (h.ptr, 40 * h.cap.toNat)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hblk hm))))
    nma := hnwL (c.ma, memBytes) (by simp)
    nra := hnwL (c.ra, runBytes) (by simp)
    mara := h5.2.2.1 (c.ra, runBytes) (by simp)
    offMa := fun hm ↦ p4.2.2 (c.ma, memBytes) (by simp) _ (hblk hm)
    offRa := fun hm ↦ p4.2.2 (c.ra, runBytes) (by simp) _ (hblk hm)
    w176 := h176
    w128 := w128
    curs := hc
    aOff := fun q hq ↦ by
      have h0 : 0 < (p.start b).cursors.length := by
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0] at hq
        exact absurd hq (Nat.not_lt_zero _)
      exact hE.endOff hv hb (.inr (List.mem_append_right _ (hA h0))) hq
    frOff := fun q hq ↦ hE.endOff hv hb (.inl rfl) (hE.base.sofar.frame_hi hq)
    lt60 := h60
    winS := fun x sz hsz hm hx ↦ hE.winBlk hL hob hj (.inl (hblk hm)) hsz hx
    winA := fun x sz hsz hx ↦ hE.winEnd hL hob hj (hA (by omega)) hsz hx
    apart := fun hm h0 ↦ p2.2.2 _ (List.mem_append_left _ (List.mem_append_right _ (hblk hm))) _ (hA h0) }⟩

end

/-- A `u32`'s four bytes. -/
theorem mod_u32 {v : Nat} (h : v < 2 ^ 32) : v % 2 ^ 64 % 256 ^ 4 = v := by omega

/-! ## The walk -/

variable [Host] {c : Ctx} {it o a : BitVec 64} {h : VecHdr} {r : Run} {S : Start} {g : Nat → BitVec 64}
  {st : MachineState} {mc sc : Nat}

/-- **The merge's end** (`3551` to `3614`): the counts' maximum, the run at the start `S`. -/
theorem cend_walk (hp : PlacedBut 3626 code c.k) (hL : Layout c) (C : EndCtx c o a h r.streams.size S st.data.dmem)
    (hg : BaseG c it g) (h45 : g 45 = o)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH (evJ 3551) (fun _ _ ↦ True) g st c.rel) (hdf : st.data.df = false)
    (hv : VecHdrAt st.data.dmem c.ra h r.streams.size)
    (hnx : ∀ i (hi : i < r.streams.size), WordAt st.data.dmem (nextAt h i) 8 r.streams[i].next)
    (w684 : WordAt st.data.dmem (c.R + 684#64) 4 S.fp) (w944 : WordAt st.data.dmem (c.R + 944#64) 4 S.nextFree)
    (w224 : WordAt st.data.dmem (c.R + 224#64) 8 S.cursors.length)
    (w760 : WordAt st.data.dmem (c.ma + 760#64) 4 mc) (w548 : WordAt st.data.dmem (o + 548#64) 4 sc)
    {R : MachineState → Prop} (kF : ∀ st' : MachineState, AtEndFree c h r S (max mc sc) st.data.dmem st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h60 := C.lt60
  have hcap := C.le
  have hs64 : r.streams.size < 2 ^ 64 := wordAt8_lt hv.2.2.1
  obtain ⟨n, hn⟩ : ∃ n, n = min S.cursors.length r.streams.size := ⟨_, rfl⟩
  -- arithmetic apart from the machine's words
  obtain ⟨a1, a2, a3⟩ : n < 2 ^ 64 ∧ n < 2 ^ 60 ∧ S.cursors.length < 2 ^ 64 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have a4 : 4 ≤ n → 0 + 4 * (n / 4 - 1 + 1) = 4 * (n / 4) ∧ 0 < r.streams.size ∧
      40 * 0 + 32 + 128 ≤ 40 * h.cap.toNat ∧ 8 * 0 + 32 ≤ 8 * S.cursors.length := fun h4 ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have a5 : n ≠ 0 → 0 + n = min S.cursors.length r.streams.size ∧ 0 + (n - 1 + 1) = n ∧ 0 < r.streams.size ∧
      40 * 0 + 32 + 8 ≤ 40 * h.cap.toNat ∧ 8 * 0 + 8 ≤ 8 * S.cursors.length := fun h0 ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hrs : (evJ 3551).rs = Serial.baseRs ++ [outR] := rfl
  have hRg := regions_of hg hrs
  set E := (evJ 3551).envAt c.k g st.data with hE
  have hr3 : E.regions[3]? = some (c.ma, 768) := by
    show ((evJ 3551).regions g)[3]? = _
    rw [hRg]
    rfl
  have hr4 : E.regions[4]? = some (c.ra, 288) := by
    show ((evJ 3551).regions g)[4]? = _
    rw [hRg]
    rfl
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (n := 2456) (show ((evJ 3551).regions g)[0]? = _ by rw [hRg]; rfl)
  have hb3 : E.base 3 = c.ma := Env.base_eq hr3
  have hb4 : E.base 4 = c.ra := Env.base_eq hr4
  have hb13 : E.base 13 = o :=
    (Env.base_eq (n := 584) (show ((evJ 3551).regions g)[13]? = _ by rw [hRg]; rfl)).trans h45
  -- the loads
  have l224 : (Sym.load 0 232 8).eval E = BitVec.ofNat 64 S.cursors.length := load_of (off := 232) hb0 (by
    rw [show c.R - 8#64 + BitVec.ofNat 64 232 = c.R + BitVec.ofNat 64 224 from frame_add c 224]
    exact w224)
  have l128 : (Sym.load 0 136 8).eval E = a := (load_of (off := 136) hb0 (by
    rw [show c.R - 8#64 + BitVec.ofNat 64 136 = c.R + BitVec.ofNat 64 128 from frame_add c 128]
    exact C.w128)).trans (ofNat_toNat' _)
  have l16 : (Sym.load 4 16 8).eval E = BitVec.ofNat 64 r.streams.size := load_of (off := 16) hb4 hv.2.2.1
  have l8 : (Sym.load 4 8 8).eval E = h.ptr := (load_of (off := 8) hb4 hv.2.1).trans (ofNat_toNat' _)
  have l760 : (Sym.load 3 760 4).eval E = BitVec.ofNat 64 mc := load_of (off := 760) hb3 w760
  have l548 : (Sym.load 13 548 4).eval E = BitVec.ofNat 64 sc := load_of (off := 548) hb13 w548
  have l692 : (Sym.load 0 692 4).eval E = BitVec.ofNat 64 S.fp := load_of (off := 692) hb0 (by
    rw [show c.R - 8#64 + BitVec.ofNat 64 692 = c.R + BitVec.ofNat 64 684 from frame_add c 684]
    exact w684)
  have ecnt : cntS.eval E = BitVec.ofNat 64 n := by
    show (if CmpOp.apply .ult .W64 ((Sym.load 0 232 8).eval E) ((Sym.load 4 16 8).eval E) = true then
      (Sym.load 0 232 8).eval E else (Sym.load 4 16 8).eval E) = _
    rw [l224, l16, ult64 a3 hs64, hn]
    by_cases hc : S.cursors.length < r.streams.size
    · rw [ite_eq_left (decide_eq_true hc), Nat.min_eq_left (Nat.le_of_lt hc)]
    · rw [ite_eq_right (by simpa using hc), Nat.min_eq_right (Nat.le_of_not_lt hc)]
  have ez : (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval E = decide (n = 0) := by
    refine (cT_eval _ cntS).trans ?_
    rw [ecnt]
    exact decide_eq_decide.mpr (ProverX64V3Clmul.Execute.Ends.ofNat_eq_zero a1)
  have e4 : (SBool.not (.cmp .ult .W64 cntS (.lit 4))).eval E = !decide (n < 4) := by
    show (!CmpOp.apply .ult .W64 (cntS.eval E) (BitVec.ofNat 64 4)) = _
    rw [ecnt, ult64 a1 (by decide)]
  obtain ⟨hall, ⟨x1ax, x1cx, x1dx, x1si, x1di⟩, x2ax, x2cx, x2dx, x2si⟩ := wTJ3551_leaf
  -- the words stored
  have hrun : ∀ {T : SState} {st' : MachineState}, T ∈ [wTJ3551.S0, wTJ3551.S1, wTJ3551.S2] → Match E T st'.data →
      EndRun c h r S (max mc sc) st.data.dmem st'.data.dmem 0 := fun {T st'} hT hm ↦ by
    obtain ⟨-, hw, f1, f2, f3⟩ := hall T hT
    have hag : ∀ q, ¬ RunEndW c h r.streams.size q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
      refine hm.sameOutside_within hA.wf hw q fun ⟨l, hl, b, sz, hb, h3, h4⟩ ↦ hq ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr3.symm.trans hb))
        exact .inl (lim_in (o := 760) C.nma (show 760 + 4 ≤ 768 by decide) (by decide) h3 h4)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr4.symm.trans hb))
        exact .inr (.inl (lim_in (o := 276) C.nra (show 276 + 8 ≤ 288 by decide) (by decide) h3 h4))
    refine ⟨hm.kept_ro hA.wf, hag, ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · refine LibcWitness.wordAt_of_write hm hr3 (o := 760) (n := 4) (by decide) f1 ?_
      rw [endMax_eval l548 l760 (wordAt4_lt w548) (wordAt4_lt w760)]
      exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨wordAt4_lt w760, wordAt4_lt w548⟩)
    · refine LibcWitness.wordAt_of_write hm hr4 (o := 276) (n := 4) (by decide) f2 ?_
      rw [l692, BitVec.toNat_ofNat]
      exact mod_u32 (wordAt4_lt w684)
    · refine LibcWitness.wordAt_of_write hm hr4 (o := 280) (n := 4) (by decide) f3 ?_
      have e : E.load 0 952 8 = BitVec.ofNat 64 (wordOf st.data.dmem (c.R + BitVec.ofNat 64 944) 8) := by
        rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb0,
          show c.R - 8#64 + BitVec.ofNat 64 952 = c.R + BitVec.ofNat 64 944 from frame_add c 944]
        rfl
      show (UnOp.apply .trunc .W32 (E.load 0 952 8)).toNat % 256 ^ 4 = _
      have h2 := WalkMem.wordOf_eight_mod st.data.dmem (c.R + BitVec.ofNat 64 944)
      have h3 : wordOf st.data.dmem (c.R + BitVec.ofNat 64 944) 4 = S.nextFree := w944.2
      rw [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl, trunc32_mod, e, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := wordOf _ _ 8) ((wordOf_lt_pow _ _ 8).trans_eq (by norm_num)), h2, h3]
    · rw [ite_eq_right (Nat.not_lt_zero i)]
      obtain ⟨e1, h4⟩ := C.nat hi
      refine WordAt.of_agree (hnx i hi) fun x hx ↦ ?_
      refine hm.sameOutside_within hA.wf hw _ fun ⟨l, hl, b, sz, hb, h5, h6⟩ ↦ ?_
      have hin : InRange h.ptr (40 * h.cap.toNat) (nextAt h i + BitVec.ofNat 64 x) := C.next_in hi (inRange_off0 hx)
      have h0 := Nat.zero_lt_of_lt hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr3.symm.trans hb))
        have h7 := lim_in (o := 760) C.nma (show 760 + 4 ≤ 768 by decide) (by decide) h5 h6
        exact not_inRange_of_apart' C.nma (C.noWrap h0) (C.offMa h0)
          (ProverX64V3Clmul.Hints.inRange_sub (o := 760) (show 760 + 4 ≤ 768 by decide) h7) hin
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr4.symm.trans hb))
        have h7 := lim_in (o := 276) C.nra (show 276 + 8 ≤ 288 by decide) (by decide) h5 h6
        exact not_inRange_of_apart' C.nra (C.noWrap h0) (C.offRa h0)
          (ProverX64V3Clmul.Hints.inRange_sub (o := 276) (show 276 + 8 ≤ 288 by decide) h7) hin
  have hcv : ∀ {σ : List (Nat × Sym)} {B : Cut2} {st' : MachineState},
      ((evJ 3551).dirty ++ Serial.writable).all (covered σ [] (evJ 3551) B) = true →
      ∀ q, InLim E ((evJ 3551).dirty ++ Serial.writable) q →
        InLim (B.envAt c.k (gOf σ E) st'.data) B.dirty q ∨ Out c q := fun hcov q hq ↦
    (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov (fun _ h ↦ h) q (.inl hq)).elim .inl
      fun h ↦ False.elim h
  refine At2.walkB hp hA wTJ3551 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no cursor
    have h0 : n = 0 := of_decide_eq_true (ez.symm.trans hc.1)
    refine kF st' ⟨hpc, leaf_R hb0 hm (hall _ (by simp)).1, hm.df.trans hdf, ?_⟩
    rw [← hn, h0]
    exact hrun (by simp) hm
  · -- four or more
    have h4 : 4 ≤ n := by
      have h1 := e4.symm.trans hc.1
      simpa using h1
    have e46 : gOf wTJ3551_σ1 E 46 = nextAt h 0 := by
      show BinOp.apply .add .W64 ((Sym.load 4 8 8).eval E) (BitVec.ofNat 64 32) = _
      rw [l8, ProverX64V3Clmul.Trace.add_apply, nextAt_eq]
    have e47 : gOf wTJ3551_σ1 E 47 = a + BitVec.ofNat 64 (8 * 0) := l128.trans (BitVec.add_zero a).symm
    have eax : (Sym.bin .and .W32 (.un .trunc .W32 cntS) (.lit 3)).eval E = BitVec.ofNat 64 (n % 4) := by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (cntS.eval E)) (BitVec.ofNat 64 3) = _
      rw [ecnt, low2_eval a1]
    have edx : (Sym.bin .and .W64 cntS (.lit 1152921504606846972)).eval E = BitVec.ofNat 64 (4 * (n / 4)) := by
      show BinOp.apply .and .W64 (cntS.eval E) (BitVec.ofNat 64 1152921504606846972) = _
      rw [ecnt, and60_eval a2]
    obtain ⟨b1, b2, b3, b4⟩ := a4 h4
    refine curs4_walk hp hL C hn kF (n / 4 - 1) 0 _ st' b1 (curs_next hL C hg h45 hA hm hpc (B := cCurs4)
      (σ := wTJ3551_σ1) (by decide) (s1 := 128) (s2 := 32) (a1 := .reg .rdi)
      (a2 := .bin .add .W64 (fl 128 8) (x8 (.reg .rsi))) rfl rfl rfl (by decide) wTJ3551_edges.2.1
      (hcv wTJ3551_cov.2.1) (hm.df.trans hdf) (hrun (by simp) hm) b2 rfl e46 e47 (by decide) (by decide)
      b3 b4 ((hm.regs _ _ x1di).trans e46) fun hl ↦ ?_)
      ⟨(hm.regs _ _ x1di).trans e46, (hm.regs _ _ x1cx).trans l8, hm.regs _ _ x1si, (hm.regs _ _ x1dx).trans edx,
        (hm.regs _ _ x1ax).trans eax⟩
    show BinOp.apply .add .W64 (Env.load _ 0 136 8) (BinOp.apply .mul .W64 (st'.data.regs.get64 .rsi)
      (BitVec.ofNat 64 8)) = _
    rw [hl, hm.regs _ _ x1si]
    show BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
    rw [ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply]
  · -- up to three
    have h4 : n < 4 := by
      have h1 := e4.symm.trans hc.1
      simpa using h1
    have h0 : n ≠ 0 := of_decide_eq_false (ez.symm.trans hc.2.1)
    have e46 : gOf wTJ3551_σ2 E 46 = nextAt h 0 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) ((Sym.load 4 8 8).eval E) = _
      rw [l8, ProverX64V3Clmul.Trace.add_apply, nextAt_eq, BitVec.add_comm]
    have e47 : gOf wTJ3551_σ2 E 47 = a + BitVec.ofNat 64 (8 * 0) := l128.trans (BitVec.add_zero a).symm
    have eax : (Sym.bin .and .W32 (.un .trunc .W32 cntS) (.lit 3)).eval E = BitVec.ofNat 64 n := by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (cntS.eval E)) (BitVec.ofNat 64 3) = _
      rw [ecnt, low2_eval a1, Nat.mod_eq_of_lt h4]
    obtain ⟨b0, b1, b2, b3, b4⟩ := a5 h0
    refine curs1_walk hp hL C (k0 := 0) (n := n) b0 kF (n - 1) 0 _ st' b1 (curs_next hL C hg h45 hA hm
      hpc (B := cCurs1) (σ := wTJ3551_σ2) (by decide) (s1 := 8) (s2 := 8) (a1 := .reg .rcx)
      (a2 := .bin .add .W64 (.reg .rdx) (x8 (.reg .rsi))) (k := 0) rfl rfl rfl (by decide) wTJ3551_edges.2.2
      (hcv wTJ3551_cov.2.2) (hm.df.trans hdf) (hrun (by simp) hm) b2 rfl e46 e47 (by decide) (by decide)
      b3 b4 ((hm.regs _ _ x2cx).trans e46) fun _ ↦ ?_)
      ⟨(hm.regs _ _ x2cx).trans e46, (hm.regs _ _ x2dx).trans e47, hm.regs _ _ x2si, (hm.regs _ _ x2ax).trans eax⟩
    show BinOp.apply .add .W64 (st'.data.regs.get64 .rdx) (BinOp.apply .mul .W64 (st'.data.regs.get64 .rsi)
      (BitVec.ofNat 64 8)) = _
    rw [hm.regs _ _ x2dx, hm.regs _ _ x2si]
    show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 8)) = _
    rw [l128, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply]

end

#guard_axioms cend_walk

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
