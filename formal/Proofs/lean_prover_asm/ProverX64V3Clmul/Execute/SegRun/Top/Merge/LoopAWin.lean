module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopA

/-!
# `merge`'s head in `segments::run` (x86-64): the copy loops' windows and edges

The copy loops' templates (`cVecA`, `cOneA`) have three windows of `sz` bytes at byte offset `x`
(`LoopA`): region `14` over `dcur`, `15` over `at2.cursors` (both read-only), `16` over `end`'s
block `A`. This module proves an edge into one of them (`loopA_next`, by `At2.next_out`: `A`'s
bytes the loops write are outer memory) and what a loop's leaf keeps:

- `HeadA.frameA`, `HeadA.frame_keep`: the frame is apart from `A`, so its words off `128` stay
  across `AWrites`; `HeadA.out_A`: `A`'s bytes are outer memory;
- `LoopA.now`: `HeadA` and the frame's words at the machine's memory;
- `fresh_loopA`: the windows are fresh (`Fresh2` from region `14`): windows of live blocks of the
  function (`win_of_live`, as `at2_head`'s), the cursors' and the steps' blocks in `own`
  (`vec_win`), apart from output `j`'s region (`HeadA.pred`'s last conjunct) and from `A`;
- `store_entry`: a store's value is `start(b)`'s cursor (`entry_word`) over the windows;
- `LoopA.write`, `LoopA.next`, `LoopA.final`: a leaf that writes only `A`'s window, the entries it
  stores, then `LoopA` at the next offset, or, all `nn` entries filled, `HeadA` with `AEnd`;
- `steps_next`: a leaf at `cSteps` (no new region).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Trace (eval_load ofNat_toNat' add_apply mul_apply)

open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

public section

/-! ## Numbers and conditions -/

/-- A mask of the bits `m` to `k - 1` keeps the multiple of `2 ^ m` below (as `Worker.and_mask`). -/
theorem mask_floor (x k m : Nat) (hm : m ≤ k) (hx : x < 2 ^ k) :
    x &&& (2 ^ k - 2 ^ m) = 2 ^ m * (x / 2 ^ m) := by
  have hs : 2 ^ k - 2 ^ m = 2 ^ m * (2 ^ (k - m) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' hm]
  rw [hs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : m ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases hk : i < k
    · simp [hi, show i - m < k - m by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

/-- **The vector loop's end**, the frame's word `248`: `(8 nn) & (2 ^ 63 - 2 ^ 6) = 64 ⌊nn / 8⌋`. -/
theorem vecEnd_eq {nn : Nat} (h : nn < 2 ^ 60) :
    (8 * nn) &&& 9223372036854775744 = 64 * (nn / 8) := by
  rw [show (9223372036854775744 : Nat) = 2 ^ 63 - 2 ^ 6 from rfl,
    mask_floor _ _ _ (by decide) (by omega), show (2 : Nat) ^ 6 = 64 from rfl]
  omega

/-- **The vector loop's entries**, the frame's word `952`: `nn & (2 ^ 60 - 2 ^ 3) = 8 ⌊nn / 8⌋`. -/
theorem oneEnd_eq {nn : Nat} (h : nn < 2 ^ 60) : nn &&& 1152921504606846968 = 8 * (nn / 8) := by
  rw [show (1152921504606846968 : Nat) = 2 ^ 60 - 2 ^ 3 from rfl,
    mask_floor _ _ _ (by decide) h, show (2 : Nat) ^ 3 = 8 from rfl]

/-- A word times `8` (`imul $8`, `shl $3`). -/
theorem mul8_eval (y : BitVec 64) :
    BinOp.apply .mul .W64 y (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * y.toNat) := by
  have h := mul_apply y.toNat 8
  rw [ofNat_toNat' y] at h
  rw [h, Nat.mul_comm]

section

variable [Kraken.Labels]

/-- An equality test (`cmp`, `je`). -/
theorem cond_eqv {E : Env} {a b : Sym} {bb : Bool} (h : (SBool.cmp .eq .W64 a b).eval E = bb) :
    a.eval E = b.eval E ↔ bb = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

/-- An inequality test (`cmp`, `jne`). -/
theorem cond_nev {E : Env} {a b : Sym} {bb : Bool}
    (h : (SBool.cmp .eq .W64 a b).not.eval E = bb) : a.eval E = b.eval E ↔ bb = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

end

/-! ## `end`'s block and the frame -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- **A byte `wAllocA` writes is in `AWrites`**: `limA` is the frame's word `128`. -/
theorem aWrites_of_limA {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456))
    {a : BitVec 64} {nn : Nat} {q : BitVec 64} (hq : InLim E limA q) : AWrites c a nn q := by
  obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := hq
  obtain rfl : r = (0, 136, 144) := List.mem_singleton.mp hr
  dsimp only at hb h1 h2
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have ht := toNat_sub_of_le q (c.R - 8#64) (by omega)
  refine .inr ⟨(q - (c.R - 8#64)).toNat - 136, by omega, ?_⟩
  rw [← frame_add c (128 + ((q - (c.R - 8#64)).toNat - 136)),
    show 128 + ((q - (c.R - 8#64)).toNat - 136) + 8 = (q - (c.R - 8#64)).toNat by omega,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The writable regions, as `HeadA.objs` lists them. -/
theorem wrs_eq (c : Ctx) : wrs c = [(c.R - 8#64, 2456), (c.res, walkResBytes),
    (c.ma, WalkMem.memBytes), (c.ra, runBytes), (c.la, 24)] := rfl

/-- **`A` is apart from the writable regions** (`HeadA.objs`). -/
theorem HeadA.wrs_A [ObPin] {σ : RtState} {a : BitVec 64} {d : DataMem}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb d) :
    ∀ w ∈ wrs c, Apart w.1 w.2 a (8 * min p.at2.cursors.length p.dcur.length) := fun w hw ↦
  (List.pairwise_append.mp hH.objs.1.2).2.2 w
    (List.mem_append_left _ (List.mem_append_left _ (wrs_eq c ▸ hw))) _ (List.mem_singleton_self _)

/-- **A function block is apart from the writable regions** (`HeadA.objs`). -/
theorem HeadA.wrs_own [ObPin] {σ : RtState} {xb : List Region} {d : DataMem}
    (hH : HeadA c s t yp p n j es' bl own xb σ tb d) {K : Region} (hK : K ∈ own) :
    ∀ w ∈ wrs c, Apart w.1 w.2 K.1 K.2 := fun w hw ↦
  (List.pairwise_append.mp (List.pairwise_append.mp hH.objs.1.2).1).2.2 w
    (List.mem_append_left _ (wrs_eq c ▸ hw)) K hK

/-- **`A`'s bytes are outer memory.** -/
theorem HeadA.out_A [ObPin] (hL : Layout c) {σ : RtState} {a : BitVec 64} {d : DataMem}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb d)
    {q : BitVec 64} (hq : InRange a (8 * min p.at2.cursors.length p.dcur.length) q) : Out c q :=
  out_of_apart hL (x := (a, 8 * min p.at2.cursors.length p.dcur.length))
    (hH.objs.1.1 _ (List.mem_append_right _ (List.mem_singleton_self _))) hH.wrs_A hq

/-- **No byte of the frame's first `2448` is `A`'s** (`HeadA.objs`). -/
theorem HeadA.frameA [ObPin] {σ : RtState} {a : BitVec 64} {d : DataMem}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb d)
    {u : Nat} (hu : u < 2448) :
    ¬ InRange a (8 * min p.at2.cursors.length p.dcur.length) (c.R + BitVec.ofNat 64 u) :=
  not_inRange_of_apart' ((List.pairwise_append.mp hH.objs.1.2).2.2 (c.R - 8#64, 2456) (by simp) _
      (List.mem_singleton_self _))
    (hH.objs.1.1 _ (List.mem_append_left _ (by simp)))
    (hH.objs.1.1 _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (hH.sofar.frame_hi (inRange_off0 hu))

/-- **A frame word off `128` stays across `AWrites`.** -/
theorem HeadA.frame_keep [ObPin] {σ : RtState} {a : BitVec 64} {d0 d : DataMem}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb d0)
    (hso : SameOutside d0 d (AWrites c a (min p.at2.cursors.length p.dcur.length))) {o k v : Nat}
    (hw : WordAt d0 (c.R + BitVec.ofNat 64 o) k v) (hon : o + k ≤ 2448)
    (hav : o + k ≤ 128 ∨ 136 ≤ o) : WordAt d (c.R + BitVec.ofNat 64 o) k v :=
  WordAt.of_agree hw fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hso _ fun h ↦ h.elim (hH.frameA (u := o + i) (by omega)) fun ⟨u, hu, he⟩ ↦ ?_
    have e := ofNat_inj64 (Nat.lt_trans (show o + i < 2448 by omega) (by norm_num))
      (Nat.lt_trans (show 128 + u < 2448 by omega) (by norm_num)) (add_left_cancel he)
    omega

/-- **`LoopA` now**: `HeadA` (`HeadA.keep`) and the frame's words (`HeadA.frame_keep`) at the
machine's memory. -/
theorem LoopA.now [ObPin] (hL : Layout c) {x : Nat} {g : Nat → BitVec 64} {m : MachineData}
    (h : LoopA c s t yp p n j es' bl own tb lines x g m) :
    ∃ (σ' : RtState) (a wd wc : BitVec 64), a ≠ 0 ∧
      HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ' tb
        m.dmem ∧
      (∀ q, InRange a (8 * min p.at2.cursors.length p.dcur.length) q → XbOff c tb q) ∧
      WordAt m.dmem (c.R + 128#64) 8 a.toNat ∧ WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat ∧
      WordAt m.dmem (c.R + 256#64) 8 wd.toNat ∧ WordAt m.dmem (c.R + 480#64) 8 wc.toNat ∧
      g 46 = wd + BitVec.ofNat 64 x ∧ g 47 = wc + BitVec.ofNat 64 x ∧
      g 48 = a + BitVec.ofNat 64 x := by
  obtain ⟨σ', a, _d0, ha, hH, -, hoff, hk, hso, h128, -, -, -, -, wd, wc, h256, h480, h176, g46, g47,
    g48⟩ := h
  exact ⟨σ', a, wd, wc, ha, hH.keep hL hoff hk hso, hoff, h128,
    hH.frame_keep hso h176 (by omega) (by omega), hH.frame_keep hso h256 (by omega) (by omega),
    hH.frame_keep hso h480 (by omega) (by omega), g46, g47, g48⟩

end

/-! ## The windows are fresh -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

omit [Host] in
/-- **A window of a `Vec`'s elements** (`x + sz ≤ 8 len`) is in its block (`8 cap` bytes). -/
theorem vec_win {d : DataMem} {a : BitVec 64} {h : VecHdr} {len x sz : Nat}
    (hv : VecHdrAt d a h len) (hx : x + sz ≤ 8 * len) (hsz : 0 < sz) :
    (h.ptr, 8 * h.cap.toNat) ∈ h.block 8 ∧ x + sz ≤ 8 * h.cap.toNat := by
  have hlc : len ≤ h.cap.toNat := hv.2.2.2
  have hne : h.cap ≠ 0 := by
    intro e
    rw [e] at hlc
    simp at hlc
    omega
  unfold VecHdr.block
  rw [ite_eq_right hne]
  exact ⟨List.mem_singleton_self _, by have := Nat.mul_le_mul_left 8 hlc; omega⟩

/-- **A window of a live block of the call**, apart from the writable regions: data memory, not
wrapping, apart from every base region, its bytes outer memory. -/
theorem win_of_live (hL : Layout c) {σ : RtState} {lv : List Region} {d : DataMem}
    (h : Sofar c σ lv tb d) {b : BitVec 64} {N : Nat} (hl : (b, N) ∈ lv) (hσ : (b, N) ∈ σ.live)
    (hwrs : ∀ w ∈ wrs c, Apart w.1 w.2 b N) {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ N) :
    Mapped d (b + BitVec.ofNat 64 x) sz ∧ NoWrap (b + BitVec.ofNat 64 x) sz ∧
      (∀ r ∈ Top.baseRegions c, Apart (b + BitVec.ofNat 64 x) sz r.1 r.2) ∧
      ∀ i < sz, Out c (b + BitVec.ofNat 64 x + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hnw, -, hlt, hpos, -⟩ := h.apart.2.2 _ hσ
  have hb := apart_base hL h hl hσ hpos hwrs
  exact ⟨mapped_win hm hx, noWrap_win hnw hsz hx, fun r hr ↦ apart_win hnw hsz hx (hb r hr),
    fun i hi ↦ out_of_apart hL (x := (b, N)) hnw hwrs
      (inRange_win (x := b) (n := N) (show N < 2 ^ 64 from lt_of_lt_of_le hlt (by norm_num)) hx hi)⟩

/-- **The copy loops' windows are fresh** (`Fresh2` from region `14`) at a template with windows
of `sz` bytes at byte offset `x` over `dcur` (`wd`, the frame's word `256`), `at2.cursors` (`wc`,
`480`) and `A`, output `j` (ghost `45`) at the frame's word `176`, with `HeadA` at the memory. -/
theorem fresh_loopA [ObPin] (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {B : Cut2} {i : Nat} {regs : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    {vregs : List (RegMm × List Sym)} {sz : Nat}
    (hB : B = Serial.sc i regs hw [outR, (46, sz), (47, sz), (48, sz)] al [14, 15] [] vregs)
    {σ : RtState} {a : BitVec 64} {m : MachineData}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb
      m.dmem)
    {x : Nat} (hsz : 0 < sz) (hx : x + sz ≤ 8 * min p.at2.cursors.length p.dcur.length)
    (h176 : WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat) {wd wc : BitVec 64}
    (h256 : WordAt m.dmem (c.R + 256#64) 8 wd.toNat) (h480 : WordAt m.dmem (c.R + 480#64) 8 wc.toNat)
    (g46 : g 46 = wd + BitVec.ofNat 64 x) (g47 : g 47 = wc + BitVec.ofNat 64 x)
    (g48 : g 48 = a + BitVec.ofNat 64 x) :
    Fresh2 c.m0 m (Out c) B g 14 := by
  subst hB
  have hso := hH.sofar
  obtain ⟨hc, hd, -, hP, -, hcs, hds, -, h480', h256', hpo⟩ := hH.pred
  obtain ⟨-, gs, -, ob, -, -, -, hj, -, -, -, -, hob, -, h24, -, h16, -, h176'⟩ := hH.model
  have ec : wc = hc.ptr := BitVec.eq_of_toNat_eq (h480.2.symm.trans h480'.2)
  have ed : wd = hd.ptr := BitVec.eq_of_toNat_eq (h256.2.symm.trans h256'.2)
  have e45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  -- the blocks: the cursors' and the steps' (in `own`), `A`, the outputs'
  obtain ⟨hKc, hxc⟩ := vec_win hP.cursors
    (show x + sz ≤ 8 * p.at2.cursors.length by have := Nat.min_le_left p.at2.cursors.length p.dcur.length; omega) hsz
  obtain ⟨hKd, hxd⟩ := vec_win hP.dcurs
    (show x + sz ≤ 8 * p.dcur.length by have := Nat.min_le_right p.at2.cursors.length p.dcur.length; omega) hsz
  have hKcO := hcs hKc
  have hKdO := hds hKd
  obtain ⟨hnwL, hpw⟩ := hH.objs.1
  have hpw1 := List.pairwise_append.mp hpw
  have hpw2 := List.pairwise_append.mp hpw1.1
  have nwOwn : ∀ K ∈ own, NoWrap K.1 K.2 := fun K hK ↦
    hnwL K (List.mem_append_left _ (List.mem_append_right _ hK))
  have nwA : NoWrap a (8 * min p.at2.cursors.length p.dcur.length) :=
    hnwL _ (List.mem_append_right _ (List.mem_singleton_self _))
  have lvOwn : ∀ K ∈ own, K ∈ [(a, 8 * min p.at2.cursors.length p.dcur.length)] ++ (bl ++ own) :=
    fun K hK ↦ List.mem_append_right _ (List.mem_append_right _ hK)
  have liveOwn : ∀ K ∈ own, K ∈ σ.live := fun K hK ↦ (hH.ownLive K (List.mem_append_left _ hK)).1
  -- the three windows
  have wA := win_of_live hL hso (List.mem_append_left _ (List.mem_singleton_self _))
    (hH.ownLive _ (List.mem_append_right _ (List.mem_singleton_self _))).1 hH.wrs_A hsz hx
  have wC := win_of_live hL hso (lvOwn _ hKcO) (liveOwn _ hKcO) (hH.wrs_own hKcO) hsz hxc
  have wD := win_of_live hL hso (lvOwn _ hKdO) (liveOwn _ hKdO) (hH.wrs_own hKdO) hsz hxd
  -- output `j`'s region, a window of the outputs' block
  have hjL : j < gs.length := hj
  have hOw : 584 * j + 584 ≤ outBytes * gs.length := by
    show 584 * j + 584 ≤ 584 * gs.length
    omega
  have nwO := nwOwn _ hob
  have o13 : ∀ (y : BitVec 64) (N : Nat), Apart ob (outBytes * gs.length) y N → NoWrap y N →
      x + sz ≤ N → Apart (y + BitVec.ofNat 64 x) sz (slot ob j) 584 := fun y N hap hnw hxN ↦
    apart_swap (apart_win nwO (by decide) hOw (apart_swap (apart_win hnw hsz hxN (apart_swap hap))))
  have hD13 : Apart (hd.ptr + BitVec.ofNat 64 x) sz (slot ob j) 584 :=
    o13 _ _ (apart_swap (pairwise_apart hpw2.2.1 hKdO hob
      (hpo ob gs.length h24 h16 _ (List.mem_append_right _ hKd)))) (nwOwn _ hKdO) hxd
  have hC13 : Apart (hc.ptr + BitVec.ofNat 64 x) sz (slot ob j) 584 :=
    o13 _ _ (apart_swap (pairwise_apart hpw2.2.1 hKcO hob
      (hpo ob gs.length h24 h16 _ (List.mem_append_left _ hKc)))) (nwOwn _ hKcO) hxc
  have hA13 : Apart (a + BitVec.ofNat 64 x) sz (slot ob j) 584 :=
    o13 _ _ (hpw1.2.2 _ (List.mem_append_right _ hob) _ (List.mem_singleton_self _)) nwA hx
  -- `A`'s window and the others'
  have aw : ∀ K ∈ own, ∀ y, x + sz ≤ K.2 → y = K.1 →
      Apart (a + BitVec.ofNat 64 x) sz (y + BitVec.ofNat 64 x) sz := fun K hK y hxK hy ↦ by
    subst hy
    exact apart_swap (apart_win (nwOwn K hK) hsz hxK (apart_swap (apart_win nwA hsz hx
      (apart_swap (hpw1.2.2 K (List.mem_append_right _ hK) _ (List.mem_singleton_self _))))))
  have hAD := aw _ hKdO hd.ptr hxd rfl
  have hAC := aw _ hKcO hc.ptr hxc rfl
  -- the template's regions
  have hR := hg.regions i regs hw [outR, (46, sz), (47, sz), (48, sz)] al [14, 15] [] vregs 0 []
    [] []
  have hbase : ∀ r2 b2 n2, r2 < 13 →
      ((Serial.sc i regs hw [outR, (46, sz), (47, sz), (48, sz)] al [14, 15] [] vregs).regions
        g)[r2]? = some (b2, n2) → (b2, n2) ∈ Top.baseRegions c := fun r2 b2 n2 hr2 h2 ↦ by
    rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr2)] at h2
    exact List.mem_of_getElem? h2
  have hown : ∀ r2 b2 n2, 13 ≤ r2 →
      ((Serial.sc i regs hw [outR, (46, sz), (47, sz), (48, sz)] al [14, 15] [] vregs).regions
        g)[r2]? = some (b2, n2) →
      (r2 = 13 ∧ b2 = slot ob j ∧ n2 = 584) ∨ (r2 = 14 ∧ b2 = hd.ptr + BitVec.ofNat 64 x ∧ n2 = sz) ∨
        (r2 = 15 ∧ b2 = hc.ptr + BitVec.ofNat 64 x ∧ n2 = sz) ∨
        (r2 = 16 ∧ b2 = a + BitVec.ofNat 64 x ∧ n2 = sz) := fun r2 b2 n2 hr2 h2 ↦ by
    rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; exact hr2),
      baseRegions_length] at h2
    have h2' : [(g 45, 584), (g 46, sz), (g 47, sz), (g 48, sz)][r2 - 13]? = some (b2, n2) := h2
    rw [e45, g46, g47, g48, ed, ec] at h2'
    rcases (show r2 - 13 = 0 ∨ r2 - 13 = 1 ∨ r2 - 13 = 2 ∨ r2 - 13 = 3 ∨ 4 ≤ r2 - 13 by omega)
      with e | e | e | e | e
    · rw [e] at h2'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inl ⟨by omega, rfl, rfl⟩
    · rw [e] at h2'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · rw [e] at h2'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inr (.inr (.inl ⟨by omega, rfl, rfl⟩))
    · rw [e] at h2'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inr (.inr (.inr ⟨by omega, rfl, rfl⟩))
    · rw [List.getElem?_eq_none (by simp; omega)] at h2'
      cases h2'
  have ro14 : (14 : Nat) ∈ Serial.baseRo ++ [14, 15] := by decide
  have ro15 : (15 : Nat) ∈ Serial.baseRo ++ [14, 15] := by decide
  have bornW : ∀ r < 17, 14 ≤ r →
      r ∈ Serial.baseBorn ++ (List.range 4).map (13 + ·) ++ ([] : List Nat) := by decide
  intro r hr b' n' hb'
  rcases hown r b' n' (by omega) hb' with ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact absurd hr (by decide)
  · -- `dcur`'s window (read-only)
    refine ⟨wD.1, wD.2.1, fun r2 b2 n2 hne h2 hro ↦ ?_, fun h ↦ absurd (bornW 14 (by decide) le_rfl) h,
      fun _ i hi ↦ .inl (wD.2.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · exact wD.2.2.1 _ (hbase r2 b2 n2 hr2 h2)
    · rcases hown r2 b2 n2 (by omega) h2 with ⟨-, rfl, rfl⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨-, rfl, rfl⟩
      · exact hD13
      · exact absurd e hne
      · subst e
        exact hro.elim (fun h ↦ absurd ro14 h) fun h ↦ absurd ro15 h
      · exact apart_swap hAD
  · -- `at2.cursors`' window (read-only)
    refine ⟨wC.1, wC.2.1, fun r2 b2 n2 hne h2 hro ↦ ?_, fun h ↦ absurd (bornW 15 (by decide) (by decide)) h,
      fun _ i hi ↦ .inl (wC.2.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · exact wC.2.2.1 _ (hbase r2 b2 n2 hr2 h2)
    · rcases hown r2 b2 n2 (by omega) h2 with ⟨-, rfl, rfl⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨-, rfl, rfl⟩
      · exact hC13
      · subst e
        exact hro.elim (fun h ↦ absurd ro15 h) fun h ↦ absurd ro14 h
      · exact absurd e hne
      · exact apart_swap hAC
  · -- `A`'s window
    refine ⟨wA.1, wA.2.1, fun r2 b2 n2 hne h2 _ ↦ ?_, fun h ↦ absurd (bornW 16 (by decide) (by decide)) h,
      fun _ i hi ↦ .inl (wA.2.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · exact wA.2.2.1 _ (hbase r2 b2 n2 hr2 h2)
    · rcases hown r2 b2 n2 (by omega) h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨e, -, -⟩
      · exact hA13
      · exact hAD
      · exact hAC
      · exact absurd e hne

/-! ## The stores -/

/-- **A store's value is `start(b)`'s cursor**: over a template's windows at byte offset `x` (region
`14` over `dcur`, `15` over `at2.cursors`, ghost `50` `b`) with `HeadA` at its memory, the value
at window offset `o` is entry `(x + o) / 8`'s. -/
theorem store_entry [ObPin] {E : Env} {xb : List Region} {σ : RtState}
    (hH : HeadA c s t yp p n j es' bl own xb σ tb E.mem0) {wd wc : BitVec 64}
    (h256 : WordAt E.mem0 (c.R + 256#64) 8 wd.toNat) (h480 : WordAt E.mem0 (c.R + 480#64) 8 wc.toNat)
    {x o i : Nat} (hxo : x + o = 8 * i) (hi : i < min p.at2.cursors.length p.dcur.length)
    (h14 : E.base 14 = wd + BitVec.ofNat 64 x) (h15 : E.base 15 = wc + BitVec.ofNat 64 x)
    (h50 : E.vars 50 = BitVec.ofNat 64 (bnd n c.threads j)) {d' : DataMem} {q : BitVec 64}
    (hw : WordAt d' q 8
      (E.load 15 o 8 + E.load 14 o 8 * (E.vars 50 + 18446744073709551614#64)).toNat) :
    WordAt d' q 8 ((p.start (bnd n c.threads j)).cursors.getD i 0) := by
  obtain ⟨hc, hd, -, hP, -, -, -, -, h480', h256', -⟩ := hH.pred
  obtain ⟨-, gs, -, -, -, -, hlen, hj, -⟩ := hH.model
  have hjs : j < segmentCount n c.threads := by rw [← hlen]; exact hj
  have ec : wc = hc.ptr := BitVec.eq_of_toNat_eq (h480.2.symm.trans h480'.2)
  have ed : wd = hd.ptr := BitVec.eq_of_toNat_eq (h256.2.symm.trans h256'.2)
  have h1 : i < p.at2.cursors.length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have h2 : i < p.dcur.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have ea : ∀ b : BitVec 64, b + BitVec.ofNat 64 x + BitVec.ofNat 64 o =
      b + BitVec.ofNat 64 (8 * i) := fun b ↦ by rw [addr_add, hxo]
  have l15 : E.load 15 o 8 = BitVec.ofNat 64 (p.at2.cursors.getD i 0) := eval_load (by
    rw [h15, ec, ea, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    exact hP.cursor i h1)
  have l14 : E.load 14 o 8 = BitVec.ofNat 64 (p.dcur.getD i 0) := eval_load (by
    rw [h14, ed, ea, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    exact hP.dcur i h2)
  rw [l15, l14, h50] at hw
  exact entry_word hw h1 h2 (two_le_bnd hjs) rfl

/-! ## A loop's leaf -/

/-- **What a loop's leaf keeps and adds**: from `LoopA` at byte offset `x` (memory `m`), a leaf
(memory `m'`) that changes only `A`'s window (`sz` bytes at ghost `48`) and stores `k` entries from
entry `x / 8`: `A` filled to `x / 8 + k`, memory since `cAllocA` changed only in `AWrites`, the
frame's words. -/
theorem LoopA.write [ObPin] {x : Nat} {g : Nat → BitVec 64} {m m' : MachineData}
    (h : LoopA c s t yp p n j es' bl own tb lines x g m) {sz k : Nat}
    (hxs : x + sz ≤ 8 * min p.at2.cursors.length p.dcur.length) (hk' : Kept m.dmem m'.dmem)
    (hso' : SameOutside m.dmem m'.dmem fun q ↦ ∃ i < sz, q = g 48 + BitVec.ofNat 64 i)
    (hnew : ∀ u < k, WordAt m'.dmem (g 48 + BitVec.ofNat 64 (8 * u)) 8
      ((p.start (bnd n c.threads j)).cursors.getD (x / 8 + u) 0)) :
    ∃ (σ' : RtState) (a : BitVec 64) (d0 : DataMem) (wd wc : BitVec 64), a ≠ 0 ∧
      HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ' tb d0 ∧
      LinesOffLv c.threads lines ([(a, 8 * min p.at2.cursors.length p.dcur.length)] ++ (bl ++ own)) ∧
      (∀ q, InRange a (8 * min p.at2.cursors.length p.dcur.length) q → XbOff c tb q) ∧
      Kept d0 m'.dmem ∧ SameOutside d0 m'.dmem (AWrites c a (min p.at2.cursors.length p.dcur.length)) ∧
      WordAt m'.dmem (c.R + 128#64) 8 a.toNat ∧
      AFill p (bnd n c.threads j) a m'.dmem (x / 8 + k) ∧
      g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ x % 8 = 0 ∧
      WordAt d0 (c.R + 256#64) 8 wd.toNat ∧ WordAt d0 (c.R + 480#64) 8 wc.toNat ∧
      WordAt d0 (c.R + 176#64) 8 (g 45).toNat ∧ WordAt m'.dmem (c.R + 176#64) 8 (g 45).toNat ∧
      WordAt m.dmem (c.R + 256#64) 8 wd.toNat ∧ WordAt m.dmem (c.R + 480#64) 8 wc.toNat ∧
      WordAt m.dmem (c.R + 128#64) 8 a.toNat ∧
      g 46 = wd + BitVec.ofNat 64 x ∧ g 47 = wc + BitVec.ofNat 64 x ∧
      g 48 = a + BitVec.ofNat 64 x := by
  obtain ⟨σ', a, d0, ha, hH, hlo, hoff, hk, hso, h128, h50, hx8, -, hf, wd, wc, h256, h480, h176,
    g46, g47, g48⟩ := h
  have hlt : 8 * min p.at2.cursors.length p.dcur.length < 2 ^ 64 := by
    have := hH.setup.1
    omega
  -- the window's bytes are `A`'s, from `x` on
  have hwin : ∀ q, (∃ i < sz, q = g 48 + BitVec.ofNat 64 i) → ∃ v, x ≤ v ∧
      v < 8 * min p.at2.cursors.length p.dcur.length ∧ q = a + BitVec.ofNat 64 v := by
    rintro q ⟨i, hi, rfl⟩
    exact ⟨x + i, by omega, by omega, by rw [g48, addr_add]⟩
  have hwA : ∀ q, (∃ i < sz, q = g 48 + BitVec.ofNat 64 i) →
      InRange a (8 * min p.at2.cursors.length p.dcur.length) q := fun q hq ↦ by
    obtain ⟨v, -, hv, rfl⟩ := hwin q hq
    exact inRange_off0 hv
  have hso2 : SameOutside d0 m'.dmem (AWrites c a (min p.at2.cursors.length p.dcur.length)) :=
    (hso.trans hso').mono fun q hq ↦ hq.elim id fun h ↦ .inl (hwA q h)
  -- the frame: apart from `A`
  have fr : ∀ {o v : Nat}, WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v → o + 8 ≤ 2448 →
      WordAt m'.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun {o _} hw ho ↦
    WordAt.of_agree hw fun i hi ↦ hso' _ fun hq ↦ hH.frameA (u := o + i) (by omega)
      (by rw [← addr_add]; exact hwA _ hq)
  -- the entries filled before, which the window does not hold, and the new ones
  have hf' : AFill p (bnd n c.threads j) a m'.dmem (x / 8) :=
    hf.keep fun i hi ↦ hso' _ fun hq ↦ by
      obtain ⟨v, hv, hv8, he⟩ := hwin _ hq
      have e := ofNat_inj64 (Nat.lt_trans (show i < 8 * min p.at2.cursors.length p.dcur.length by
        omega) hlt) (Nat.lt_trans hv8 hlt) (add_left_cancel he)
      omega
  have hall : AFill p (bnd n c.threads j) a m'.dmem (x / 8 + k) :=
    hf'.ext fun u hu ↦ by
      have hu' := hnew u hu
      rwa [g48, addr_add, show x + 8 * u = 8 * (x / 8 + u) by omega] at hu'
  have hn128 := hH.frame_keep hso (show WordAt d0 (c.R + BitVec.ofNat 64 176) 8 (g 45).toNat from h176)
    (by omega) (by omega)
  exact ⟨σ', a, d0, wd, wc, ha, hH, hlo, hoff, hk.trans hk', hso2, fr h128 (by omega), hall, h50,
    hx8, h256, h480, h176, fr hn128 (by omega), hH.frame_keep hso h256 (by omega) (by omega),
    hH.frame_keep hso h480 (by omega) (by omega), h128, g46, g47, g48⟩

/-- **`LoopA` at the next offset** `x' = x + 8 k` after a loop's leaf (`LoopA.write`), the ghosts
`g'` with output `j`'s and `b` kept and the windows at the frame's words plus `x'` (`hwin`, at the
leaf's source memory `m`). -/
theorem LoopA.next [ObPin] {x : Nat} {g : Nat → BitVec 64} {m m' : MachineData}
    (h : LoopA c s t yp p n j es' bl own tb lines x g m) {sz k : Nat}
    (hxs : x + sz ≤ 8 * min p.at2.cursors.length p.dcur.length) (hk' : Kept m.dmem m'.dmem)
    (hso' : SameOutside m.dmem m'.dmem fun q ↦ ∃ i < sz, q = g 48 + BitVec.ofNat 64 i)
    (hnew : ∀ u < k, WordAt m'.dmem (g 48 + BitVec.ofNat 64 (8 * u)) 8
      ((p.start (bnd n c.threads j)).cursors.getD (x / 8 + u) 0))
    {g' : Nat → BitVec 64} {x' : Nat} (hx' : x' = x + 8 * k)
    (hx'le : x' ≤ 8 * min p.at2.cursors.length p.dcur.length) (e45 : g' 45 = g 45)
    (e50 : g' 50 = g 50)
    (hwin : ∀ wd wc a : BitVec 64, WordAt m.dmem (c.R + 256#64) 8 wd.toNat →
      WordAt m.dmem (c.R + 480#64) 8 wc.toNat → WordAt m.dmem (c.R + 128#64) 8 a.toNat →
      g' 46 = wd + BitVec.ofNat 64 x' ∧ g' 47 = wc + BitVec.ofNat 64 x' ∧
        g' 48 = a + BitVec.ofNat 64 x') :
    LoopA c s t yp p n j es' bl own tb lines x' g' m' := by
  obtain ⟨σ', a, d0, wd, wc, ha, hH, hlo, hoff, hk, hso, h128, hf, h50, hx8, h256, h480, h176, -,
    h256m, h480m, h128m, -, -, -⟩ := h.write hxs hk' hso' hnew
  obtain ⟨g46, g47, g48⟩ := hwin wd wc a h256m h480m h128m
  refine ⟨σ', a, d0, ha, hH, hlo, hoff, hk, hso, h128, e50.trans h50, by omega, hx'le, ?_, wd, wc,
    h256, h480, by rw [e45]; exact h176, g46, g47, g48⟩
  rw [show x' / 8 = x / 8 + k by omega]
  exact hf

/-- **The loops' end** after a loop's leaf that fills the last entries (`x + 8 k = 8 nn`, `0 < nn`):
`HeadA` at the leaf's memory (`HeadA.keep`), `end`'s block filled (`AEnd`), the lines off the
blocks, `A`'s bytes off the environments and the kit, output `j` at the frame's word `176`, `b`. -/
theorem LoopA.final [ObPin] (hL : Layout c) {x : Nat} {g : Nat → BitVec 64} {m m' : MachineData}
    (h : LoopA c s t yp p n j es' bl own tb lines x g m) {sz k : Nat}
    (hxs : x + sz ≤ 8 * min p.at2.cursors.length p.dcur.length) (hk' : Kept m.dmem m'.dmem)
    (hso' : SameOutside m.dmem m'.dmem fun q ↦ ∃ i < sz, q = g 48 + BitVec.ofNat 64 i)
    (hnew : ∀ u < k, WordAt m'.dmem (g 48 + BitVec.ofNat 64 (8 * u)) 8
      ((p.start (bnd n c.threads j)).cursors.getD (x / 8 + u) 0))
    (hend : x + 8 * k = 8 * min p.at2.cursors.length p.dcur.length)
    (hpos : 0 < min p.at2.cursors.length p.dcur.length) :
    ∃ (σ' : RtState) (a : BitVec 64),
      HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ' tb
        m'.dmem ∧
      AEnd c p (bnd n c.threads j) [(a, 8 * min p.at2.cursors.length p.dcur.length)] m'.dmem ∧
      LinesOffLv c.threads lines ([(a, 8 * min p.at2.cursors.length p.dcur.length)] ++ (bl ++ own)) ∧
      (∀ q, InRange a (8 * min p.at2.cursors.length p.dcur.length) q → XbOff c tb q) ∧
      WordAt m'.dmem (c.R + 176#64) 8 (g 45).toNat ∧ g 50 = BitVec.ofNat 64 (bnd n c.threads j) := by
  obtain ⟨σ', a, _d0, -, -, -, hH, hlo, hoff, hk, hso, h128, hf, h50, hx8, -, -, -, h176, -⟩ :=
    h.write hxs hk' hso' hnew
  refine ⟨σ', a, hH.keep hL hoff hk hso, aEnd_of_fill h128
    (fun h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp hpos)) (fun _ ↦ rfl) ?_, hlo, hoff, h176, h50⟩
  rw [show min p.at2.cursors.length p.dcur.length = x / 8 + k by omega]
  exact hf

end

/-! ## The edges -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- **A loop leaf's writes are covered**: the frame's and the objects' by the target's dirty ranges
(`hcv`, from `covered`), `A`'s window (`w`) as outer memory. -/
theorem cov_win {A B : Cut2} {E E' : Env} {g g' : Nat → BitVec 64} {w : Nat × Nat × Nat}
    (hcv : ∀ a, InLim E (A.dirty ++ Serial.writable) a → InLim E' B.dirty a)
    (hw : ∀ a, InLim E [w] a → Out c a) :
    ∀ a, InLim E (A.dirty ++ (Serial.writable ++ [w])) a ∨ NoH g a →
      InLim E' B.dirty a ∨ NoH g' a ∨ Out c a := by
  rintro a (h | h)
  · rcases inLim_append.mp h with h | h
    · exact .inl (hcv a (inLim_append.mpr (.inl h)))
    · rcases inLim_append.mp h with h | h
      · exact .inl (hcv a (inLim_append.mpr (.inr h)))
      · exact .inr (.inr (hw a h))
  · exact (h : False).elim

/-- **A leaf into a copy loop's template** `B` (`cVecA` or `cOneA`: windows of `sz` bytes at the
frame's words `256`, `480`, `128` plus `X`): `At2` at `B` from `LoopA` at the leaf's memory with
`X` at the byte offset `x`, the edge `hok` and its cover `hcov`. -/
theorem loopA_next [ObPin] (hL : Layout c) {it : BitVec 64} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hg : BaseG c it g) (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {B : Cut2} {i : Nat}
    {regs : List (Reg64 × Sym)} {X : Sym} {sz : Nat} {vregs : List (RegMm × List Sym)}
    (hB : B = Serial.sc i regs hw [outR, (46, sz), (47, sz), (48, sz)]
      [outAl, (winAt 256 X, 14, 0), (winAt 480 X, 15, 0), (winAt 128 X, 16, 0)] [14, 15] []
      vregs)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) B.dirty a ∨
        NoH (gOf σ (A.envAt c.k g st.data)) a ∨ Out c a)
    {x : Nat} (hsz : 0 < sz) (hxs : x + sz ≤ 8 * min p.at2.cursors.length p.dcur.length)
    (hX : X.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) = BitVec.ofNat 64 x)
    (hLA : LoopA c s t yp p n j es' bl own tb lines x (gOf σ (A.envAt c.k g st.data)) st'.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  obtain ⟨_σ', a, wd, wc, -, hH, -, h128, h176, h256, h480, g46, g47, g48⟩ := hLA.now hL
  have hR : B.regions (gOf σ (A.envAt c.k g st.data)) = Top.baseRegions c ++
      [((gOf σ (A.envAt c.k g st.data)) 45, 584), ((gOf σ (A.envAt c.k g st.data)) 46, sz),
        ((gOf σ (A.envAt c.k g st.data)) 47, sz), ((gOf σ (A.envAt c.k g st.data)) 48, sz)] := by
    subst hB
    exact hg'.regions i regs hw _ _ [14, 15] [] vregs 0 [] [] []
  have hal : B.aliases =
      [outAl, (winAt 256 X, 14, 0), (winAt 480 X, 15, 0), (winAt 128 X, 16, 0)] := by
    subst hB
    rfl
  have hbd : B.bounds = Serial.spillAligned ++ [] := by
    subst hB
    rfl
  have hbs : ∀ r b' n', (B.regions (gOf σ (A.envAt c.k g st.data)))[r]? = some (b', n') →
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base r = b' :=
    fun _ _ _ h ↦ Env.base_eq h
  have hb0 := hbs 0 (c.R - 8#64) 2456 (by rw [hR]; rfl)
  have hb13 := hbs 13 ((gOf σ (A.envAt c.k g st.data)) 45) 584 (by rw [hR]; rfl)
  have hb14 := hbs 14 ((gOf σ (A.envAt c.k g st.data)) 46) sz (by rw [hR]; rfl)
  have hb15 := hbs 15 ((gOf σ (A.envAt c.k g st.data)) 47) sz (by rw [hR]; rfl)
  have hb16 := hbs 16 ((gOf σ (A.envAt c.k g st.data)) 48) sz (by rw [hR]; rfl)
  have e0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y ↦ BitVec.add_zero y
  refine hA.next_out hm hpc hok (fresh_loopA hL hg' hB hH hsz hxs h176 h256 h480 g46 g47 g48)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hcov hP
  · -- the aliases: output `j` at the frame's word `176`, the windows at `256`, `480`, `128`
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · show (B.envAt c.k _ st'.data).load 0 (176 + 8) 8 = (B.envAt c.k _ st'.data).base 13 +
        BitVec.ofInt 64 0
      rw [frame_load hb0 h176, hb13, ofNat_toNat', e0]
    · show BinOp.apply .add .W64 ((B.envAt c.k _ st'.data).load 0 (256 + 8) 8)
          (X.eval (B.envAt c.k _ st'.data)) = (B.envAt c.k _ st'.data).base 14 + BitVec.ofInt 64 0
      rw [frame_load hb0 h256, hX, add_apply, ofNat_toNat' wd, hb14, g46, e0]
    · show BinOp.apply .add .W64 ((B.envAt c.k _ st'.data).load 0 (480 + 8) 8)
          (X.eval (B.envAt c.k _ st'.data)) = (B.envAt c.k _ st'.data).base 15 + BitVec.ofInt 64 0
      rw [frame_load hb0 h480, hX, add_apply, ofNat_toNat' wc, hb15, g47, e0]
    · show BinOp.apply .add .W64 ((B.envAt c.k _ st'.data).load 0 (128 + 8) 8)
          (X.eval (B.envAt c.k _ st'.data)) = (B.envAt c.k _ st'.data).base 16 + BitVec.ofInt 64 0
      rw [frame_load hb0 h128, hX, add_apply, ofNat_toNat' a, hb16, g48, e0]
  · -- the bounds: the spills' and the constants' alignment
    rw [hbd, List.append_nil] at hq
    have h0 : ∀ r, r < 13 → (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).regions[r]? =
        (Top.baseRegions c)[r]? := fun r hr ↦ by
      show (B.regions (gOf σ (A.envAt c.k g st.data)))[r]? = _
      rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
    exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
      ((h0 11 (by decide)).trans rfl) q hq

/-- **A leaf at `cSteps`** (no new region) from a template with output `j` (ghost `45`) at the
frame's word `176` of the leaf's memory: `At2.next_out` with the bounds (`spill_ok`), the alias and
the cover `hcov`. -/
theorem steps_next (hL : Layout c) {it : BitVec 64} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hg : BaseG c it g) (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (c.k + cSteps.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A cSteps 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (cSteps.envAt c.k (gOf [] (A.envAt c.k g st.data)) st'.data) cSteps.dirty a ∨
        NoH (gOf [] (A.envAt c.k g st.data)) a ∨ Out c a)
    (h176 : WordAt st'.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf [] (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P' (gOf [] (A.envAt c.k g st.data)) st' c.rel := by
  have hg' : BaseG c it (gOf [] (A.envAt c.k g st.data)) :=
    hg.of_gOf (fun q hq ↦ by cases hq) fun _ ↦ rfl
  have hR : cSteps.regions (gOf [] (A.envAt c.k g st.data)) = Top.baseRegions c ++ [(g 45, 584)] :=
    hg'.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have hb0 : (cSteps.envAt c.k (gOf [] (A.envAt c.k g st.data)) st'.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cSteps.regions _)[0]? = _ by rw [hR]; rfl)
  have hb13 : (cSteps.envAt c.k (gOf [] (A.envAt c.k g st.data)) st'.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cSteps.regions _)[13]? = _ by rw [hR]; rfl)
  refine hA.next_out hm hpc hok (fresh2_none (by decide)) (fun q hq ↦ ?_) (fun q hq ↦ ?_) hcov hP
  · obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (cSteps.envAt c.k _ st'.data).load 0 (176 + 8) 8 =
      (cSteps.envAt c.k _ st'.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0 h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    have h0 : ∀ r, r < 13 →
        (cSteps.envAt c.k (gOf [] (A.envAt c.k g st.data)) st'.data).regions[r]? =
          (Top.baseRegions c)[r]? := fun r hr ↦
      hg'.region_base (i := 2317) (regs := headRegs) (words := hw) (rs := [outR]) (al := [outAl])
        (ro := []) (born := []) (vregs := []) (ret := 2339) (labs := []) (bnds := []) (dty := []) hr
    exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
      ((h0 11 (by decide)).trans rfl) q hq'

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
