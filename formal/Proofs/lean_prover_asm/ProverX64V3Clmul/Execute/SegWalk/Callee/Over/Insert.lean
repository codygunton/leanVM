module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Fresh

/-!
# `Segment::over` (x86-64): the insert

- `slot_stage` (`158` to `177`): the new cell copied to the frame's `80..104`, `find_insert_slot`.
- `Wrote`: the insert's writes; `Wrote.held`: the overlay held after them, with the new entry.
- `write_stage` (`177` to `201`): the writes run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (foldHash SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegmentOver
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange not_both_off)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0 apart_symm)
open ProverX64V3Clmul.Pool.Fixups (load_eval and_mask_mod bucket_alias ctz_spec)

@[expose] public section

/-- The overlay's entry for the new cell. -/
def ent (cell : Cell) : OverV := ⟨cell, cell.count, 0⟩

/-- **The insert's writes**: memory `d'` is `d` but for the slot `I`'s control byte and its mirror,
the header's `growth_left` and `items`, and the slot's bucket. -/
structure Wrote (c : OCtx) (ctrl : BitVec 64) (g : OverG) (x : Nat) (cell : Cell) (I : Nat)
    (d d' : DataMem) : Prop where
  kept : Kept d d'
  other : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p → ¬ InRange (HashTable.bucketAt ctrl 48 I) 48 p →
    p ≠ ctrl + BitVec.ofNat 64 I →
    p ≠ ctrl + BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I) → d'.get? p = d.get? p
  ctrlI : d'.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash x))
  ctrlM : d'.get? (ctrl + BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I)) =
    some (HashTable.h2 (foldHash x))
  growth : WordAt d' (c.hdr + 16#64) 8
    (if g.ctrl I = HashTable.ctrlEmpty then g.growth - 1 else g.growth)
  items : WordAt d' (c.hdr + 24#64) 8 (g.items + 1)
  key : WordAt d' (HashTable.bucketAt ctrl 48 I) 4 x
  cellAt : CellAt d' (HashTable.bucketAt ctrl 48 I + 8#64) cell
  init : WordAt d' (HashTable.bucketAt ctrl 48 I + 40#64) 4 cell.count
  delta : WordAt d' (HashTable.bucketAt ctrl 48 I + 44#64) 4 0

end

public section

/-! ## Arithmetic -/

theorem byteOf_trunc8 (v : BitVec 64) :
    Sym.byteOf (UnOp.apply .trunc .W8 v) 0 = UInt8.ofNat (v.toNat % 256) := by
  simp only [Sym.byteOf, UnOp.apply, toNat_ext, toNat_low, Width.bits, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]

/-- Two parts of a range at separate offsets are apart. -/
theorem apart_offs {b : BitVec 64} {m o k o' k' : Nat} (hnw : NoWrap b m) (h1 : o + k ≤ m)
    (h2 : o' + k' ≤ m) (hk : 0 < k) (hk' : 0 < k') (hs : o + k ≤ o' ∨ o' + k' ≤ o) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') k' := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- A part of a range apart from another. -/
theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (hk : o + k ≤ m) (hk0 : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

/-- A control byte as an offset in the table's block. -/
theorem ctrl_off (ctrl : BitVec 64) (mask j : Nat) : ctrl + BitVec.ofNat 64 j =
    (tblk ctrl mask).1 + BitVec.ofNat 64 (48 * (mask + 1) + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ctrl_base]

/-- `set_ctrl`'s mirror: `((I - 16) & mask) + 16`. -/
theorem mirror_eval {K V : Type} {g : HashTable.RawTable K V} (hs : g.Shape)
    (hm : g.mask < 2 ^ 64) (I : Nat) :
    ((BitVec.ofNat 64 I + BitVec.ofNat 64 18446744073709551600) &&& BitVec.ofNat 64 g.mask) =
      BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I - 16) := by
  obtain ⟨b, hb⟩ := hs.pow2
  have hb64 : b ≤ 64 := by
    by_contra h
    have : 2 ^ 65 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hq⟩ : g.mask + 1 ∣ 2 ^ 64 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb64
  have e : (I + 18446744073709551600) % (g.mask + 1) = (I + 16 * g.mask) % (g.mask + 1) := by
    have h1 : (I + 18446744073709551600 + (g.mask + 1) * 16) % (g.mask + 1) =
        (I + 18446744073709551600) % (g.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    have h2 : (I + 16 * g.mask + (g.mask + 1) * q) % (g.mask + 1) =
        (I + 16 * g.mask) % (g.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    rw [← h1, ← h2, ← hq]
    congr 1
    omega
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    and_mask_mod hm, hs.and_mask, e, HashTable.RawTable.mirrorPos, Nat.add_sub_cancel,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos _)) hm)).symm

theorem mirror_le {K V : Type} (g : HashTable.RawTable K V) (I : Nat) :
    16 ≤ HashTable.RawTable.mirrorPos g.mask I ∧
      HashTable.RawTable.mirrorPos g.mask I ≤ g.mask + 16 := by
  have := Nat.mod_lt (I + 16 * g.mask) (show 0 < g.mask + 1 by omega)
  unfold HashTable.RawTable.mirrorPos
  omega

theorem bounds_align {env : Env} [Kraken.Labels] {r : Nat} {b : BitVec 64} (hb : env.base r = b)
    (ha : b.toNat % 16 = 0) :
    AllOf (fun p : Sym × Nat => (p.1.eval env).toNat < p.2) [alignFact r 16] := by
  refine ⟨?_, trivial⟩
  show ((Sym.bin .and .W64 (.ptr r 0) (.lit 15)).eval env).toNat < 1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

section held

variable [Kraken.Labels] {c : OCtx} {ctrl : BitVec 64} {g : OverG} {x : Nat} {cell : Cell} {σ : RtState}
  {mp : Nat → Option OverV}

/-- **The overlay held after the insert's writes.** -/
theorem Wrote.held {m m' : MachineData} (H : OH c σ m.dmem ctrl g mp) (G : c.Geo) {I : Nat}
    (hw : Wrote c ctrl g x cell I m.dmem m'.dmem) (hx : mp x = none) (hroom : 0 < g.growth)
    (hs : g.findInsertSlot (foldHash x) = some I) :
    OStep c σ (ob ctrl g) σ (ob ctrl (g.setSlot I x (ent cell) (HashTable.h2 (foldHash x)))) m m' ∧
      OH c σ m'.dmem ctrl (g.setSlot I x (ent cell) (HashTable.h2 (foldHash x)))
        (fun k' ↦ if k' = x then some (ent cell) else mp k') := by
  obtain ⟨hI, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hs
  have hm : g.mask ≠ 0 := fun h0 ↦ by have := (H.tab.rep.empty h0).2.1; omega
  have hT := OH.mem_tblk (ctrl := ctrl) hm
  have hTn := (H.blk hT).2.1
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := HashTable.RawTable.mirrorPos g.mask I with hMd
  -- The writes lie in the header and the table's block.
  have hinT : ∀ {o n p}, o + n ≤ 48 * (g.mask + 1) + g.mask + 1 + 16 →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p →
      InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun ho hp ↦
    inRange_part hTn (by simp only [tblk]; omega) hp
  have hbI : HashTable.bucketAt ctrl 48 I = _ := bucket_base ctrl hI
  have one : ∀ {q p : BitVec 64}, p = q → InRange q 1 p := fun h ↦ by
    subst h; unfold InRange; rw [BitVec.sub_self]; decide
  have hout : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p →
      ¬ InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun p h1 h2 ↦ hw.other p h1 (fun h ↦ h2 (hinT (by omega) (hbI ▸ h)))
      (fun h ↦ h2 (hinT (n := 1) (by omega) (ctrl_off ctrl g.mask I ▸ one h)))
      (fun h ↦ h2 (hinT (n := 1) (by omega) (ctrl_off ctrl g.mask M ▸ one h)))
  have hhn : NoWrap c.hdr 32 := OH.hdr_nw G.selfNw
  have hhp : ∀ {p}, InRange (c.hdr + 16#64) 16 p → InRange c.hdr 32 p := fun h ↦
    inRange_part (o := 16) hhn (by decide) h
  have hhT : ∀ {p}, InRange c.hdr 32 p → ¬ InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p :=
    fun h1 h2 ↦ (H.off _ (G.wr (.inr (.inl h1)))).2.2 ⟨_, hT, h2⟩
  have hstep : OStep c σ (ob ctrl g) σ (ob ctrl (g.setSlot I x (ent cell) (HashTable.h2 (foldHash x))))
      m m' := H.writes G hw.kept
    (fun p hp ↦ hout p (fun h ↦ hp (.inl (.inr (.inl (hhp h))))) fun h ↦ hp (.inr ⟨_, hT, h⟩))
    fun _ ↦ .rfl
  have hd : ∀ {o n o' n' p}, o + n ≤ 48 * (g.mask + 1) + g.mask + 1 + 16 →
      o' + n' ≤ 48 * (g.mask + 1) + g.mask + 1 + 16 → (o + n ≤ o' ∨ o' + n' ≤ o) →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p →
      ¬ InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o') n' p := fun h1 h2 h3 h4 ↦
    not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega) h3 h4
  refine ⟨hstep, H.next G hstep ?_ fun h0 ↦ absurd h0 hm⟩
  refine H.tab.insert hx hs (fun _ ↦ hroom) (AgreeAt.of_inRange fun p hp ↦ hout p (fun h ↦ ?_)
    (hhT (inRange_mono hp (by decide)))) hw.growth hw.items (fun j hj ↦ ?_)
    ⟨hw.key, fun i hi ↦ hw.kept _ ((H.off_bucket G hm hI).1 i hi), hw.cellAt, hw.init, hw.delta⟩
    fun j hj hf ↦ ?_
  · exact not_both_off (o := 0) (k := 16) (o' := 16) (k' := 16) hhn (by decide) (by decide)
      (.inl (by decide)) (by simpa using hp) h
  · unfold HashTable.ctrlLen at hj
    show _ = some (if j = I ∨ j = M then _ else g.ctrl j)
    by_cases h : j = I ∨ j = M
    · rw [ite_eq_left h]
      rcases h with rfl | rfl
      · exact hw.ctrlI
      · exact hw.ctrlM
    · rw [ite_eq_right h, not_or] at *
      have hjr : InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 (48 * (g.mask + 1) + j)) 1
          (ctrl + BitVec.ofNat 64 j) := ctrl_off ctrl g.mask j ▸ one rfl
      rw [hw.other _ (fun h' ↦ hhT (hhp h') (hinT (by omega) hjr))
        (fun h' ↦ hd (by omega) (by omega) (.inr (by omega)) hjr (hbI ▸ h'))
        (fun h' ↦ hd (n' := 1) (by omega) (by omega) (by omega) hjr (ctrl_off ctrl g.mask I ▸ one h'))
        (fun h' ↦ hd (n' := 1) (by omega) (by omega) (by omega) hjr (ctrl_off ctrl g.mask M ▸ one h'))]
      exact H.tab.tab.ctrlBytes j hj
  · have hjI : j ≠ I := fun e ↦ hnf (e ▸ hf)
    have hbj : HashTable.bucketAt ctrl 48 j = _ := bucket_base ctrl hj
    refine AgreeAt.of_inRange fun p hp ↦ ?_
    rw [hbj] at hp
    exact hw.other p (fun h' ↦ hhT (hhp h') (hinT (by omega) hp))
      (fun h' ↦ hd (by omega) (by omega) (by omega) hp (hbI ▸ h'))
      (fun h' ↦ hd (n' := 1) (by omega) (by omega) (.inl (by omega)) hp (ctrl_off ctrl g.mask I ▸ one h'))
      (fun h' ↦ hd (n' := 1) (by omega) (by omega) (.inl (by omega)) hp (ctrl_off ctrl g.mask M ▸ one h'))

end held

variable [Host] {k : Nat} {c : OCtx} {m0 : MachineData} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64}
  {g0 g : OverG} {s : SegMem GPow} {x : Nat} {sc : BitVec 64}
  {t : ProverAsm.Model.Segments.RawTable Cell} {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat}
  {ab : Bool}

/-- **The slot found**, the new cell copied (`158` to `177`). -/
theorem slot_stage (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    (h : Fresh k c m0 σ0 ctrl0 g0 s x ab st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ ctrl g I, Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st'.data ∧
      1 ≤ g.growth ∧ Fr c m0 x st'.data ∧ CellFr c.F 80 (s.fresh x) st'.data ∧
      g.findInsertSlot (foldHash x) = some I ∧ reg st'.data .rax = BitVec.ofNat 64 g.mask ∧
      reg st'.data .rcx = ctrl ∧ reg st'.data .rdx = BitVec.ofNat 64 I ∧
      reg st'.data .r8 = BitVec.ofNat 64 (g.ctrl I).toNat ∧ st'.pc = Host.addrOf (k + 177)) st := by
  have G := Φ.G
  obtain ⟨σ, ctrl, g, R, hgr, B, hr15, hC, hpc⟩ := h
  have H := R.held
  have hmlt := H.maskLt
  obtain ⟨I, hI⟩ := H.tab.rep.findInsertSlot_isSome (foldHash x)
  set pos := foldHash x &&& g.mask with hposd
  have hpos : pos ≤ g.mask := Nat.and_le_right
  have hgp := H.off_grp G hpos
  let env := oenv c.F c.a st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [2]
  have hwf : env.WFRo := oenv_wf (R.base G) (by simpa using hgp) (.inl (by simp))
  have b0 : env.base 0 = c.F := oenv_base0
  have b1 : env.base 1 = c.a := oenv_base1
  have hT := H.tab.tab
  have eH : ∀ o : Nat, c.hdr + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (120 + o) := fun o ↦ by
    rw [OCtx.hdr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcS : ctrlS.eval env = ctrl := by
    refine (load_eval (v := ctrl.toNat) ?_).trans (ofNat_toNat' _)
    rw [b1]; exact hT.ptr
  have hmS : maskS.eval env = BitVec.ofNat 64 g.mask := by
    refine load_eval ?_
    rw [b1]; exact eH 8 ▸ hT.mask
  have hpS : (Sym.bin .and .W64 (.reg .r15) maskS).eval env = BitVec.ofNat 64 pos := by
    show BinOp.apply .and .W64 (reg st.data .r15) (maskS.eval env) = _
    rw [hr15, hmS]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt _),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpos hmlt)]
  have hmt : Match env slot0S st.data :=
    match_body (rs := [(ctrl + BitVec.ofNat 64 pos, 16)]) (ro := [2]) (sizes := [16])
      (al := [(mkAdd64 (.load 1 120 8) (mkBin .and .W64 (.reg .r15) (.load 1 128 8)), 2, 0)])
      ⟨rfl, trivial⟩ B.rsp B.rdi Φ.al ⟨by
        show (mkAdd64 ctrlS (mkBin .and .W64 (.reg .r15) maskS)).eval env = env.base 2 + BitVec.ofInt 64 0
        rw [eval_mkAdd64, eval_mkBin, oenv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero, hcS]
        exact congrArg (ctrl + ·) hpS, trivial⟩
  -- Either leaf: the cell copied, the search's facts.
  have hleaf : ∀ {ks rv S} {st1 : MachineState}, ks = [.rsi, .r14] →
      (.rax, maskS) ∈ rv → (.rcx, ctrlS) ∈ rv → OkAt env true 8 ks [(.mm0, xL .mm0)] rv copyW S st1.data →
      Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st1.data ∧ Fr c m0 x st1.data ∧
        CellFr c.F 80 (s.fresh x) st1.data ∧ SlotAt c.F c.a ctrl g st1.data ∧
        ∀ {st2 : MachineState}, SlotDone k g st1.data I st2 →
          ∃ σ ctrl g I, Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st2.data ∧
            1 ≤ g.growth ∧ Fr c m0 x st2.data ∧ CellFr c.F 80 (s.fresh x) st2.data ∧
            g.findInsertSlot (foldHash x) = some I ∧ reg st2.data .rax = BitVec.ofNat 64 g.mask ∧
            reg st2.data .rcx = ctrl ∧ reg st2.data .rdx = BitVec.ofNat 64 I ∧
            reg st2.data .r8 = BitVec.ofNat 64 (g.ctrl I).toNat ∧ st2.pc = Host.addrOf (k + 177) := by
    rintro ks rv S st1 rfl h1 h2 O
    obtain ⟨hk, hs⟩ := leaf_mem hwf O.hm O.mem (by decide)
    have R1 := R.frame G Φ.h0 hk hs
    have B1 := B.leaf G O (by simp) (by simp) hs
    have hrax : reg st1.data .rax = BitVec.ofNat 64 g.mask := (O.rv _ h1).trans hmS
    have hrcx : reg st1.data .rcx = ctrl := (O.rv _ h2).trans hcS
    have hr0 : env.regions[0]? = some (c.F, 184) := rfl
    have hld : ∀ {o v}, WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) 8 v →
        ((Sym.load 0 o 8).eval env).toNat = v := fun {o v} h ↦ by
      rw [load_eval (env := env) (b0.symm ▸ h), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h) (by decide))
    have hv : lane64 (st1.data.zmms.get512 .mm0) 0 = lane64 (st.data.zmms.get512 .mm0) 0 :=
      lanes_of_xL (O.vr (.mm0, xL .mm0) (by simp)) 0 (by decide)
    have hC1 : CellFr c.F 80 (s.fresh x) st1.data := by
      refine ⟨?_, ?_, ?_, by rw [hv]; exact hC.count, by rw [hv]; exact hC.state⟩
      · refine word_of_write O.hm hr0 (o := 80) (by decide) (v := .load 0 24 8) (fun i hi ↦ ?_)
          (hld (o := 24) hC.c0) (UInt64.toNat_lt _)
        rw [O.mem, copyW, findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi
      · refine word_of_write O.hm hr0 (o := 88) (by decide) (v := .load 0 32 8) (fun i hi ↦ ?_)
          (hld (o := 32) hC.c1) (UInt64.toNat_lt _)
        rw [O.mem]; exact findWrite_head hi
      · refine word_of_write O.hm hr0 (o := 96) (by decide) (v := .load 0 40 8) (fun i hi ↦ ?_)
          (hld (o := 40) hC.c2) (UInt64.toNat_lt _)
        rw [O.mem, copyW]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi
    refine ⟨R1, B1, hC1, R1.held.slotAt G B1.rsp B1.rdi hrcx hrax, fun {st2} ⟨hpc2, hs2, hrdx, hr8⟩ ↦ ?_⟩
    have k2 : ∀ r ∈ slotKept, reg st2.data r = reg st1.data r := hs2.2.2.2.1
    have hv2 := hs2.2.2.2.2.1 0 (by decide)
    exact ⟨σ, ctrl, g, I, R1.same G Φ.h0 hs2.1, hgr, B1.same hs2 (by simp [slotKept]) (by simp [slotKept]),
      ⟨hs2.1 ▸ hC1.c0, hs2.1 ▸ hC1.c1, hs2.1 ▸ hC1.c2, by rw [hv2]; exact hC1.count,
        by rw [hv2]; exact hC1.state⟩, hI, (k2 _ (by simp [slotKept])).trans hrax,
      (k2 _ (by simp [slotKept])).trans hrcx, hrdx, hr8, hpc2⟩
  have hbits := slot_bits' (F := c.F) (sa := c.a) hT.ctrlBytes hpos
  have hSl : (g.slotFrom (g.mask + 1) pos 0).map g.fixup = some I := hI
  refine walk_exp hp walk_slot0 hwf (by simp [slot0E, AllOf, Stop.RetOk]) hpc hmt
    ⟨fun S hS st1 hm hc hpc1 ↦ ?_, fun S hS st1 hm hc hpc1 ↦ ?_, trivial⟩
  · -- No special byte in the first group.
    have O := OkAt.of hm hS
    have h0 := hc.1
    simp only at h0
    rw [eval_zS, decide_eq_true_eq] at h0
    obtain ⟨-, -, -, hA, hdone⟩ := hleaf rfl (by simp) (by simp) O
    have hfs : g.firstSpecial pos = none := firstSpecial_of_zero (h0 ▸ hbits)
    simp only [HashTable.RawTable.slotFrom, hfs] at hSl
    refine (slot_loop hp hA Φ.al g.mask pos 0 st1 hpc1 (SameOn.refl _) ?_ hpos ?_ hSl).mono fun _ h ↦ hdone h
    · rw [O.rv (.r15, .bin .and .W64 (.reg .r15) maskS) (by simp)]; exact hpS
    · rw [O.rv (.r8, .lit 16) (by simp)]; rfl
  · -- The lowest special byte's bucket.
    have O := OkAt.of hm hS
    have h0 := hc.1
    simp only at h0
    rw [eval_zS, decide_eq_false_iff_not] at h0
    obtain ⟨-, -, -, hA, hdone⟩ := hleaf rfl (by simp) (by simp) O
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec slotMask_lt h0
    have hfs := firstSpecial_of_bits hbits hbit hlow
    simp only [HashTable.RawTable.slotFrom, hfs, Option.map_some, Option.some.injEq] at hSl
    refine (slot_tail hp hA Φ.al Nat.and_le_right (slot_small hA.shape hpos hfs) st1 hpc1 (SameOn.refl _)
      ?_).mono fun _ h ↦ hdone (hSl ▸ h)
    rw [O.rv (.rdx, slotIdx (.bin .and .W64 (.reg .r15) maskS) maskS) (by simp)]
    exact eval_slotIdx hpS hmS hmlt rfl

/-- The new entry's words after the walk that writes them: the bucket at region 3. -/
theorem entry_words {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {b F : BitVec 64}
    {cell : Cell} {x : Nat} (hr3 : env.regions[3]? = some (b, 48)) (b0 : env.base 0 = F) (hx : x < 2 ^ 32)
    (hrsi : (env.regs .rsi).toNat % 2 ^ 32 = x)
    (hmem : S.mem =
    [⟨1, 144, 8, .bin .sub .W64 (.load 1 144 8) (.load 4 8 8)⟩,
     ⟨1, 136, 8, .bin .sub .W64 (.load 1 136 8) lowBit⟩,
     ⟨3, 44, 4, .lit 0⟩, ⟨3, 40, 4, .un .trunc .W32 (.vreg .mm0 0)⟩, ⟨3, 32, 8, .vreg .mm0 0⟩,
     ⟨3, 24, 8, .load 0 96 8⟩, ⟨3, 16, 8, .load 0 88 8⟩, ⟨3, 12, 8, .load 0 84 8⟩,
     ⟨3, 4, 8, .load 0 76 8⟩, ⟨3, 0, 4, cS⟩, ⟨2, 0, 1, .un .trunc .W8 (.reg .r14)⟩])
    (h0 : WordAt env.mem0 (F + BitVec.ofNat 64 80) 8 cell.word.c0.lane.toNat)
    (h1 : WordAt env.mem0 (F + BitVec.ofNat 64 88) 8 cell.word.c1.lane.toNat)
    (h2 : WordAt env.mem0 (F + BitVec.ofNat 64 96) 8 cell.word.c2.lane.toNat)
    (hcnt : (lane64 (env.zmms .mm0) 0).toNat % 2 ^ 32 = cell.count)
    (hst : (lane64 (env.zmms .mm0) 0).toNat / 2 ^ 32 % 256 = stateCode cell.state) :
    WordAt m.dmem b 4 x ∧ CellAt m.dmem (b + 8#64) cell ∧ WordAt m.dmem (b + 40#64) 4 cell.count ∧
      WordAt m.dmem (b + 44#64) 4 0 := by
  have hld : ∀ {o v}, WordAt env.mem0 (F + BitVec.ofNat 64 o) 8 v → ((Sym.load 0 o 8).eval env).toNat = v :=
    fun {o v} h ↦ by
      rw [load_eval (env := env) (b0.symm ▸ h), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h) (by decide))
  have hc32 : cell.count < 2 ^ 32 := hcnt ▸ Nat.mod_lt _ (by decide)
  have hs8 : stateCode cell.state < 256 := hst ▸ Nat.mod_lt _ (by decide)
  -- A byte of the bucket.
  have byte : ∀ i < 48, ∀ v j, findWrite 3 i S.mem = some (v, j) →
      m.dmem.get? (b + BitVec.ofNat 64 i) = some (Sym.byteOf (v.eval env) j) := fun i hi v j h ↦ by
    rw [hm.mem 3 b 48 hr3 i hi]; unfold memByte; rw [h]
  -- The frame's bytes, as loaded.
  have fb : ∀ o i, i < 8 → Sym.byteOf (env.load 0 o 8) i = (env.mem0.get? (F + BitVec.ofNat 64 (o + i))).getD 0 :=
    fun o i hi ↦ by rw [byteOf_load hi le_rfl, b0]
  have e : ∀ a i : Nat, b + BitVec.ofNat 64 a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (a + i) := fun a i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have eF : ∀ a i : Nat, F + BitVec.ofNat 64 a + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (a + i) := fun a i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have key : WordAt m.dmem b 4 x := by
    have := word_of_write hm hr3 (o := 0) (n := 4) (by decide) (v := cS) (x := x) (fun i hi ↦ by
      rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp)]
      repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi) (by
        rw [cS_eval hrsi, BitVec.toNat_ofNat]; omega) hx
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have w0 : WordAt m.dmem (b + 8#64) 8 cell.word.c0.lane.toNat := by
    refine word_move h0 fun i hi ↦ ?_
    rw [eF, show b + 8#64 = b + BitVec.ofNat 64 8 from rfl, e]
    have hb : env.mem0.get? (F + BitVec.ofNat 64 (80 + i)) =
        some ((env.mem0.get? (F + BitVec.ofNat 64 (80 + i))).getD 0) := by
      rw [← eF, h0.byte hi]; rfl
    rw [hb]
    by_cases h4 : i < 4
    · rw [byte (8 + i) (by omega) (.load 0 76 8) (4 + i) (by
        rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp)]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        rw [findWrite_cons, ite_eq_left (by dsimp only; omega)]
        exact congrArg some (Prod.ext rfl (by dsimp only; omega)))]
      show some (Sym.byteOf (env.load 0 76 8) (4 + i)) = _
      rw [fb 76 (4 + i) (by omega), show 76 + (4 + i) = 80 + i by omega]
    · rw [byte (8 + i) (by omega) (.load 0 84 8) (i - 4) (by
        rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega),
          findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega),
          findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_left (by dsimp only; omega)]
        exact congrArg some (Prod.ext rfl (by dsimp only; omega)))]
      show some (Sym.byteOf (env.load 0 84 8) (i - 4)) = _
      rw [fb 84 (i - 4) (by omega), show 84 + (i - 4) = 80 + i by omega]
  have w1 : WordAt m.dmem (b + BitVec.ofNat 64 16) 8 cell.word.c1.lane.toNat :=
    word_of_write hm hr3 (by decide) (v := .load 0 88 8) (fun i hi ↦ by
      rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
        findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega),
        findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi) (hld h1) (UInt64.toNat_lt _)
  have w2 : WordAt m.dmem (b + BitVec.ofNat 64 24) 8 cell.word.c2.lane.toNat :=
    word_of_write hm hr3 (by decide) (v := .load 0 96 8) (fun i hi ↦ by
      rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
        findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega),
        findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi) (hld h2) (UInt64.toNat_lt _)
  -- The fourth word's bytes.
  have w3 : ∀ i < 8, m.dmem.get? (b + BitVec.ofNat 64 (32 + i)) =
      some (UInt8.ofNat ((lane64 (env.zmms .mm0) 0).toNat / 256 ^ i)) := fun i hi ↦ by
    rw [byte (32 + i) (by omega) (.vreg .mm0 0) i (by
      rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
        findWrite_cons, ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi)]
    exact congrArg some (ProverX64V3Clmul.Hints.byteOf_eq' _ _)
  have wc : WordAt m.dmem (b + BitVec.ofNat 64 32) 4 cell.count := by
    refine wordAt_of_digits hc32 fun i hi ↦ ?_
    rw [e, w3 i (by omega)]
    refine congrArg some (UInt8.toNat_inj.1 ?_)
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    revert hcnt
    generalize (lane64 (env.zmms .mm0) 0).toNat = v
    intro hcnt
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow, Nat.div_one] at hcnt ⊢ <;> omega
  have ws : WordAt m.dmem (b + BitVec.ofNat 64 36) 1 (stateCode cell.state) := by
    refine wordAt_of_digits (by simpa using hs8) fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [e, show 36 + 0 = 32 + 4 from rfl, w3 4 (by decide)]
    refine congrArg some (UInt8.toNat_inj.1 ?_)
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    simp only [Nat.reducePow, Nat.div_one] at hst ⊢
    omega
  have e8 : ∀ a : Nat, b + 8#64 + BitVec.ofNat 64 a = b + BitVec.ofNat 64 (8 + a) := fun a ↦ e 8 a
  refine ⟨key, ⟨w0, e8 8 ▸ w1, e8 16 ▸ w2, e8 24 ▸ wc, e8 28 ▸ ws⟩, ?_, ?_⟩
  · refine word_of_write hm hr3 (o := 40) (by decide) (v := .un .trunc .W32 (.vreg .mm0 0)) (fun i hi ↦ ?_)
      ((trunc32_toNat _).trans hcnt) hc32
    rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
      findWrite_cons, ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi
  · refine word_of_write hm hr3 (o := 44) (by decide) (v := .lit 0) (fun i hi ↦ ?_) rfl (by decide)
    rw [hmem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp)]
    exact findWrite_head hi

/-- **The insert's writes run** (`177` to `201`), from the slot found. -/
theorem write_stage (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    {cell : Cell} (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st.data) (hgr : 1 ≤ g.growth)
    (B : Fr c m0 x st.data) (hC : CellFr c.F 80 cell st.data) {I : Nat}
    (hs : g.findInsertSlot (foldHash x) = some I) (hrax : reg st.data .rax = BitVec.ofNat 64 g.mask)
    (hrcx : reg st.data .rcx = ctrl) (hrdx : reg st.data .rdx = BitVec.ofNat 64 I)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 (g.ctrl I).toNat) (hpc : st.pc = Host.addrOf (k + 177)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wrote c ctrl g x cell I st.data.dmem st'.data.dmem ∧
      rspOf st'.data = c.F + 8#64 ∧ st'.data.df = false ∧
      reg st'.data .rax = (0 - BitVec.ofNat 64 (48 * I)) + ctrl ∧ st'.pc = Host.addrOf (k + 201)) st := by
  have G := Φ.G
  have H := R.held
  obtain ⟨hI, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hs
  have hsh := H.tab.rep.shape
  have hm0 : g.mask ≠ 0 := fun h0 ↦ by have := (H.tab.rep.empty h0).2.1; omega
  have hT := OH.mem_tblk (ctrl := ctrl) hm0
  have hTn := (H.blk hT).2.1
  have hoT := H.off_blk G hT
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := HashTable.RawTable.mirrorPos g.mask I with hMd
  have hbyte : Sym.byteOf (UnOp.apply .trunc .W8 (reg st.data .r14)) 0 = HashTable.h2 (foldHash x) := by
    rw [byteOf_trunc8, B.r14]
    have := (HashTable.h2 (foldHash x)).toNat_lt
    rw [show (ProverAsm.Model.Segments.h2 (foldHash x)).toNat = (HashTable.h2 (foldHash x)).toNat from rfl,
      Nat.mod_eq_of_lt this, UInt8.ofNat_toNat]
  -- The slot's byte.
  have hcI := ctrl_off ctrl g.mask I
  have hoI : Off c.F c.a st.data.dmem (ctrl + BitVec.ofNat 64 I) 1 := by
    rw [hcI]; exact hoT.sub G.top G.selfNw (by simp only [tblk]; omega) (by decide)
  let env1 := oenv c.F c.a st.data [(ctrl + BitVec.ofNat 64 I, 1)] []
  have hwf1 : env1.WFRo := oenv_wf (R.base G) (by simpa using hoI) (.inl (by simp))
  have hb1 : env1.base 2 = ctrl + BitVec.ofNat 64 I := oenv_base (r := 0) rfl
  have hr1 : env1.regions[2]? = some (ctrl + BitVec.ofNat 64 I, 1) := rfl
  have hmt1 : Match env1 slotS st.data :=
    match_body (rs := [(ctrl + BitVec.ofNat 64 I, 1)]) (ro := []) (sizes := [1])
      (al := [(mkAdd64 (.reg .rcx) (.reg .rdx), 2, 0)]) ⟨rfl, trivial⟩ B.rsp B.rdi Φ.al ⟨by
        show (mkAdd64 (.reg .rcx) (.reg .rdx)).eval env1 = env1.base 2 + BitVec.ofInt 64 0
        rw [eval_mkAdd64, hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        show reg st.data .rcx + reg st.data .rdx = _
        rw [hrcx, hrdx], trivial⟩
  refine walk_exp hp walk_slot hwf1 (by simp [slotE, AllOf, Stop.RetOk]) hpc hmt1
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf1
  have hg1 : ∀ p, p ≠ ctrl + BitVec.ofNat 64 I → st1.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hpI
    refine hm1.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O.mem, List.mem_singleton] at hw
    subst hw
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at h1 h2
    exact hpI (BitVec.eq_of_toNat_eq (by omega))
  have hgI : st1.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash x)) := by
    have := hm1.mem 2 _ 1 hr1 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O.mem]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st.data .r14)) 0) = _
    rw [hbyte]
  have hdi1 : reg st1.data .rdi = c.a := (O.rdi rfl).trans oenv_base1
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by rw [O.rsp, oenv_base0]; rfl
  have hsk1 : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r8, .r14], reg st1.data r = reg st.data r := O.ks
  have hr91 : reg st1.data .r9 = BitVec.ofNat 64 (M - 16) := by
    rw [O.rv (.r9, _) List.mem_cons_self]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    change (reg st.data .rdx + BitVec.ofNat 64 18446744073709551600) &&& reg st.data .rax = _
    rw [hrdx, hrax]
    exact mirror_eval hsh H.maskLt I
  -- The mirror, the bucket, the pool.
  have hcM := ctrl_off ctrl g.mask M
  have hbI : HashTable.bucketAt ctrl 48 I = _ := bucket_base ctrl hI
  have hoM : Off c.F c.a st1.data.dmem (ctrl + BitVec.ofNat 64 M) 1 := by
    rw [hcM]; exact (hoT.sub G.top G.selfNw (by simp only [tblk]; omega) (by decide)).kept hk1
  have hoB : Off c.F c.a st1.data.dmem (HashTable.bucketAt ctrl 48 I) 48 := (H.off_bucket G hm0 hI).kept hk1
  obtain ⟨hpw0, hpa, hpn, hpX⟩ := Φ.pool
  have hoP : Off c.F c.a st1.data.dmem (addrOf poolLabel) 16 := (Φ.off R hpn (by decide) hpX).kept hk1
  have hPT : Apart (addrOf poolLabel) 16 (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 :=
    H.apart_blk hT hpn (by decide) fun q hq ↦ .inr (hpX q hq)
  let rs2 : List (BitVec 64 × Nat) :=
    [(ctrl + BitVec.ofNat 64 M, 1), (HashTable.bucketAt ctrl 48 I, 48), (addrOf poolLabel, 16)]
  let env2 := oenv c.F c.a st1.data rs2 []
  have aMB : Apart (ctrl + BitVec.ofNat 64 M) 1 (HashTable.bucketAt ctrl 48 I) 48 := by
    rw [hcM, hbI]
    exact apart_offs hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega) (by decide)
      (by decide) (.inr (by omega))
  have aPM : Apart (addrOf poolLabel) 16 (ctrl + BitVec.ofNat 64 M) 1 := by
    rw [hcM]; exact apart_sub hPT hTn (by simp only [tblk]; omega) (by decide)
  have aPB : Apart (addrOf poolLabel) 16 (HashTable.bucketAt ctrl 48 I) 48 := by
    rw [hbI]; exact apart_sub hPT hTn (by simp only [tblk]; omega) (by decide)
  have hwf2 : env2.WFRo := by
    refine oenv_wfA ((R.base G).kept hk1) (fun e he ↦ ?_) ?_
    · simp only [rs2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hoM
      · exact hoB
      · exact hoP
    · simp only [rs2, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact ⟨⟨aMB, apart_symm aPM⟩, apart_symm aPB⟩
  have hb20 : env2.base 0 = c.F := oenv_base0
  have hb21 : env2.base 1 = c.a := oenv_base1
  have hb22 : env2.base 2 = ctrl + BitVec.ofNat 64 M := oenv_base (r := 0) rfl
  have hb23 : env2.base 3 = HashTable.bucketAt ctrl 48 I := oenv_base (r := 1) rfl
  have hb24 : env2.base 4 = addrOf poolLabel := oenv_base (r := 2) rfl
  have hrcx1 : reg st1.data .rcx = ctrl := (hsk1 _ (by simp)).trans hrcx
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 I := (hsk1 _ (by simp)).trans hrdx
  have hso : slotOff.eval env2 = 0 - BitVec.ofNat 64 (48 * I) := eval_slotOff hrdx1
  have hmt2 : Match env2 mirrorS st1.data := by
    have hbd : AllOf (fun p : Sym × Nat => (p.1.eval env2).toNat < p.2) (alignFact 4 16 :: frameAl) :=
      ⟨(bounds_align hb24 hpa).1, frameAl_ok (env := env2) (by rw [hb20]; exact Φ.al)⟩
    have h := match_ofMachine_ro (m := st1.data) (regions := (c.F, 184) :: (c.a, 272) :: rs2)
      (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [frameBytes, 272, 1, 48, 16]) (known := body)
      (labels := [(poolLabel, 4)]) (bounds := alignFact 4 16 :: frameAl)
      (aliases := [(mkAdd64 (.reg .rcx) (.reg .r9), 2, -16), (mkAdd64 (.reg .rcx) slotOff, 3, 48)])
      ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨oenv_rsp hrsp1, oenv_rdi hdi1, trivial⟩ ⟨hb24, trivial⟩ hbd
      ⟨by
        show (mkAdd64 (.reg .rcx) (.reg .r9)).eval env2 = env2.base 2 + BitVec.ofInt 64 (-16)
        rw [eval_mkAdd64, hb22]
        show reg st1.data .rcx + reg st1.data .r9 = _
        rw [hrcx1, hr91, show BitVec.ofInt 64 (-16) = - BitVec.ofNat 64 16 from by decide,
          show BitVec.ofNat 64 M = BitVec.ofNat 64 (M - 16) + BitVec.ofNat 64 16 from by
            rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)]
        ring, by
        show (mkAdd64 (.reg .rcx) slotOff).eval env2 = env2.base 3 + BitVec.ofInt 64 48
        rw [eval_mkAdd64, hb23, hso]
        show reg st1.data .rcx + _ = _
        rw [hrcx1]
        exact bucket_alias ctrl I, trivial⟩
    exact (((h.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
      (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
  refine walk_exp hp walk_mirror hwf2 (by simp [mirrorE, AllOf, Stop.RetOk]) hpc1 hmt2
    ⟨fun S hS st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  have O2 := OkAt.of hm2 hS
  have hr21 : env2.regions[1]? = some (c.a, 272) := rfl
  have hr22 : env2.regions[2]? = some (ctrl + BitVec.ofNat 64 M, 1) := rfl
  have hr23 : env2.regions[3]? = some (HashTable.bucketAt ctrl 48 I, 48) := rfl
  have eh : ∀ o, c.hdr + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (120 + o) := fun o ↦ by
    rw [OCtx.hdr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hg2 : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p → ¬ InRange (HashTable.bucketAt ctrl 48 I) 48 p →
      p ≠ ctrl + BitVec.ofNat 64 M → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p n1 n2 n3
    have n1' : ¬ InRange (c.a + BitVec.ofNat 64 136) 16 p := by rw [← eh 16]; exact n1
    refine hm2.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O2.mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 2
      rw [hr21, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n1' (inRange_add (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    iterate 8
      rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n2 (inRange_of_le (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    · rw [hr22, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      exact n3 (BitVec.eq_of_toNat_eq (by omega))
  -- The control bytes.
  have hvM : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 M) = some (HashTable.h2 (foldHash x)) := by
    have := hm2.mem 2 _ 1 hr22 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O2.mem]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st1.data .r14)) 0) = _
    rw [hsk1 _ (by simp), hbyte]
  have hInr : InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 (48 * (g.mask + 1) + I)) 1
      (ctrl + BitVec.ofNat 64 I) := by
    rw [← hcI]; unfold InRange; rw [BitVec.sub_self]; decide
  have hInT : InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 (ctrl + BitVec.ofNat 64 I) :=
    inRange_part hTn (by simp only [tblk]; omega) hInr
  have hhn : NoWrap c.hdr 32 := OH.hdr_nw G.selfNw
  have hnS : ∀ {p}, c.Stat p → p ≠ ctrl + BitVec.ofNat 64 I := fun h e ↦
    (H.off _ h).2.2 ⟨_, hT, e ▸ hInT⟩
  have hvI : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash x)) := by
    by_cases hIM : ctrl + BitVec.ofNat 64 I = ctrl + BitVec.ofNat 64 M
    · rw [hIM]; exact hvM
    · rw [hg2 _ (fun h ↦ hnS (G.wr (.inr (.inl (inRange_part (o := 16) hhn (by decide) h)))) rfl) (fun h ↦ ?_)
        hIM]
      · exact hgI
      · rw [hbI] at h
        exact not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega)
          (.inr (by omega)) hInr h
  -- Words the slot's byte leaves alone.
  have hw1 : ∀ {b : BitVec 64} {n v : Nat}, (∀ p, InRange b n p → c.Stat p) → WordAt st.data.dmem b n v →
      WordAt st1.data.dmem b n v := fun hX hw ↦ hw.of_agree fun i hi ↦ hg1 _ (hnS (hX _ (inRange_off0 hi)))
  have hhS : ∀ o n, o + n ≤ 32 → ∀ p, InRange (c.hdr + BitVec.ofNat 64 o) n p → c.Stat p := fun o n ho p h ↦
    G.wr (.inr (.inl (inRange_part hhn ho h)))
  have hFS : ∀ o, o + 8 ≤ 184 → ∀ p, InRange (c.F + BitVec.ofNat 64 o) 8 p → c.Stat p := fun o ho p h ↦
    .inl (.inl (OH.frame_stat G (inRange_part G.top ho h)))
  have hgl : (Sym.load 1 136 8).eval env2 = BitVec.ofNat 64 g.growth := by
    refine load_eval ?_
    rw [hb21, ← eh 16]
    exact hw1 (hhS 16 8 (by decide)) H.tab.tab.growth
  have hit : (Sym.load 1 144 8).eval env2 = BitVec.ofNat 64 g.items := by
    refine load_eval ?_
    rw [hb21, ← eh 24]
    exact hw1 (hhS 24 8 (by decide)) H.tab.tab.items
  have hpwd : (Sym.load 4 8 8).eval env2 = BitVec.ofNat 64 18446744073709551615 := by
    refine load_eval ?_
    rw [hb24]
    have hX8 : ∀ p, InRange (addrOf poolLabel + BitVec.ofNat 64 8) 8 p → c.X p := fun p hp ↦
      hpX p (inRange_part hpn (by decide) hp)
    exact hw1 (fun p hp ↦ .inr (hX8 p hp)) (Φ.word R hpw0 hX8)
  have hlow : lowBit.eval env2 = if g.ctrl I = HashTable.ctrlEmpty then 1#64 else 0#64 := by
    refine eval_lowBit (env := env2) ((hsk1 _ (by simp)).trans hr8) ?_
    rcases hsh.ctrlOk I hI with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hnf
  have hglt := H.growthLt
  have hcap : g.items + 1 < 2 ^ 64 := by
    have h1 := H.tab.rep.growth
    have h2 := HashTable.RawTable.capOf_lt g.mask
    have h3 := H.maskLt
    omega
  have hvv : lane64 (env2.zmms .mm0) 0 = lane64 (st.data.zmms.get512 .mm0) 0 :=
    lanes_of_xL (O.vr (.mm0, xL .mm0) (by simp)) 0 (by decide)
  obtain ⟨wk, wce, wi, wd⟩ := entry_words hm2 hr23 hb20 (cell := cell) Φ.xlt
    (show (reg st1.data .rsi).toNat % 2 ^ 32 = x by rw [hsk1 _ (by simp)]; exact B.rsi) O2.mem
    (hw1 (hFS 80 (by decide)) hC.c0) (hw1 (hFS 88 (by decide)) hC.c1) (hw1 (hFS 96 (by decide)) hC.c2)
    (by rw [hvv]; exact hC.count) (by rw [hvv]; exact hC.state)
  refine .done _ ⟨⟨fun p hp' ↦ hm2.kept_ro hwf2 p (hk1 p hp'), fun p h1 h2 h3 h4 ↦
      (hg2 p h1 h2 h4).trans (hg1 p h3), hvI, hvM, ?_, ?_, wk, wce, wi, wd⟩,
    by rw [O2.rsp, hb20]; rfl, hm2.df.trans (hm1.df.trans B.df), ?_, hpc2⟩
  · -- `growth_left`
    rw [show c.hdr + 16#64 = _ from eh 16]
    refine word_of_write hm2 hr21 (by decide) (v := .bin .sub .W64 (.load 1 136 8) lowBit)
      (fun i hi ↦ ?_) ?_ ?_
    · rw [O2.mem, findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hgl, hlow]
      simp only [BinOp.apply, low_W64, ext_W64]
      split
      · rw [show BitVec.ofNat 64 g.growth - 1#64 = BitVec.ofNat 64 (g.growth - 1) from by
          obtain ⟨n, hn⟩ : ∃ n, g.growth = n + 1 := ⟨g.growth - 1, by omega⟩
          rw [hn, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_sub_cancel],
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hglt]
    · show _ < 2 ^ 64
      split <;> omega
  · -- `items`
    rw [show c.hdr + 24#64 = _ from eh 24]
    refine word_of_write hm2 hr21 (by decide)
      (v := .bin .sub .W64 (.load 1 144 8) (.load 4 8 8)) (fun i hi ↦ ?_) ?_ hcap
    · rw [O2.mem]; exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hit, hpwd]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofNat 64 g.items - BitVec.ofNat 64 18446744073709551615 =
        BitVec.ofNat 64 (g.items + 1) from by
          rw [BitVec.ofNat_add, sub_eq_add_neg]; congr 1,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  · rw [O2.rv (.rax, .bin .add .W64 (.reg .rcx) slotOff) (by simp)]
    show BinOp.apply .add .W64 (reg st1.data .rcx) (slotOff.eval env2) = _
    rw [hrcx1, hso]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

/-- **The new entry in the overlay** (`158` to `201`). -/
theorem insert_stage (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    (hx : s.seg.overlay x = none) (h : Fresh k c m0 σ0 ctrl0 g0 s x ab st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ (σ : RtState) (ctrl : BitVec 64) (g : OverG) (I : Nat),
      Run c m0 σ0 ctrl0 g0 (ProverAsm.Model.Segments.setAt s.seg.overlay x (some (ent (s.fresh x)))) ab σ ctrl
        (g.setSlot I x (ent (s.fresh x)) (HashTable.h2 (foldHash x))) st'.data ∧
      I ≤ g.mask ∧ rspOf st'.data = c.F + 8#64 ∧ st'.data.df = false ∧ Sv c.F m0 st'.data.dmem ∧
      CellAt st'.data.dmem (HashTable.bucketAt ctrl 48 I + 8#64) (s.fresh x) ∧
      reg st'.data .rax = (0 - BitVec.ofNat 64 (48 * I)) + ctrl ∧ st'.pc = Host.addrOf (k + 201)) st := by
  have G := Φ.G
  refine (slot_stage hp Φ h).bind fun st1 ⟨σ, ctrl, g, I, R, hgr, B, hC, hs, hrax, hrcx, hrdx, hr8, hpc⟩ ↦ ?_
  refine (write_stage hp Φ R hgr B hC hs hrax hrcx hrdx hr8 hpc).mono
    fun st2 ⟨hw, hrsp, hdf, hrax2, hpc2⟩ ↦ ?_
  have H := R.held
  have hI := (H.tab.rep.findInsertSlot_spec hs).1
  have hm : g.mask ≠ 0 := fun h0 ↦ by have := (H.tab.rep.empty h0).2.1; omega
  have hT := OH.mem_tblk (ctrl := ctrl) hm
  have hTn := (H.blk hT).2.1
  obtain ⟨hstep, hheld⟩ := hw.held H G hx hgr hs
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  -- A fixed byte off the header keeps its value.
  have hkeep : ∀ p, c.Stat p → ¬ InRange c.hdr 32 p → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p hp h1
    have hnT := (H.off p hp).2.2
    have one : ∀ {q p : BitVec 64}, p = q → InRange q 1 p := fun h ↦ by
      subst h; unfold InRange; rw [BitVec.sub_self]; decide
    have hin : ∀ {o n}, o + n ≤ 48 * (g.mask + 1) + g.mask + 1 + 16 →
        InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p → False := fun ho h ↦
      hnT ⟨_, hT, inRange_part hTn (by simp only [tblk]; omega) h⟩
    refine hw.other p (fun h ↦ h1 (inRange_part (o := 16) (OH.hdr_nw G.selfNw) (by decide) h)) (fun h ↦ ?_)
      (fun h ↦ ?_) fun h ↦ ?_
    · rw [bucket_base ctrl hI] at h; exact hin (by omega) h
    · exact hin (n := 1) (by omega) (ctrl_off ctrl g.mask I ▸ one h)
    · exact hin (n := 1) (by omega) (ctrl_off ctrl g.mask _ ▸ one h)
  refine ⟨σ, ctrl, g, I, ⟨R.step.trans Φ.h0.la Φ.h0.live hstep, hheld, ?_, fun h0 ↦ absurd h0 hm⟩, hI, hrsp, hdf,
    ?_, hw.cellAt, hrax2, hpc2⟩
  · refine R.ab.of_agree fun i hi ↦ ?_
    have hp := inRange_off0 (b := c.a + BitVec.ofNat 64 264) hi
    refine hkeep _ (G.wr (.inr (.inr hp))) fun h ↦ ?_
    exact not_both_off (o' := 120) (k' := 32) G.selfNw (by decide) (by decide) (.inr (by decide)) hp h
  · intro q hq
    have hq' : q.1 + 8 ≤ 184 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (B.sv q hq).of_agree fun i hi ↦ ?_
    have hstk := OH.frame_stat G (inRange_part G.top hq' (inRange_off0 (b := c.F + BitVec.ofNat 64 q.1) hi))
    refine hkeep _ (.inl (.inl hstk)) fun h ↦ ?_
    exact not_inRange_of_apart' (OH.stkNw G) G.selfNw G.stkSelf hstk
      (inRange_part (o := 120) (k := 32) G.selfNw (by decide) h)

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
