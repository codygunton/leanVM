module

public import ProverAsm.Witness.X64.BlockLanes.StepsCopy
public import ProverAsm.Witness.X64.BlockLanes.RoundSpec
public import ProverAsm.Witness.X64.BlockLanes.Slot.Round
public import ProverAsm.Model.KeccakGkr.Witness.Rounds
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: a round by its contract

`c460_step`: from a round's start, `BlRoundSpec` takes the machine to the round's end (`c590`), the
state and `u` after the round, the ghosts `40` and `41` the round's quotient and remainder by
`depth`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs bufOf frameWord TableOff)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)
open ProverAsm.Witness.X64.Tramp.Round (not_inRange_apart)
open ProverAsm.Witness.X64.BlockLanes.Slot (RcW SRoundOk slotRound_spec)
open ProverAsm.Model.KeccakGkr.Witness (states image linearB_congr chi_congr iota_congr)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The ghosts after a round: `40` and `41` the round's quotient and remainder by `depth`. -/
def gRound (x : Ctx) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 40 then BitVec.ofNat 64 (rnd g / x.depth) else
    if j = 41 then BitVec.ofNat 64 (rnd g % x.depth) else g j

theorem gRound_of {x : Ctx} {g : Nat → BitVec 64} {j : Nat} (h40 : j ≠ 40) (h41 : j ≠ 41) :
    gRound x g j = g j := by
  simp [gRound, h40, h41]

theorem eval_inc [Kraken.Labels] {env : Env} {j : Nat} :
    (Sym.bin .add .W64 (.var j) (.lit 1)).eval env = env.vars j + 1#64 := by
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A word of a buffer, as `bufOf` reads it. -/
theorem bufOf_eq {d : DataMem} {a : BitVec 64} {f : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (h : BufIs d a 12800 f) : ∀ j < 12800, bufOf d a j = f j := by
  intro j hj
  unfold bufOf
  rw [(h j hj).2, UInt64.ofNat_toNat]

/-- The last round is a segment's start. -/
theorem Ok.last_mod [Kraken.Labels] {x : Ctx} (hx : Ok x) : (24 - x.depth) % x.depth = 0 := by
  obtain ⟨c, hc⟩ := hx.depthDvd
  have := hx.depthPos
  rw [show 24 - x.depth = x.depth * (c - 1) by rw [Nat.mul_sub_one, ← hc]]
  exact Nat.mul_mod_right _ _

/-- The last round's segment is the last one. -/
theorem Ok.last_div [Kraken.Labels] {x : Ctx} (hx : Ok x) : (24 - x.depth) / x.depth + 1 = x.q := by
  obtain ⟨c, hc⟩ := hx.depthDvd
  have := hx.depthPos
  unfold Ctx.q
  rw [show 24 - x.depth = x.depth * (c - 1) by rw [Nat.mul_sub_one, ← hc], hc,
    Nat.mul_div_cancel_left _ this, Nat.mul_div_cancel_left _ this]
  have : 0 < c := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hc; omega
  omega

section
variable [Host] {k : Nat} {x : Ctx}

/-- Fewer than `24` rounds: fewer than `24 / depth` segments. -/
theorem Ok.seg_lt24 (hx : Ok x) {r : Nat} (hr : r < 24) : r / x.depth < x.q :=
  Nat.div_lt_of_lt_mul (by rw [hx.q_mul]; exact hr)

omit [Host] in
theorem c460_wordsN : ∀ w ∈ (c460 false).words, w.off + w.n ≤ sizeAt (c460 false).toCut w.r ∧
    (w.r = 6 → ∀ q ∈ [(0, 8)], w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) ∧ avoids [40, 41] w.v = true := by
  decide

omit [Host] in
theorem c460_wordsS : ∀ w ∈ (c460 true).words, w.off + w.n ≤ sizeAt (c460 true).toCut w.r ∧
    (w.r = 6 → ∀ q ∈ [(0, 8), (88, 112)], w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) ∧
      avoids [40, 41] w.v = true := by
  decide

/-- **A round's end**: from a round's start, a run to directive `590` that leaves the state and `u` after the
round, the registers `BlRoundPost` keeps, and memory changed only in the two, below the frame and in `X`
(the slot, `memcpy`'s stack and the ranges `L` of the frame's region, for a round that stores `u`). -/
theorem Ok.roundEnd (hx : Ok x) {t : Bool} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c460 t) (P460 x) g st (rtRel x.σ0.own))
    (hpc : st'.pc = Host.addrOf (k + 590)) (hrsp' : rspOf st'.data = x.fr)
    (hregs : ∀ r ∈ [Reg64.rbp, .rbx, .r13, .r15], reg st'.data r = reg st.data r)
    (hr14' : reg st'.data .r14 = g 39) (hr12' : reg st'.data .r12 = g 39 + 1#64)
    (hdf' : st'.data.df = false)
    (hbu : BufIs st'.data.dmem (g 24) 12800 (ProverAsm.Model.KeccakGkr.Witness.linearB
      (bufOf st.data.dmem (g 23)) (bufOf st.data.dmem (g 24))))
    (hbs : BufIs st'.data.dmem (g 23) 12800 (ProverAsm.Model.KeccakGkr.Witness.iota (g 39).toNat
      (ProverAsm.Model.KeccakGkr.Witness.chi (ProverAsm.Model.KeccakGkr.Witness.linearB
        (bufOf st.data.dmem (g 23)) (bufOf st.data.dmem (g 24))) (bufOf st.data.dmem (g 23)))))
    {X : BitVec 64 → Prop} {L : List (Nat × Nat)} (hL : ∀ q ∈ (0, 8) :: L, q.1 < q.2 ∧ q.2 ≤ 1256)
    (hX : ∀ p, X p → x.InSlot p ∨ InRange (x.fr - BitVec.ofNat 64 (x.S' + 8)) (x.S' + 8) p ∨
      ∃ q ∈ L, InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p)
    (hso : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (g 23) 102400 p ∨
      InRange (g 24) 102400 p ∨ InRange (x.fr - BitVec.ofNat 64 blRoundStack) blRoundStack p ∨ X p))
    (hkept : Kept st.data.dmem st'.data.dmem)
    (hchk : ∀ w ∈ (c460 t).words, w.off + w.n ≤ sizeAt (c460 t).toCut w.r ∧
      (w.r = 6 → ∀ q ∈ (0, 8) :: L, w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) ∧ avoids [40, 41] w.v = true)
    (hsd' : SlotDone x (rnd g + 1) st'.data.dmem) :
    ∃ g', At2 k x.m0 48 x.Out (Hs x) (c590 t) (P590 x) g' st' (rtRel x.σ0.own) ∧
      (∀ j < 39, g' j = g j) ∧ rnd g' = rnd g := by
  obtain ⟨hpb, hr1, hrl, hstu, hseg, -, hsg⟩ := hA.p
  obtain ⟨hbuf, h23, h24, h27, hrt⟩ := hpb
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have hR : blRoundStack ≤ x.S' + 8 := by
    have := hx.linStack; unfold blRoundStack; omega
  have hl24 := (last_le x).1
  obtain ⟨hstM, hstW, huM, huW, hbM, hbW, hsu, hub, hsb⟩ := Ok.liveFacts hx hrt
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have stB := fun i (hi : i < stateBytes) ↦ hx.liveByte hrt st_mem hi
  have uB := fun i (hi : i < stateBytes) ↦ hx.liveByte hrt u_mem hi
  have hblk : ∀ p, InRange (g 23) stateBytes p ∨ InRange (g 24) stateBytes p →
      (x.σ0.own p ∨ Unm x.m0 p) ∧ ¬ scratchRet x.m0 x.S p := by
    rintro p (h | h)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h; exact stB j hj
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h; exact uB j hj
  have h6 : ∀ {c : Cut2}, c.rs = rs → c.dirty = [(0, 0, 48), (6, 0, 1256)] → ∀ {d : MachineData} {q},
      q ∈ (0, 8) :: L → ∀ {p}, InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p →
      InLim (c.envAt k g d) c.dirty p := fun hrs hd _ _ hq _ h ↦
    inFrameLim hx hrs (by rw [hd]; decide) h21 (hL _ hq).1 (hL _ hq).2 h
  -- what `X` holds is the slot's or on the stack
  have hXs : ∀ p, X p → x.InSlot p ∨ scratchRet x.m0 x.S p := fun p h ↦ by
    rcases hX p h with h | h | ⟨q, hq, h⟩
    · exact .inl h
    · exact .inr (hx.belowS (Nat.le_refl _) h)
    · exact .inr (hx.dirtyStack (k := k) (c := c460 t) (d := st.data) rfl (fun _ h ↦ h) hB
        (h6 rfl rfl (List.mem_cons_of_mem _ hq) h))
  let W : BitVec 64 → Prop := fun p ↦ InRange (g 23) 102400 p ∨ InRange (g 24) 102400 p ∨
    InRange (x.fr - BitVec.ofNat 64 blRoundStack) blRoundStack p ∨ X p
  have hbelow : ∀ p, InRange (x.fr - BitVec.ofNat 64 blRoundStack) blRoundStack p →
      scratchRet x.m0 x.S p := fun p h ↦ hx.belowS hR h
  have hWsub : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ x.InSlot p ∨
      ∃ q ∈ (0, 8) :: L, InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p := by
    have hb : ∀ {n}, n ≤ x.S' + 8 → ∀ {p}, InRange (x.fr - BitVec.ofNat 64 n) n p →
        x.Out p ∨ Unm x.m0 p ∨ x.InSlot p ∨
          ∃ q ∈ (0, 8) :: L, InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p := fun hn _ h ↦ by
      rcases hx.belowSplit hn h with h' | h'
      · exact .inl (.inl h')
      · rw [h21]; exact .inr (.inr (.inr ⟨_, List.mem_cons_self, h'⟩))
    rintro p (h | h | h | h)
    · exact (hblk p (.inl h)).1.elim (fun h ↦ .inl (.inr h)) fun h ↦ .inr (.inl h)
    · exact (hblk p (.inr h)).1.elim (fun h ↦ .inl (.inr h)) fun h ↦ .inr (.inl h)
    · exact hb hR h
    · rcases hX p h with h | h | ⟨q, hq, h⟩
      · exact .inr (.inr (.inl h))
      · exact hb (Nat.le_refl _) h
      · exact .inr (.inr (.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩))
  -- the ghosts after the round
  let g' := gRound x g
  have hgj : ∀ j, j ≠ 40 → j ≠ 41 → g' j = g j := fun j h1 h2 ↦ gRound_of h1 h2
  have he : ∀ j < 39, g' j = g j := fun j hj ↦ hgj j (by omega) (by omega)
  have hrs40 : ∀ q ∈ rs, q.1 ≠ 40 ∧ q.1 ≠ 41 := by decide
  have hr' : rnd g' = rnd g := by unfold rnd; rw [hgj 39 (by decide) (by decide)]
  have hreg : (c590 t).regions g' = (c460 t).regions g :=
    regions_same rfl fun q hq ↦ hgj _ (hrs40 q hq).1 (hrs40 q hq).2
  have hav : ∀ v : Sym, avoids [40, 41] v = true →
      v.eval ((c590 t).envAt k g' st'.data) = v.eval ((c460 t).envAt k g st.data) :=
    eval_avoids2 hreg fun j hj ↦ hgj j (fun h ↦ hj (by simp [h])) (fun h ↦ hj (by simp [h]))
  have hbase : ∀ r, ((c590 t).envAt k g' st'.data).base r = ((c460 t).envAt k g st.data).base r :=
    fun r ↦ by
      show ((((c590 t).regions g')[r]?).map (·.1)).getD 0 = ((((c460 t).regions g)[r]?).map (·.1)).getD 0
      rw [hreg]
  -- the state and `u` after the round
  obtain ⟨n, hn⟩ : ∃ n, rnd g = n + 1 := ⟨rnd g - 1, by omega⟩
  have hS := bufOf_eq hstu.1
  have hu' : ∀ j < 12800, ProverAsm.Model.KeccakGkr.Witness.linearB (bufOf st.data.dmem (g 23))
      (bufOf st.data.dmem (g 24)) j = (states #[] (n + 1)).2 j := fun j hj ↦ by
    rw [hn] at hS
    simp only [Nat.add_sub_cancel] at hS
    exact linearB_congr (fun i hi ↦ hS i hi) _ _ hj
  have hstu' : StU g (rnd g) st'.data.dmem := by
    rw [hn]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := hbs j hj
      rw [show (g 39).toNat = n + 1 from hn,
        iota_congr (fun i hi ↦ chi_congr hu' _ ((states #[] n).1) hi) _ hj] at this
      exact this
    · rw [← hu' j hj]; exact hbu j hj
  refine ⟨g', ?_, he, hr'⟩
  refine At2.ofPieceG (B := c590 t) (g' := g') (H' := Hs x) (P' := P590 x) (W := W) hA hpc rfl rfl
    rfl (fun q hq ↦ hgj _ (hrs40 q hq).1 (hrs40 q hq).2) (fun j hj ↦ hgj j (by omega) (by omega))
    (fun q hq ↦ hq) (fun _ h ↦ h) hkept hso (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, hav w.v (hchk w hw).2.2,
      hx.wordsMiss hA rfl rfl (show 6 ∉ [2, 3, 4, 5] by decide) hB hL hWsub (hchk w hw).1
        (hchk w hw).2.1⟩)
    (fun p hp ↦ labs_lookup p hp) (fun q hq ↦ by cases hq)
    (frameAlign_ok hx rfl rfl (by rw [hgj 21 (by decide) (by decide), h21])) rfl ?_
  · -- the round's writes
    rcases hWsub a ha with h | h | h | ⟨q, hq, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · refine .inl (inFrameLim hx rfl (show _ ∈ [(0, 0, 48), (6, 0, 1256)] by decide)
        (by rw [hgj 21 (by decide) (by decide), h21]) (hL _ hq).1 (hL _ hq).2 ?_)
      rw [hgj 21 (by decide) (by decide)]; exact h
  · -- the registers
    simp only [c590, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st'.data = ((c590 t).envAt k g' st'.data).base 6 + BitVec.ofInt 64 8
      rw [hbase, hrsp', ← hrsp]
      exact hA.m.regs .rsp _ rfl
    · show reg st'.data .rbp = ((c590 t).envAt k g' st'.data).base 0 + BitVec.ofInt 64 40
      rw [hbase, hregs .rbp (by simp)]
      exact hA.m.regs .rbp _ rfl
    · exact (hregs .rbx (by simp)).trans ((hA.m.regs .rbx _ rfl).trans (hav _ rfl).symm)
    · show reg st'.data .r12 = _
      rw [hr12', eval_inc]
      show g 39 + 1#64 = g' 39 + 1#64
      rw [hgj 39 (by decide) (by decide)]
    · exact (hregs .r13 (by simp)).trans ((hA.m.regs .r13 _ rfl).trans (hav _ rfl).symm)
    · show reg st'.data .r14 = g' 39
      rw [hr14', hgj 39 (by decide) (by decide)]
    · exact (hregs .r15 (by simp)).trans ((hA.m.regs .r15 _ rfl).trans (hav _ rfl).symm)
  · -- the facts
    have hrt' : Live x g st'.data.dmem :=
      hrt.keepBs hkept hso fun p hp ↦ by
        rcases hp with h | h | h | h
        · exact .inr ⟨(g 23, stateBytes), st_mem, h⟩
        · exact .inr ⟨(g 24, stateBytes), u_mem, h⟩
        · exact .inl (hx.stackOff (hbelow p h))
        · exact .inl ((hXs p h).elim (fun h ↦ (hx.slotOff h).2.1) hx.stackOff)
    have hseg' : SegDone x (g 22) ((rnd g - 1) / x.depth + 1) st'.data.dmem :=
      hseg.keep hso fun mm hmm l hl w hw z hz i hi ↦ by
        have hmq : mm < x.q := by
          have := hx.seg_lt24 (r := rnd g - 1) (by omega)
          omega
        obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) hmq hl hw hz hi
        rw [e]
        have ha := hx.blockApart hrt buf_mem (Tramp.Run.inRange_add ho)
        rintro (h | h | h | h)
        · exact not_inRange_apart hsb hstW hbW ho h
        · exact not_inRange_apart hub huW hbW ho h
        · exact ha.2 (hbelow _ h)
        · exact (hXs _ h).elim ha.1 ha.2
    refine ⟨⟨PB.congr he ⟨⟨⟨hB, hbuf.1.2.1, hdf'⟩, hbuf.2⟩, h23, h24, h27, hrt'⟩,
      by rw [hr']; exact hr1, by rw [hr']; exact hrl, ?_, ?_, by rw [hr']; exact hsd', ?_⟩, ?_, ?_⟩
    · rw [hr']; exact StU.congr he hstu'
    · rw [hr', he 22 (by omega)]; exact hseg'
    · unfold SlotG
      rw [hr', hgj 42 (by decide) (by decide), hgj 43 (by decide) (by decide),
        hgj 44 (by decide) (by decide), hgj 45 (by decide) (by decide), he 24 (by omega)]
      exact hsg
    · rw [hr']; simp [g', gRound]
    · rw [hr']; simp [g', gRound]

/-- **At a round's start**: what `linear` and the rest of the round need, with or without a slot. -/
theorem Ok.roundIn (hx : Ok x) {t : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c460 t) (P460 x) g st (rtRel x.σ0.own)) :
    BRoundIn st.data (g 23) (g 24) := by
  obtain ⟨⟨hbuf, -, -, -, hrt⟩, -⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have hfr := hx.fr_toNat
  have hfnw := hx.frNoWrap
  have hR : blRoundStack ≤ x.S' + 8 := by
    have := hx.linStack; unfold blRoundStack; omega
  obtain ⟨hstM, hstW, huM, huW, -, -, hsu, -, -⟩ := Ok.liveFacts hx hrt
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have fab : ∀ p, BlFrameAndBelow st.data blRoundStack p → scratchRet x.m0 x.S p := fun p h ↦ by
    simp only [BlFrameAndBelow, blFrameBytes, hrsp] at h
    exact hx.fabS hR h
  have hW : ∀ p, (InRange (g 23) 102400 p ∨ InRange (g 24) 102400 p ∨
      BlFrameAndBelow st.data blRoundStack p) → scratchRet x.m0 x.S p ∨ x.σ0.own p ∨ Unm x.m0 p := by
    rintro p (h | h | h)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact .inr (hx.liveByte hrt st_mem hj).1
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact .inr (hx.liveByte hrt u_mem hj).1
    · exact .inl (fab p h)
  refine ⟨⟨by rw [hrsp]; exact hfr.1, by rw [hrsp]; exact fun i hi ↦ hx.stackAt hA (hx.frS hi),
      by rw [hrsp]; unfold NoWrap blFrameBytes; omega⟩, by rw [hrsp]; omega, fun i hi ↦ ?_, ?_,
    hA.m.regs .r13 (.var 23) rfl, hstM, hstW, huM, huW, hsu.symm,
    fun p h ↦ ⟨fun h' ↦ (hx.blockApart hrt st_mem h').2 (fab p h),
      fun h' ↦ (hx.blockApart hrt u_mem h').2 (fab p h)⟩,
    fun t ht ↦ hx.tableOff hA rfl (fun _ h ↦ h) hB
      (List.mem_append_left _ (List.mem_append_right _ ht)) hW, hbuf.1.2.2⟩
  · rw [hrsp]
    exact hx.stackAt hA (hx.fabS hR (Tramp.Run.inRange_add (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))))
  · rw [frameWord_of hA rfl hrsp h21 (o := 16) (v := .var 24) (List.mem_append_right _ (by
      unfold w460 w429 w62; simp))]
    show BitVec.ofNat 64 (g 24).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A round without a slot**, by its contract (`BlRoundSpec`). -/
theorem c460_stepN (hx : Ok x) (hspec : BlRoundSpec k) (ht : x.tag = false) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hs x) (c460 false) (P460 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c590 false) (P590 x) g' st' (rtRel x.σ0.own) ∧
        (∀ j < 39, g' j = g j) ∧ rnd g' = rnd g) st := by
  obtain ⟨hF, hBle, hBm, h16, h13, hstM, hstW, huM, huW, hap, hFB, hlt, hdf⟩ := hx.roundIn hA
  obtain ⟨⟨hbuf, -, -, -, hrt⟩, hr1, hrl, -⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have hl24 := (last_le x).1
  have hR : blRoundStack ≤ x.S' + 8 := by
    have := hx.linStack; unfold blRoundStack; omega
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have hr12 : reg st.data .r12 = g 39 := hA.m.regs .r12 (.var 39) rfl
  have hr15 : reg st.data .r15 = g 24 + 32#64 := (hA.m.regs .r15 _ rfl).trans (by
    show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 32) = g 24 + 32#64
    simp only [BinOp.apply, low_W64, ext_W64])
  have hst0 : blPtr st.data 8 = g 23 := by
    unfold blPtr
    rw [frameWord_of hA rfl hrsp h21 (o := 8) (v := .var 23) (by decide)]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
  have hu0 : blPtr st.data 16 = g 24 := h16
  have fw64 : frameWord st.data 64 = 0 :=
    frameWord_of hA rfl hrsp h21 (o := 64) (v := .lit 0) (by decide)
  have fw120 : frameWord st.data 120 = (g 23 + 32#64).toNat := by
    rw [frameWord_of hA rfl hrsp h21 (o := 120) (v := .bin .add .W64 (.lit 32) (.var 23))
      (by decide)]
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 23)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_comm]
  have hpre : BlRoundPre st.data := by
    simp only [BlRoundPre, hst0, hu0, hr12, h13, hr15, fw64, fw120]
    refine ⟨hF, hBle, hBm, hr1, by unfold rnd at hrl; omega, trivial, trivial, trivial, trivial, hstM,
      hstW, huM, huW, hap, hFB, hlt,
      hx.tableOff hA rfl (fun _ h ↦ h) hB (List.mem_append_right _ (List.mem_singleton_self _)) ?_, hdf⟩
    rintro p (h | h | h)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact .inr (hx.liveByte hrt st_mem hj).1
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact .inr (hx.liveByte hrt u_mem hj).1
    · simp only [BlFrameAndBelow, blFrameBytes, hrsp] at h
      exact .inl (hx.fabS hR h)
  have hst : st = ⟨st.data, Host.addrOf (k + 460)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (hspec st.data hpre).mono fun st' ⟨hpc, hpost⟩ ↦ ?_
  simp only [BlRoundPost, hst0, hu0, hrsp, hr12, stateBytes] at hpost
  obtain ⟨hrsp', hrbp', hrbx', hr13', hr15', hr14', hr12', hdf', hbu, hbs, hso, hkept⟩ := hpost
  refine hx.roundEnd hA hpc hrsp' (fun r hr ↦ ?_) hr14' hr12' hdf' hbu hbs (X := fun _ ↦ False) (L := [])
    (by decide) (fun _ h ↦ h.elim) (hso.mono fun p h ↦ h.imp_right (Or.imp_right .inl)) hkept
    c460_wordsN fun b hb ↦ by simp [Ctx.tag, hb] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hrbp'
  · exact hrbx'
  · exact hr13'
  · exact hr15'

/-- **A round's start with a slot**: `slotRound_spec`'s precondition. -/
theorem Ok.sroundOk (hx : Ok x) {b : BitVec 64} (hb : x.sl = some b) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hs x) (c460 true) (P460 x) g st (rtRel x.σ0.own)) :
    SRoundOk x.S' st.data (g 23) (g 24) x.base (x.D (rnd g)) 12800 (rnd g) := by
  obtain ⟨⟨hbuf, -, -, -, hrt⟩, hr1, hrl, -, -, -, h42, h43, -, -⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have hl24 := (last_le x).1
  have hfr := hx.fr_toNat
  have hR : blRoundStack ≤ x.S' + 8 := by
    have := hx.linStack; unfold blRoundStack; omega
  obtain ⟨hbn, hDn, hDin⟩ := hx.slotRound hb (r := rnd g) (by omega)
  obtain ⟨-, -, -, hstr, -⟩ := hx.slotSome hb
  have hgh := hx.slotGhosts (t := true) hA rfl (fun _ h ↦ h) hB
    fun w hw ↦ List.mem_append_left _ (List.mem_append_right _ hw)
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have bv : ∀ v : BitVec 64, BitVec.ofNat 64 v.toNat = v := fun v ↦
    (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
  have wd : ∀ {o : Nat} {v : Sym} {n : Nat}, fw o v ∈ (c460 true).words →
      (v.eval ((c460 true).envAt k g st.data)).toNat = n →
      WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 o) 8 n := fun hw e ↦ by
    rw [hrsp, ← e]; exact frameWordAt hA rfl h21 hw
  have ap : ∀ {a : BitVec 64}, (∀ j < 102400, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 j)) →
      Apart (rspOf st.data - BitVec.ofNat 64 (x.S' + 8)) (x.S' + 1256) a 102400 := fun h ↦ by
    rw [hrsp]
    exact apart_of_ne (by omega) (by decide) fun i hi j hj e ↦ h j hj (e ▸ hx.belowFr hi)
  have stA := fun j (hj : j < 102400) ↦ hx.blockApart hrt st_mem (Tramp.Run.inRange_add (a := g 23) hj)
  have uA := fun j (hj : j < 102400) ↦ hx.blockApart hrt u_mem (Tramp.Run.inRange_add (a := g 24) hj)
  exact {
    inp := hx.roundIn hA
    r12 := by rw [show reg st.data .r12 = g 39 from hA.m.regs .r12 (.var 39) rfl]; rfl
    r1 := hr1
    r24 := by omega
    f0 := by
      rw [frameWord_of hA rfl hrsp h21 (o := 0) (v := .var 4) (by decide)]
      exact (bv _).trans (hA.m.regs .rbx (.var 4) rfl).symm
    f8 := by
      rw [frameWord_of hA rfl hrsp h21 (o := 8) (v := .var 23) (by decide)]
      exact bv _
    f64 := frameWord_of hA rfl hrsp h21 (o := 64) (v := .lit 1) (by decide)
    f120 := by
      rw [frameWord_of hA rfl hrsp h21 (o := 120) (v := .bin .add .W64 (.lit 32) (.var 23))
        (by decide), bv]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 23) = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_comm]
    r15 := (hA.m.regs .r15 _ rfl).trans (by
      show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 32) = g 24 + 32#64
      simp only [BinOp.apply, low_W64, ext_W64])
    big := hR
    stack := by rw [hrsp]; omega
    below := by rw [hrsp]; exact fun i hi ↦ hx.stackAt hA (hx.belowFr hi)
    f16w := wd (o := 16) (v := .var 24) (by decide) rfl
    f32w := wd (o := 32) (v := .var 28) (by decide) (congrArg _ hgh.1)
    f48w := wd (o := 48) (v := .var 29) (by decide) (by
      show (g 29).toNat = _
      rw [hgh.2, hstr]; rfl)
    f128w := wd (o := 128) (v := .var 42) (by decide) (by
      show (g 42).toNat = _
      rw [h42, BitVec.add_comm])
    f160w := wd (o := 160) (v := .var 43) (by decide) (congrArg _ h43)
    hD := by unfold Ctx.D; rw [hstr]
    dstM := fun i hi ↦ hx.slotIn hA (hDin i hi)
    dstNW := by unfold NoWrap; omega
    frameD := ap fun j hj ↦ (hx.slotOff (hDin j hj)).1
    frameU := ap fun j hj ↦ (uA j hj).2
    frameS := ap fun j hj ↦ (stA j hj).2
    dU := apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ (uA j hj).1 (e ▸ hDin i hi)
    dS := apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ (stA j hj).1 (e ▸ hDin i hi)
    got := by
      rw [hrsp]
      refine hx.gotMemcpy hrsp hrt fun a ha ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨show 0 < 1248 by decide, fun j hj ↦ .inl (hx.frS hj)⟩
      · exact ⟨show 0 < 102400 by decide, fun j hj ↦ .inr (.inl (hDin j hj))⟩
      · exact ⟨show 0 < 102400 by decide, fun j hj ↦ .inr (.inr ⟨_, st_mem, Tramp.Run.inRange_add hj⟩)⟩
      · exact ⟨show 0 < 102400 by decide, fun j hj ↦ .inr (.inr ⟨_, u_mem, Tramp.Run.inRange_add hj⟩)⟩
    rc := by
      refine hx.tableOffS hA rfl (fun _ h ↦ h) hB (List.mem_append_right _ (List.mem_singleton_self _)) ?_
      have blk : ∀ {c : BitVec 64}, (c, stateBytes) ∈
          [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] → ∀ {p}, InRange c stateBytes p →
          scratchRet x.m0 x.S p ∨ x.σ0.own p ∨ Unm x.m0 p ∨ x.InSlot p := fun hc p h ↦ by
        obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
        exact .inr ((hx.liveByte hrt hc hj).1.imp_right .inl)
      rw [hrsp]
      rintro p ((h | h | h) | (h | h | h))
      · exact blk st_mem h
      · exact blk u_mem h
      · exact .inl (hx.belowS hR h)
      · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
        exact .inr (.inr (.inr (hDin j hj)))
      · exact .inl (hx.belowS (Nat.le_refl _) h)
      · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
        rw [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact .inl (hx.frS (by omega)) }

/-- **A round with a slot** by `slotRound_spec`: round `r`'s `u` is the model's image. -/
theorem c460_stepS (hp : Placed code k) (hx : Ok x) (hlin : ProverAsm.Statement.Keccak.LinearSpec)
    (hcpy : MemcpySpec x.rt x.S') {b : BitVec 64} (hb : x.sl = some b) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c460 true) (P460 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c590 true) (P590 x) g' st' (rtRel x.σ0.own) ∧
        (∀ j < 39, g' j = g j) ∧ rnd g' = rnd g) st := by
  have hs := hx.sroundOk hb hA
  obtain ⟨⟨hbuf, -, -, -, hrt⟩, hr1, hrl, hstu, -, hsd, -⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have hl24 := (last_le x).1
  have hfnw := hx.frNoWrap
  obtain ⟨hbn, hDn, hDin⟩ := hx.slotRound hb (r := rnd g) (by omega)
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have hr12 : reg st.data .r12 = g 39 := hA.m.regs .r12 (.var 39) rfl
  have hst : st = ⟨st.data, Host.addrOf (k + 460)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  have hdat : x.rt.DataOk (Slot.SRoundW x.S' (g 23) (g 24) (rspOf st.data) (x.D (rnd g))) st.data.dmem := hx.dataOk hrt fun p hp ↦ by
    have hR : blRoundStack ≤ x.S' + 8 := hs.big
    rw [hrsp] at hp
    rcases hp with (hw | hw | hw) | (hw | hw | hw)
    · exact .inr (.inr ⟨_, st_mem, hw⟩)
    · exact .inr (.inr ⟨_, u_mem, hw⟩)
    · exact .inr (.inl (hx.belowS hR hw))
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hw
      exact .inl (hDin j hj)
    · exact .inr (.inl (hx.belowS (Nat.le_refl _) hw))
    · obtain ⟨o, ho', rfl⟩ := Tramp.eq_add_of_inRange hw
      rw [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inr (.inl (hx.frS (by omega)))
  refine (slotRound_spec hp hlin hcpy hs hdat).mono fun st' ⟨hpc, h⟩ ↦ ?_
  have h80 : x.fr + 80#64 = g 21 + BitVec.ofNat 64 88 := by
    rw [h21, show (88 : Nat) = 8 + 80 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have hsame := h.same
  rw [hrsp] at hsame
  refine hx.roundEnd hA hpc (h.rsp.trans hrsp) h.regs (h.r14.trans hr12) (by rw [h.r12, hr12]) h.df h.hu
    (by have := h.hst; rwa [hr12] at this) (X := RcW x.S' x.fr (x.D (rnd g))) (L := [(88, 112)]) (by decide)
    (fun p hp ↦ ?_) (hsame.mono fun p hp ↦ ?_) h.kept c460_wordsS fun b' hb' r hr j hj ↦ ?_
  · rcases hp with hp | hp | hp
    · obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hp
      exact .inl (hDin i hi)
    · exact .inr (.inl hp)
    · rw [h80] at hp; exact .inr (.inr ⟨_, List.mem_singleton_self _, hp⟩)
  · rcases hp with (hp | hp | hp) | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr hp))
  · obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    rcases Nat.lt_or_ge r (rnd g) with hlt | hge
    · -- an earlier round: its words are not this round's
      refine (hsd b hb r hlt j hj).of_sameOutside hsame fun i hi _ hw ↦ ?_
      have e : (b + BitVec.ofNat 64 (8 * (r * 12800 + j)) + BitVec.ofNat 64 i).toNat =
          b.toNat + (8 * (r * 12800 + j) + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      have hin : x.InSlot (b + BitVec.ofNat 64 (8 * (r * 12800 + j)) + BitVec.ofNat 64 i) :=
        ⟨b, hb, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Tramp.Run.inRange_add (by omega)⟩
      have ho := hx.slotOff hin
      have no : ∀ {c : BitVec 64}, (c, stateBytes) ∈
          [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] →
          ¬ InRange c stateBytes (b + BitVec.ofNat 64 (8 * (r * 12800 + j)) + BitVec.ofNat 64 i) :=
        fun hc h ↦ (hx.blockApart hrt hc h).1 hin
      have hR : blRoundStack ≤ x.S' + 8 := hs.big
      rcases hw with (hw | hw | hw) | (hw | hw | hw)
      · exact no st_mem hw
      · exact no u_mem hw
      · exact ho.1 (hx.belowS hR hw)
      · rw [inRange_iff (by omega), e, hDn] at hw; omega
      · exact ho.1 (hx.belowS (Nat.le_refl _) hw)
      · obtain ⟨o, ho', e'⟩ := Tramp.eq_add_of_inRange hw
        rw [e', show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add] at ho
        exact ho.1 (hx.frS (by omega))
    · -- this round
      obtain rfl : r = rnd g := by omega
      have hw := h.slot j hj
      rw [(hx.slotSome hb).2.2.2.2, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 102400 * rnd g + 8 * j = 8 * (rnd g * 12800 + j) by omega] at hw
      have hi : image #[] (rnd g) j = ProverAsm.Model.KeccakGkr.Witness.linearB
          (bufOf st.data.dmem (g 23)) (bufOf st.data.dmem (g 24)) j := by
        obtain ⟨n, hn⟩ : ∃ n, rnd g = n + 1 := ⟨rnd g - 1, by omega⟩
        have hS := bufOf_eq hstu.1
        rw [hn] at hS ⊢
        simp only [Nat.add_sub_cancel] at hS
        unfold image
        rw [ite_eq_right (Nat.succ_ne_zero n)]
        exact (linearB_congr (fun i hi ↦ hS i hi) _ _ hj).symm
      rw [hi]
      exact hw

/-- **A round**: the state and `u` after it, the slot's round stored if there is a slot. -/
theorem c460_step (hp : Placed code k) (hx : Ok x) (hlin : ProverAsm.Statement.Keccak.LinearSpec)
    (hcpy : x.tag = true → MemcpySpec x.rt x.S') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c460 x.tag) (P460 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c590 x.tag) (P590 x) g' st' (rtRel x.σ0.own) ∧
        (∀ j < 39, g' j = g j) ∧ rnd g' = rnd g) st := by
  cases ht : x.tag with
  | false =>
    rw [ht] at hA
    exact c460_stepN hx (blRound_spec hp hlin) ht hA
  | true =>
    rw [ht] at hA
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
    exact c460_stepS hp hx hlin (hcpy ht) hb hA

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
