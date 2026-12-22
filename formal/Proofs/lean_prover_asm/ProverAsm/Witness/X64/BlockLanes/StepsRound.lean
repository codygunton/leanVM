module

public import ProverAsm.Witness.X64.BlockLanes.StepsFirst
public import ProverAsm.Model.KeccakGkr.Witness.Rounds
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: a round by its contract

`c460_step`: from a round's start, `BlRoundSpec` takes the machine to the round's end (`c590`), the
state and `u` after the round, the ghosts `40` and `41` the round's quotient and remainder by
`depth`; or to a stop entry.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs bufOf frameWord TableOff)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)
open ProverAsm.Witness.X64.Tramp.Round (not_inRange_apart)
open ProverAsm.Model.KeccakGkr.Witness (states linearB_congr chi_congr iota_congr)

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

/-- **The frame and the `n ≤ S' + 8` bytes below it** are on the stack. -/
theorem Ok.fabS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) (n + 1248) p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  have e : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  have hnw : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1248) ≤ 2 ^ 64 := by
    rw [e]; simp only [Ctx.rsp0] at *; omega
  rw [inRange_iff hnw, e] at h
  apply hx.stackOf <;> simp only [Ctx.rsp0] at * <;> omega

/-- **The `n ≤ S' + 8` bytes below the frame** are on the stack. -/
theorem Ok.belowS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have e1 : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hnw := hx.frNoWrap
  have hb0 : (x.fr - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by rw [e1]; clear h; omega
  have h' := (inRange_iff hb0).mp h
  rw [e1] at h'
  refine hx.fabS hn ?_
  have hb : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1248) ≤ 2 ^ 64 := by
    rw [e1]
    have h4 := hfr.2.2.2
    refine Nat.le_trans (Nat.le_of_eq ?_) hnw
    clear h h' e1 hfr hx hnw
    omega
  rw [inRange_iff hb, e1]
  clear h
  omega

/-- **The `n ≤ S' + 8` bytes below the frame**: the outer stack, or the frame region's first `8`
bytes. -/
theorem Ok.belowSplit (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) :
    InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ InRange (x.fr - 8#64 + BitVec.ofNat 64 0) (8 - 0) p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e1 : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h' := (inRange_iff (by rw [e1]; omega)).mp h
  rw [e1] at h'
  have e2 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : (x.fr - 8#64 + BitVec.ofNat 64 0).toNat = x.fr.toNat - 8 := by
    rw [BitVec.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  by_cases hlt : p.toNat < x.fr.toNat - 8
  · left
    rw [inRange_iff (by rw [e2]; have := x.lo.isLt; omega), e2]
    omega
  · right
    rw [inRange_iff (by rw [e3]; omega), e3]
    omega

/-- **A round by its contract**: from a round's start, `BlRoundSpec` takes the machine to the
round's end with the state and `u` after the round, or to a stop entry. -/
theorem c460_step (hx : Ok x) (hspec : BlRoundSpec k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c460 (P460 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c590 (P590 x) g' st' ∧ (∀ j < 39, g' j = g j) ∧
        rnd g' = rnd g) ∨ AtStop st') st := by
  obtain ⟨hpb, hr1, hrl, hstu, hseg⟩ := hA.p
  obtain ⟨hbuf, h23, h24, h27, hrt⟩ := hpb
  have hB := hbuf.1.1
  have hdf := hbuf.1.2.2
  have h21 := hB.2.2.2.2.2.2
  have hd0 := hx.depthPos
  have hd24 := hx.depth_le
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hfnw := hx.frNoWrap
  have hR : blRoundStack ≤ x.S' + 8 := by
    have := hx.linStack; unfold blRoundStack; omega
  obtain ⟨hstM, hstW, huM, huW, hbM, hbW, hsu, hub, hsb⟩ := Ok.liveFacts hx hrt
  -- the registers and the frame's words
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have hr12 : reg st.data .r12 = g 39 := hA.m.regs .r12 (.var 39) rfl
  have hr13 : reg st.data .r13 = g 23 := hA.m.regs .r13 (.var 23) rfl
  have hr15 : reg st.data .r15 = g 24 + 32#64 := (hA.m.regs .r15 _ rfl).trans (by
    show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 32) = g 24 + 32#64
    simp only [BinOp.apply, low_W64, ext_W64])
  have fw8 : frameWord st.data 8 = (g 23).toNat :=
    frameWord_of hA rfl hrsp h21 (o := 8) (v := .var 23) (by decide)
  have fw16 : frameWord st.data 16 = (g 24).toNat :=
    frameWord_of hA rfl hrsp h21 (o := 16) (v := .var 24) (by decide)
  have fw64 : frameWord st.data 64 = 0 :=
    frameWord_of hA rfl hrsp h21 (o := 64) (v := .lit 0) (by decide)
  have fw120 : frameWord st.data 120 = (g 23 + 32#64).toNat := by
    rw [frameWord_of hA rfl hrsp h21 (o := 120) (v := .bin .add .W64 (.lit 32) (.var 23))
      (by decide)]
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 23)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_comm]
  have hst0 : blPtr st.data 8 = g 23 := by
    unfold blPtr; rw [fw8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hu0 : blPtr st.data 16 = g 24 := by
    unfold blPtr; rw [fw16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the bytes
  have stB := fun i (hi : i < stateBytes) ↦ hx.liveByte hrt st_mem hi
  have uB := fun i (hi : i < stateBytes) ↦ hx.liveByte hrt u_mem hi
  have hblk : ∀ p, InRange (g 23) stateBytes p ∨ InRange (g 24) stateBytes p →
      (x.σ0.own p ∨ Unm x.m0 p) ∧ ¬ scratchRet x.m0 x.S p := by
    rintro p (h | h)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h; exact stB j hj
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h; exact uB j hj
  have fab : ∀ p, BlFrameAndBelow st.data blRoundStack p → scratchRet x.m0 x.S p := fun p h ↦ by
    simp only [BlFrameAndBelow, blFrameBytes, hrsp] at h
    exact hx.fabS hR h
  have hpre : BlRoundPre st.data := by
    simp only [BlRoundPre, hst0, hu0, hr12, hr13, hr15, fw64, fw120]
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by
        rw [hrsp]; exact fun i hi ↦ hA.kept _ (hx.stackMapped (hx.frS hi)),
        by rw [hrsp]; unfold NoWrap blFrameBytes; omega⟩,
      by rw [hrsp]; unfold blRoundStack at hR ⊢; omega, fun i hi ↦ ?_, hr1,
      by unfold rnd at hrl; omega, trivial, trivial, trivial, trivial, hstM, hstW, huM, huW, hsu.symm,
      fun p h ↦ ⟨fun h' ↦ (hblk p (.inl h')).2 (fab p h), fun h' ↦ (hblk p (.inr h')).2 (fab p h)⟩,
      fun t ht ↦ hx.tableOff hA rfl (by decide) hB
        (List.mem_append_left _ (List.mem_append_right _ ht)) ?_,
      hx.tableOff hA rfl (by decide) hB (List.mem_append_right _ (List.mem_singleton_self _)) ?_,
      hdf⟩
    · rw [hrsp]
      refine hA.kept _ (hx.stackMapped (hx.fabS hR ?_))
      exact inRange_add (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    all_goals
      rintro p (h | h | h)
      · rcases (hblk p (.inl h)).1 with h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
      · rcases (hblk p (.inr h)).1 with h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
      · exact .inl (fab p h)
  have hst : st = ⟨st.data, Host.addrOf (k + 460)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (hspec st.data hpre).mono fun st' h ↦ h.imp (fun ⟨hpc, hpost⟩ ↦ ?_) id
  simp only [BlRoundPost, hst0, hu0, hrsp, hr12, stateBytes] at hpost
  obtain ⟨hrsp', hrbp', hrbx', hr13', hr15', hr14', hr12', hdf', hbu, hbs, hso, hkept⟩ := hpost
  -- the bytes the round writes
  let W : BitVec 64 → Prop := fun p ↦ InRange (g 23) 102400 p ∨ InRange (g 24) 102400 p ∨
    InRange (x.fr - BitVec.ofNat 64 blRoundStack) blRoundStack p
  have hbelow : ∀ p, InRange (x.fr - BitVec.ofNat 64 blRoundStack) blRoundStack p →
      scratchRet x.m0 x.S p := fun p h ↦ hx.belowS hR h
  have hWsub : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ InRange (g 21 + BitVec.ofNat 64 0) (8 - 0) p := by
    rintro p (h | h | h)
    · rcases (hblk p (.inl h)).1 with h' | h'
      · exact .inl (.inr h')
      · exact .inr (.inl h')
    · rcases (hblk p (.inr h)).1 with h' | h'
      · exact .inl (.inr h')
      · exact .inr (.inl h')
    · rcases hx.belowSplit hR h with h' | h'
      · exact .inl (.inl h')
      · rw [h21]; exact .inr (.inr h')
  -- the ghosts after the round
  let g' := gRound x g
  have hgj : ∀ j, j ≠ 40 → j ≠ 41 → g' j = g j := fun j h1 h2 ↦ gRound_of h1 h2
  have he : ∀ j < 39, g' j = g j := fun j hj ↦ hgj j (by omega) (by omega)
  have hrs40 : ∀ q ∈ c460.rs, q.1 ≠ 40 ∧ q.1 ≠ 41 := by decide
  have hr' : rnd g' = rnd g := by unfold rnd; rw [hgj 39 (by decide) (by decide)]
  have hreg : c590.regions g' = c460.regions g :=
    regions_same rfl fun q hq ↦ hgj _ (hrs40 q hq).1 (hrs40 q hq).2
  have hav : ∀ v : Sym, avoids [40, 41] v = true →
      v.eval (c590.envAt k g' st'.data) = v.eval (c460.envAt k g st.data) :=
    eval_avoids2 hreg fun j hj ↦ hgj j (fun h ↦ hj (by simp [h])) (fun h ↦ hj (by simp [h]))
  have hbase : ∀ r, (c590.envAt k g' st'.data).base r = (c460.envAt k g st.data).base r :=
    fun r ↦ by
      show (((c590.regions g')[r]?).map (·.1)).getD 0 = (((c460.regions g)[r]?).map (·.1)).getD 0
      rw [hreg]
  have hchk : ∀ w ∈ c460.words, w.off + w.n ≤ sizeAt c460.toCut w.r ∧
      (w.r = 6 → w.off + w.n ≤ 0 ∨ 8 ≤ w.off) ∧ avoids [40, 41] w.v = true := by decide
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
  refine At2.ofPieceG (B := c590) (g' := g') (H' := NoH) (P' := P590 x) (W := W) hA hpc rfl rfl
    rfl (fun q hq ↦ hgj _ (hrs40 q hq).1 (hrs40 q hq).2) (fun j hj ↦ hgj j (by omega) (by omega))
    (fun q hq ↦ hq) (fun _ h ↦ h) hkept hso (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, hav w.v (hchk w hw).2.2,
      hx.wordsMiss hA rfl rfl (by decide) hB (by decide) hWsub (hchk w hw).1 (hchk w hw).2.1⟩)
    (fun p hp ↦ by
      simp only [c590, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl)
    (fun q hq ↦ by cases hq)
    (frameAlign_ok hx rfl rfl (by rw [hgj 21 (by decide) (by decide), h21])) rfl ?_
  · -- the round's writes
    rcases hWsub a ha with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · have hnw := hx.frameNoWrap
      unfold NoWrap at hnw
      rw [← h21] at hnw
      have h' := (inRange_iff (x := g 21 + BitVec.ofNat 64 0) (n := 8 - 0)
        (by rw [BitVec.add_zero]; omega)).mp h
      rw [BitVec.add_zero] at h'
      refine .inl ⟨(6, 0, 1256), by decide, g' 21, 1256, ?_, ?_, ?_⟩
      · show (c590.regions g')[6]? = _
        rw [Cut.regions_get]; rfl
      · rw [hgj 21 (by decide) (by decide)]; simp only; omega
      · rw [hgj 21 (by decide) (by decide)]; simp only; omega
  · -- the registers
    simp only [c590, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st'.data = (c590.envAt k g' st'.data).base 6 + BitVec.ofInt 64 8
      rw [hbase, hrsp', ← hrsp]
      exact hA.m.regs .rsp _ rfl
    · show reg st'.data .rbp = (c590.envAt k g' st'.data).base 0 + BitVec.ofInt 64 40
      rw [hbase, hrbp']
      exact hA.m.regs .rbp _ rfl
    · exact hrbx'.trans ((hA.m.regs .rbx _ rfl).trans (hav _ rfl).symm)
    · show reg st'.data .r12 = _
      rw [hr12', eval_inc]
      show g 39 + 1#64 = g' 39 + 1#64
      rw [hgj 39 (by decide) (by decide)]
    · exact hr13'.trans ((hA.m.regs .r13 _ rfl).trans (hav _ rfl).symm)
    · show reg st'.data .r14 = g' 39
      rw [hr14', hgj 39 (by decide) (by decide)]
    · exact hr15'.trans ((hA.m.regs .r15 _ rfl).trans (hav _ rfl).symm)
  · -- the facts
    have hrt' : Live x g st'.data.dmem :=
      Tramp.RtNow.frameBs hrt (tls0 _ _) hkept hso fun p hp ↦ by
        rcases hp with h | h | h
        · exact .inr ⟨(g 23, stateBytes), st_mem, h⟩
        · exact .inr ⟨(g 24, stateBytes), u_mem, h⟩
        · exact .inl (hx.stackOff (hbelow p h))
    have hseg' : SegDone x (g 22) ((rnd g - 1) / x.depth + 1) st'.data.dmem :=
      hseg.keep hso fun mm hmm l hl w hw z hz i hi ↦ by
        have hmq : mm < x.q := by
          have := Nat.div_le_div_right (c := x.depth) (show rnd g - 1 ≤ 24 - x.depth by omega)
          have := hx.last_div
          omega
        obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) hmq hl hw hz hi
        rw [e]
        rintro (h | h | h)
        · exact not_inRange_apart hsb hstW hbW ho h
        · exact not_inRange_apart hub huW hbW ho h
        · exact (hx.liveByte hrt buf_mem ho).2 (hbelow _ h)
    refine ⟨⟨PB.congr he ⟨⟨⟨hB, hbuf.1.2.1, hdf'⟩, hbuf.2⟩, h23, h24, h27, hrt'⟩,
      by rw [hr']; exact hr1, by rw [hr']; exact hrl, ?_, ?_⟩, ?_, ?_⟩
    · rw [hr']; exact StU.congr he hstu'
    · rw [hr', he 22 (by omega)]; exact hseg'
    · rw [hr']; simp [g', gRound]
    · rw [hr']; simp [g', gRound]

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
