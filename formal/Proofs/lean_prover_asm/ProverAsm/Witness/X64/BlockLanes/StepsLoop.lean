module

public import ProverAsm.Witness.X64.BlockLanes.StepsRound
public import Elf.X64.Sym.Div
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: a round's end and the loop's latch

- `c590_step`: the round divided by `depth` (`step_div`, the 32-bit `div`; the 64-bit one is a
  contradiction); at a segment's start the `lanes` call for it (`c617`), else the latch (`c452`);
- `c617_step`: to the latch;
- `c452_step`: after the last round the frees (`c618`), else the next round (`c460`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.BlockLanes (BlDsts BlLanesSpec)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

theorem code_605 : ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code[605]? =
    some (divDir .W32 .rbx) := by decide +kernel

/-- A condition `a == b` on 64 bits. -/
theorem cond_eq [Kraken.Labels] {env : Env} {a b : Sym} {c : Bool}
    (h : (SBool.cmp .eq .W64 a b).eval env = c) : a.eval env = b.eval env ↔ c = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

/-- The round's bits and `depth`'s fit in 32 bits: the 64-bit `div` is not taken. -/
theorem shr_or_zero {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    BinOp.apply .shr .W64 (BinOp.apply .or .W64 a b) (BitVec.ofNat 64 32) = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  change (a ||| b) >>> 32 = 0#64
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.zero_mod]
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr (Nat.or_lt_two_pow ha hb)

/-- A round's segment, past its start. -/
theorem seg_pred {d r : Nat} (hd : 0 < d) (hr : 1 ≤ r) (hm : r % d ≠ 0) :
    (r - 1) / d = r / d := by
  have h1 := Nat.div_add_mod r d
  have h2 := Nat.mod_lt r hd
  rw [show r - 1 = d * (r / d) + (r % d - 1) by omega, Nat.mul_add_div hd,
    Nat.div_eq_of_lt (a := r % d - 1) (by omega), Nat.add_zero]

/-- A round's segment, at its start. -/
theorem seg_start {d r : Nat} (hd : 0 < d) (hr : 1 ≤ r) (hm : r % d = 0) :
    (r - 1) / d + 1 = r / d := by
  obtain ⟨q, hq⟩ : ∃ q, r = d * q := ⟨r / d, by have := Nat.div_add_mod r d; omega⟩
  subst hq
  rw [Nat.mul_div_cancel_left _ hd]
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hr; omega
    · omega⟩
  rw [show d * (q' + 1) - 1 = d * q' + (d - 1) by rw [Nat.mul_succ]; omega,
    Nat.mul_add_div hd, Nat.div_eq_of_lt (a := d - 1) (by omega), Nat.add_zero]

/-- Past the test for round `24`. -/
theorem lt24 [Kraken.Labels] {env : Env} (hr : rnd env.vars ≤ 24)
    (h : (SBool.cmp .eq .W64 (.var 39) (.lit 24)).eval env = false) : rnd env.vars < 24 := by
  refine Nat.lt_of_le_of_ne hr fun e ↦ ?_
  have := (cond_eq h).mp (BitVec.eq_of_toNat_eq e)
  cases this

/-- The slot's round after `D r`. -/
theorem Ctx.D_succ (x : Ctx) (r : Nat) : x.D (r + 1) = x.D r + x.stride * 8#64 := by
  unfold Ctx.D
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_mul, show BitVec.ofNat 64 1 = 1#64 from rfl,
    BitVec.one_mul, BitVec.add_assoc]

section
variable [Host] {k : Nat} {x : Ctx}

/-- The segments committed after round `r < 24`. -/
theorem Ok.segs_lt (hx : Ok x) {r : Nat} (hr : r < 24) : min (r / x.depth + 1) x.q = r / x.depth + 1 :=
  Nat.min_eq_left (hx.seg_lt24 hr)

/-- The segments committed after round `24`, which commits none: all. -/
theorem Ok.segs_24 (hx : Ok x) : min (24 / x.depth + 1) x.q = (24 - 1) / x.depth + 1 := by
  rw [seg_start hx.depthPos (by decide) (Nat.mod_eq_zero_of_dvd hx.depthDvd)]
  exact Nat.min_eq_right (Nat.le_succ _)

/-- **A round's end**: its quotient and remainder by `depth`, then the `lanes` call at a segment's
start, else the latch. -/
theorem c590_step (hp : Placed code k) (hx : Ok x) (hls : BlLanesSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hs x) (c590 x.tag) (P590 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hs x) (c452 x.tag) (P617 x) g' st' (rtRel x.σ0.own) ∧ rnd g' = rnd g) ∨
        ∃ g', At2 k x.m0 48 x.Out (Hs x) (c617 x.tag) (P617 x) g' st' (rtRel x.σ0.own) ∧ rnd g' = rnd g) st := by
  obtain ⟨hpl, h40, h41⟩ := hA.p
  have hpl' := hpl
  obtain ⟨hpb, hr1, hrl, hstu, hseg, hsd, hsg⟩ := hpl
  obtain ⟨hbuf, h23, h24, h27, hrt⟩ := hpb
  have hB := hbuf.1.1
  have hdf := hbuf.1.2.2
  have h21 := hB.2.2.2.2.2.2
  have hd0 := hx.depthPos
  have hd24 := hx.depth_le
  have h4 := g4_depth hx hA
  have hdep32 : (g 4).toNat = x.depth := by rw [h4, BitVec.toNat_ofNat]; omega
  have hrl' : rnd g ≤ 24 := Nat.le_trans hrl (last_le x).1
  obtain ⟨S0, S1, D0, D1, D2, hw, hwd, ⟨cax, cbx, cdx, -⟩, d0w, d0e, d1w, d1e, d2w, d2sp, d2di, d2si, d2dx,
    d2cx, d2c⟩ := walk_590 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd ((cond_eq hc.1).mp
      (shr_or_zero (a := g 39) (b := g 4) (by unfold rnd at hrl'; omega) (by omega)))
      (by decide), trivial⟩
  -- the 32-bit `div`
  obtain ⟨d0, pc0⟩ := st1
  simp only [Stop.Ok] at hpc
  subst hpc
  have hrax : (low .W32 (d0.regs.get64 .rax)).toNat = rnd g := by
    rw [hm.regs .rax _ cax]
    show (low .W32 (ext .W32 (low .W32 (g 39)))).toNat = _
    simp only [low, ext, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl]
    unfold rnd at hrl' ⊢
    omega
  have hrbx : (low .W32 (d0.regs.get64 .rbx)).toNat = x.depth := by
    rw [hm.regs .rbx _ cbx]
    show (low .W32 (g 4)).toNat = _
    simp only [low, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl, hdep32]
    omega
  refine Eventually.bind (step_div (Or.inl rfl) (r := .rbx) (i := 40) (j := 41)
    (infix_one hp.1 code_605) hm ?_ ?_ ?_ ?_) fun s hs ↦ ?_
  · rw [hm.regs .rdx _ cdx]; rfl
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrbx] at this
    simp at this
    omega
  · show g 40 = _
    rw [h40]
    simp only [udivW]
    rw [hrax, hrbx]
  · show g 41 = _
    rw [h41]
    simp only [umodW]
    rw [hrax, hrbx]
  obtain ⟨hps, hms⟩ := hs
  let env := (c590 x.tag).envAt k g st.data
  refine walk_then hp hwd hA.wf ⟨trivial, trivial, rfl, trivial⟩
    (by rw [hps, Nat.add_assoc]) hms ⟨?_, ?_, ?_, trivial⟩
  · -- round `24`, with a slot: no segment after it, to the latch
    intro st' ⟨hm', hc, hpc'⟩
    have h24' : rnd g = 24 := by
      unfold rnd
      rw [show g 39 = BitVec.ofNat 64 24 from (cond_eq hc.1).mpr rfl]
      rfl
    obtain ⟨hrt1, hstu1, hseg1, hsd1⟩ := hx.leafKeep hA rfl hB hrt hm' d0w
    refine .done _ (.inl ⟨_, hA.next hm' hpc' (B := c452 x.tag) (σ := []) (p := 7) (lim := L6')
      d0e (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h)) ?_, rfl⟩)
    refine ⟨⟨⟨⟨hB, hbuf.1.2.1, hm'.df.trans hdf⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩, hr1, hrl,
      hstu1 hstu, ?_, hsd1 (show rnd g + 1 ≤ 25 by omega) hsd, hsg⟩
    show SegDone x (g 22) (min (rnd g / x.depth + 1) x.q) st'.data.dmem
    rw [h24'] at hseg ⊢
    rw [hx.segs_24]
    exact hseg1 (by rw [← hx.segs_24]; exact Nat.min_le_right _ _) hseg
  · -- the remainder not `0`: the latch
    intro st' ⟨hm', hc, hpc'⟩
    have hr24 : rnd g < 24 := lt24 (env := (c590 x.tag).envAt k g st.data) hrl' hc.2.1
    have hrem : rnd g % x.depth ≠ 0 := by
      intro h0
      have h := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at h
      have := (cond_eq h).mp (by
        show BinOp.apply .and .W64 (g 41) (g 41) = BitVec.ofNat 64 0
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, h41, h0])
      exact absurd this (by decide)
    obtain ⟨hrt1, hstu1, hseg1, hsd1⟩ := hx.leafKeep hA rfl hB hrt hm' d1w
    have hM : (rnd g - 1) / x.depth + 1 ≤ x.q := by
      have := hx.seg_lt24 (r := rnd g - 1) (by omega); omega
    refine .done _ (.inl ⟨_, hA.next hm' hpc' (B := c452 x.tag) (σ := []) (p := 7) (lim := L6')
      d1e (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq)
      (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h)) ?_, rfl⟩)
    refine ⟨⟨⟨⟨hB, hbuf.1.2.1, hm'.df.trans hdf⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩, hr1, hrl,
      hstu1 hstu, ?_, hsd1 (show rnd g + 1 ≤ 25 by omega) hsd, hsg⟩
    show SegDone x (g 22) (min (rnd g / x.depth + 1) x.q) st'.data.dmem
    rw [hx.segs_lt hr24, ← seg_pred hd0 hr1 hrem]
    exact hseg1 hM hseg
  · -- a segment's start: the `lanes` call
    intro st1 ⟨hm1, hc, hpc1⟩
    have hr24 : rnd g < 24 := lt24 (env := (c590 x.tag).envAt k g st.data) hrl' hc.2.1
    have hmq := hx.seg_lt24 hr24
    have hrem : rnd g % x.depth = 0 := by
      have h := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at h
      have h' : BinOp.apply .and .W64 (g 41) (g 41) = BitVec.ofNat 64 0 := (cond_eq h).mpr rfl
      rw [show BinOp.apply .and .W64 (g 41) (g 41) = g 41 by
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], h41] at h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := Nat.mod_lt (rnd g) hd0; omega)] at this
      exact this
    have hmmr : rnd g = x.depth * (rnd g / x.depth) := by
      have := Nat.div_add_mod (rnd g) x.depth; omega
    have hrdx : (reg st1.data .rdx).toNat = rnd g / x.depth := by
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ d2dx]
      show (g 40).toNat = _
      have := q_le x
      rw [h40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hstu0 : StU g (x.depth * (rnd g / x.depth)) st.data.dmem := by rw [← hmmr]; exact hstu
    have hseg0 : SegDone x (g 22) (rnd g / x.depth) st.data.dmem := by
      rw [← seg_start hd0 hr1 hrem]; exact hseg
    obtain ⟨hr, -, hpre, hrt1, hstu1, hseg1, -⟩ := hx.lanesLeaf hA rfl (fun _ h ↦ h) hB hm1
      d2w d2sp d2di d2si d2cx h27 hmq hrdx hrt hstu0 hseg0 hdf
    have hsd1 := hx.slotLeaf (A := c590 x.tag) rfl h21 (hm1.sameOutside_within hA.wf (lim := L6) d2w)
      (by omega) hsd
    refine (At2.call hA hm1 hpc1 (B := c617 x.tag)
      (hls (g 22) (g 23) x.len (rnd g / x.depth)) hpre rfl (σ := []) (res := []) (resM := [])
      (p := 7) (lim := L6') (clim := []) (cp := [])
      (Rc := fun a ↦ BlDsts (g 22) (rnd g / x.depth) a ∨ scratch st1.data x.S' a)
      d2c fun st2 hpost ↦ ?_).mono fun st2 h ↦ .inr ⟨_, h, rfl⟩
    obtain ⟨heff, hrt2, hstu2, hseg2, hdf2⟩ :=
      hx.lanesRet hA rfl rfl hB hm1 hr hmq hrt1 hstu1 hseg1 hpost
    rw [← hmmr] at hstu2
    exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
      frameAlign_ok hx rfl rfl h21,
      (fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) rfl
        (H' := Hs x (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
          fun h ↦ .inr (.inl h)),
      ⟨⟨⟨⟨hB, hbuf.1.2.1, hdf2⟩, hbuf.2⟩, h23, h24, h27, hrt2⟩, hr1, hrl, hstu2,
        by show SegDone x (g 22) (min (rnd g / x.depth + 1) x.q) _
           rw [hx.segs_lt hr24]; exact hseg2,
        hx.slotLanes hr hmq hrt1 hpost.2.1 (show rnd g + 1 ≤ 25 by omega) hsd1, hsg⟩⟩

/-- **After a segment's `lanes` call**: to the latch. -/
theorem c617_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c617 x.tag) (P617 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 48 x.Out (Hs x) (c452 x.tag) (P617 x) g' st' (rtRel x.σ0.own) ∧ rnd g' = rnd g) st := by
  obtain ⟨⟨hbuf, h23, h24, h27, hrt⟩, hr1, hrl, hstu, hseg, hsd, hsg⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have := (last_le x).1
  obtain ⟨S0, hw, chk⟩ := walk_617 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrt1, hstu1, hseg1, hsd1⟩ := hx.leafKeep hA rfl hB hrt hm chk.1
  exact .done _ ⟨_, hA.next hm hpc (B := c452 x.tag) (σ := []) (p := 7) (lim := L6') chk.2
    (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
    ⟨⟨⟨⟨hB, hbuf.1.2.1, hm.df.trans hbuf.1.2.2⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩, hr1, hrl,
      hstu1 hstu, hseg1 (Nat.min_le_right _ _) hseg, hsd1 (show rnd g + 1 ≤ 25 by omega) hsd, hsg⟩, rfl⟩

/-- The latch's test: the round is the last, `24` with a slot, `24 − depth` without. -/
theorem cond_lastRound (hx : Ok x) {env : Env} (h4 : env.vars 4 = BitVec.ofNat 64 x.depth)
    {r : Nat} (h39 : env.vars 39 = BitVec.ofNat 64 r) (hr : r ≤ 24) :
    (SBool.cmp .eq .W64 (.var 39) (lastS x.tag)).eval env = decide (r = x.last) := by
  have h1 := hx.depthPos
  have h2 := hx.depth_le
  have hl := (last_le x).1
  have e : (lastS x.tag).eval env = BitVec.ofNat 64 x.last := by
    unfold Ctx.last
    cases x.tag with
    | true => rfl
    | false =>
      show (Sym.bin .sub .W64 (.lit 24) (.var 4)).eval env = BitVec.ofNat 64 (24 - x.depth)
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
  have hc : (SBool.cmp .eq .W64 (.var 39) (lastS x.tag)).eval env =
      ((Sym.var 39).eval env == (lastS x.tag).eval env) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [hc, e, show (Sym.var 39).eval env = env.vars 39 from rfl, h39]
  by_cases h : r = x.last
  · simp [h]
  · have : BitVec.ofNat 64 r ≠ BitVec.ofNat 64 x.last := by
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    simp only [h, decide_false]
    exact beq_eq_false_iff_ne.mpr this

/-- After the last round, every segment is committed: round `24` commits none, round `24 − depth` the last. -/
theorem Ok.segs_last (hx : Ok x) : min (x.last / x.depth + 1) x.q = x.q := by
  unfold Ctx.last
  split
  · exact Nat.min_eq_right (Nat.le_succ _)
  · rw [hx.last_div, Nat.min_self]

omit [Host] in
/-- After the last round, every round of the slot is stored, if there is a slot. -/
theorem SlotDone.all {d : DataMem} (h : SlotDone x (x.last + 1) d) : SlotDone x 25 d := fun b hb ↦ by
  rw [show x.last = 24 by simp [Ctx.last, Ctx.tag, hb]] at h
  exact h b hb

/-- **The latch**: after the last round, to the frees; else the next round. -/
theorem c452_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c452 x.tag) (P617 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hs x) (c618 x.tag) (P618 x) g' st' (rtRel x.σ0.own)) ∨
        ∃ g', At2 k x.m0 48 x.Out (Hs x) (c460 x.tag) (P460 x) g' st' (rtRel x.σ0.own) ∧
          rnd g' = rnd g + 1) st := by
  obtain ⟨⟨hbuf, h23, h24, h27, hrt⟩, hr1, hrl, hstu, hseg, hsd, h42, h43, h44, h45⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have h4 := g4_depth hx hA
  have hl24 := (last_le x).1
  have h39 : g 39 = BitVec.ofNat 64 (rnd g) := by
    unfold rnd; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc_iff := cond_lastRound hx (env := (c452 x.tag).envAt k g st.data) h4 h39 (by omega)
  obtain ⟨S0, S1, hw, d0w, d0e, d1w, d1e⟩ := walk_452 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last round: the frees
    have hl : rnd g = x.last := by
      have h : (SBool.cmp .eq .W64 (.var 39) (lastS x.tag)).eval
          ((c452 x.tag).envAt k g st.data) = true := hc.1
      rw [hc_iff] at h
      exact of_decide_eq_true h
    obtain ⟨hrt1, -, hseg1, hsd1⟩ := hx.leafKeep hA rfl hB hrt hm d0w
    rw [hl] at hseg hsd
    rw [hx.segs_last] at hseg
    exact .done _ (.inl ⟨_, hA.next hm hpc (B := c618 x.tag) (σ := []) (p := 7) (lim := L6')
      d0e (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
      ⟨⟨⟨⟨hB, hbuf.1.2.1, hm.df.trans hbuf.1.2.2⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩,
        hseg1 (Nat.le_refl _) hseg, (hsd1 (by omega) hsd).all⟩⟩)
  · -- the next round
    have hl : rnd g ≠ x.last := by
      have h : (SBool.cmp .eq .W64 (.var 39) (lastS x.tag)).eval
          ((c452 x.tag).envAt k g st.data) = false := hc.1
      rw [hc_iff] at h
      exact of_decide_eq_false h
    obtain ⟨hrt1, hstu1, hseg1, hsd1⟩ := hx.leafKeep hA rfl hB hrt hm d1w
    let env := (c452 x.tag).envAt k g st.data
    have he : ∀ j < 39, gOf σNext env j = g j := fun j hj ↦ gOf_low (by decide) env hj
    have hr' : rnd (gOf σNext env) = rnd g + 1 := by
      show ((Sym.bin .add .W64 (.var 39) (.lit 1)).eval env).toNat = _
      rw [eval_inc, BitVec.toNat_add, BitVec.toNat_ofNat]
      show ((g 39).toNat + 1 % 2 ^ 64) % 2 ^ 64 = rnd g + 1
      unfold rnd at hrl hl24 ⊢
      omega
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c460 x.tag) (σ := σNext) (p := 7) (lim := L6')
      d1e (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq)
      (frameAlign_ok hx rfl rfl (by rw [he 21 (by omega)]; exact h21))
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h)) ?_, hr'⟩)
    unfold P460
    have e1 : rnd (gOf σNext env) - 1 = rnd g := by omega
    refine ⟨PB.congr he ⟨⟨⟨hB, hbuf.1.2.1, hm.df.trans hbuf.1.2.2⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩,
      by rw [hr']; omega, by rw [hr']; omega, by rw [e1]; exact StU.congr he (hstu1 hstu), ?_,
      by rw [hr']; exact hsd1 (by omega) hsd, ?_⟩
    · rw [e1, he 22 (by omega), ← hx.segs_lt (by omega)]
      exact hseg1 (Nat.min_le_right _ _) hseg
    · -- the slot's round and its offset from `u`, one stride on
      unfold SlotG
      rw [hr', x.D_succ, he 24 (by omega)]
      refine ⟨?_, ?_, h44, h45⟩
      · show BinOp.apply .add .W64 (g 44) (g 42) = _
        simp only [BinOp.apply, low_W64, ext_W64, h42, h44]
        ac_rfl
      · show BinOp.apply .add .W64 (g 45) (g 43) = _
        simp only [BinOp.apply, low_W64, ext_W64, h43, h45]
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
        ac_rfl

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
