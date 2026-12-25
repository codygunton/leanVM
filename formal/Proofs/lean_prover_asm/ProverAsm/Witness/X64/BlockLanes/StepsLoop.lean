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

/-- The rounds' segments: up to round `r ≤ 24 − depth`, fewer than `24 / depth`. -/
theorem Ok.seg_lt [Kraken.Labels] {x : Ctx} (hx : Ok x) {r : Nat} (hr : r ≤ 24 - x.depth) :
    r / x.depth < x.q := by
  have := Nat.div_le_div_right (c := x.depth) hr
  have := hx.last_div
  omega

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

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A round's end**: its quotient and remainder by `depth`, then the `lanes` call at a segment's
start, else the latch. -/
theorem c590_step (hp : Placed code k) (hx : Ok x) (hls : BlLanesSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c590 (P590 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c452 (P617 x) g' st' ∧ rnd g' = rnd g) ∨
        ∃ g', At2 k x.m0 48 x.Out NoH c617 (P617 x) g' st' ∧ rnd g' = rnd g) st := by
  obtain ⟨hpl, h40, h41⟩ := hA.p
  have hpl' := hpl
  obtain ⟨hpb, hr1, hrl, hstu, hseg⟩ := hpl
  obtain ⟨hbuf, h23, h24, h27, hrt⟩ := hpb
  have hB := hbuf.1.1
  have hdf := hbuf.1.2.2
  have h21 := hB.2.2.2.2.2.2
  have hd0 := hx.depthPos
  have hd24 := hx.depth_le
  have h4 := g4_depth hx hA
  have hdep32 : (g 4).toNat = x.depth := by rw [h4, BitVec.toNat_ofNat]; omega
  have hrl' : rnd g < 24 := by omega
  have hmq := hx.seg_lt hrl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v590 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd ((cond_eq hc.1).mp
      (shr_or_zero (a := g 39) (b := g 4) (by unfold rnd at hrl'; omega) (by omega)))
      (by decide), trivial⟩
  -- the 32-bit `div`
  obtain ⟨d0, pc0⟩ := st1
  simp only [Stop.Ok] at hpc
  subst hpc
  have hrax : (low .W32 (d0.regs.get64 .rax)).toNat = rnd g := by
    rw [hm.regs .rax _ chk_590.1]
    show (low .W32 (ext .W32 (low .W32 (g 39)))).toNat = _
    simp only [low, ext, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl]
    unfold rnd at hrl' ⊢
    omega
  have hrbx : (low .W32 (d0.regs.get64 .rbx)).toNat = x.depth := by
    rw [hm.regs .rbx _ chk_590.2.1]
    show (low .W32 (g 4)).toNat = _
    simp only [low, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl, hdep32]
    omega
  refine Eventually.bind (step_div (Or.inl rfl) (r := .rbx) (i := 40) (j := 41)
    (infix_one hp.1 code_605) hm ?_ ?_ ?_ ?_) fun s hs ↦ ?_
  · rw [hm.regs .rdx _ chk_590.2.2.1]; rfl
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
  let env := c590.envAt k g st.data
  refine walk_then hp vD605 hA.wf ⟨trivial, trivial, rfl, trivial⟩
    (by rw [hps, Nat.add_assoc]) hms ⟨?_, ?_, ?_, trivial⟩
  · -- round `24`: past the last round
    intro st' ⟨_, hc, _⟩
    have : g 39 = BitVec.ofNat 64 24 := (cond_eq hc.1).mpr rfl
    have h24' : rnd g = 24 := by unfold rnd; rw [this]; rfl
    omega
  · -- the remainder not `0`: the latch
    intro st' ⟨hm', hc, hpc'⟩
    have hrem : rnd g % x.depth ≠ 0 := by
      intro h0
      have h := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at h
      have := (cond_eq h).mp (by
        show BinOp.apply .and .W64 (g 41) (g 41) = BitVec.ofNat 64 0
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, h41, h0])
      exact absurd this (by decide)
    obtain ⟨hrt1, hstu1, hseg1⟩ := hx.leafKeep hA rfl hB hrt hm' chk_605.2.2.1
    have hM : (rnd g - 1) / x.depth + 1 ≤ x.q := by
      have := hx.seg_lt (r := rnd g - 1) (by omega); omega
    refine .done _ (.inl ⟨_, hA.next hm' hpc' (B := c452) (σ := []) (p := 7) (lim := L6')
      chk_605.2.2.2.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h)) ?_, rfl⟩)
    refine ⟨⟨⟨⟨hB, hbuf.1.2.1, hm'.df.trans hdf⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩, hr1, hrl,
      hstu1 hstu, ?_⟩
    show SegDone x (g 22) (rnd g / x.depth + 1) st'.data.dmem
    rw [← seg_pred hd0 hr1 hrem]
    exact hseg1 hM hseg
  · -- a segment's start: the `lanes` call
    intro st1 ⟨hm1, hc, hpc1⟩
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
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ chk_605.2.2.2.2.2.2.2.2.1]
      show (g 40).toNat = _
      have := q_le x
      rw [h40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hstu0 : StU g (x.depth * (rnd g / x.depth)) st.data.dmem := by rw [← hmmr]; exact hstu
    have hseg0 : SegDone x (g 22) (rnd g / x.depth) st.data.dmem := by
      rw [← seg_start hd0 hr1 hrem]; exact hseg
    obtain ⟨hr, -, hpre, hrt1, hstu1, hseg1, -⟩ := hx.lanesLeaf hA rfl (by decide) hB hm1
      chk_605.2.2.2.2.1 chk_605.2.2.2.2.2.1 chk_605.2.2.2.2.2.2.1 chk_605.2.2.2.2.2.2.2.1
      chk_605.2.2.2.2.2.2.2.2.2.1 h27 hmq hrdx hrt hstu0 hseg0 hdf
    refine (At2.call hA hm1 hpc1 (B := c617)
      (hls (g 22) (g 23) x.len (rnd g / x.depth)) hpre rfl (σ := []) (res := []) (resM := [])
      (p := 7) (lim := L6') (clim := []) (cp := [])
      (Rc := fun a ↦ BlDsts (g 22) (rnd g / x.depth) a ∨ scratch st1.data x.S' a)
      chk_605.2.2.2.2.2.2.2.2.2.2 fun st2 hpost ↦ ?_).mono fun st2 h ↦ .inr ⟨_, h, rfl⟩
    obtain ⟨heff, hrt2, hstu2, hseg2, hdf2⟩ :=
      hx.lanesRet hA rfl rfl hB hm1 hr hmq hrt1 hstu1 hseg1 hpost
    rw [← hmmr] at hstu2
    exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      frameAlign_ok hx rfl rfl h21,
      (fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
        (H' := NoH (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
          fun h ↦ .inr (.inl h)),
      ⟨⟨⟨⟨hB, hbuf.1.2.1, hdf2⟩, hbuf.2⟩, h23, h24, h27, hrt2⟩, hr1, hrl, hstu2, hseg2⟩⟩

/-- **After a segment's `lanes` call**: to the latch. -/
theorem c617_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c617 (P617 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out NoH c452 (P617 x) g' st' ∧ rnd g' = rnd g) st := by
  obtain ⟨⟨hbuf, h23, h24, h27, hrt⟩, hr1, hrl, hstu, hseg⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v617 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrt1, hstu1, hseg1⟩ := hx.leafKeep hA rfl hB hrt hm chk_617.1
  have hM : rnd g / x.depth + 1 ≤ x.q := hx.seg_lt hrl
  exact .done _ ⟨_, hA.next hm hpc (B := c452) (σ := []) (p := 7) (lim := L6') chk_617.2
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
    ⟨⟨⟨⟨hB, hbuf.1.2.1, hm.df.trans hbuf.1.2.2⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩, hr1, hrl,
      hstu1 hstu, hseg1 hM hseg⟩, rfl⟩

/-- The latch's test: the round is the last, `24 − depth`. -/
theorem cond_lastRound (hx : Ok x) {env : Env} (h4 : env.vars 4 = BitVec.ofNat 64 x.depth)
    {r : Nat} (h39 : env.vars 39 = BitVec.ofNat 64 r) (hr : r < 24) :
    (SBool.cmp .eq .W64 (.var 39) (.bin .sub .W64 (.lit 24) (.var 4))).eval env =
      decide (r = 24 - x.depth) := by
  have h1 := hx.depthPos
  have h2 := hx.depth_le
  have e : (Sym.bin .sub .W64 (.lit 24) (.var 4)).eval env = BitVec.ofNat 64 (24 - x.depth) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega
  have hc : (SBool.cmp .eq .W64 (.var 39) (.bin .sub .W64 (.lit 24) (.var 4))).eval env =
      ((Sym.var 39).eval env == (Sym.bin .sub .W64 (.lit 24) (.var 4)).eval env) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [hc, e, show (Sym.var 39).eval env = env.vars 39 from rfl, h39]
  by_cases h : r = 24 - x.depth
  · simp [h]
  · have : BitVec.ofNat 64 r ≠ BitVec.ofNat 64 (24 - x.depth) := by
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    simp only [h, decide_false]
    exact beq_eq_false_iff_ne.mpr this

/-- **The latch**: after the last round, to the frees; else the next round. -/
theorem c452_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c452 (P617 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c618 (P618 x) g' st') ∨
        ∃ g', At2 k x.m0 48 x.Out NoH c460 (P460 x) g' st' ∧ rnd g' = rnd g + 1) st := by
  obtain ⟨⟨hbuf, h23, h24, h27, hrt⟩, hr1, hrl, hstu, hseg⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  have h4 := g4_depth hx hA
  have hd0 := hx.depthPos
  have hd24 := hx.depth_le
  have hrl' : rnd g < 24 := by omega
  have h39 : g 39 = BitVec.ofNat 64 (rnd g) := by
    unfold rnd; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc_iff := cond_lastRound hx (env := c452.envAt k g st.data) h4 h39 hrl'
  have hM : rnd g / x.depth + 1 ≤ x.q := hx.seg_lt hrl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v452 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last round: the frees
    have hl : rnd g = 24 - x.depth := by
      have h : (SBool.cmp .eq .W64 (.var 39) (.bin .sub .W64 (.lit 24) (.var 4))).eval
          (c452.envAt k g st.data) = true := hc.1
      rw [hc_iff] at h
      exact of_decide_eq_true h
    obtain ⟨hrt1, -, hseg1⟩ := hx.leafKeep hA rfl hB hrt hm chk_452.1
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := c618) (σ := []) (p := 7) (lim := L6')
      chk_452.2.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨⟨⟨⟨hB, hbuf.1.2.1, hm.df.trans hbuf.1.2.2⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩, ?_⟩⟩)
    rw [← hx.last_div, ← hl]
    exact hseg1 hM hseg
  · -- the next round
    have hl : rnd g ≠ 24 - x.depth := by
      have h : (SBool.cmp .eq .W64 (.var 39) (.bin .sub .W64 (.lit 24) (.var 4))).eval
          (c452.envAt k g st.data) = false := hc.1
      rw [hc_iff] at h
      exact of_decide_eq_false h
    obtain ⟨hrt1, hstu1, hseg1⟩ := hx.leafKeep hA rfl hB hrt hm chk_452.1
    let env := c452.envAt k g st.data
    have he : ∀ j < 39, gOf σNext env j = g j := fun j hj ↦ gOf_low (by decide) env hj
    have hr' : rnd (gOf σNext env) = rnd g + 1 := by
      show ((Sym.bin .add .W64 (.var 39) (.lit 1)).eval env).toNat = _
      rw [eval_inc, BitVec.toNat_add, BitVec.toNat_ofNat]
      show ((g 39).toNat + 1 % 2 ^ 64) % 2 ^ 64 = rnd g + 1
      unfold rnd at hrl' ⊢
      omega
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c460) (σ := σNext) (p := 7) (lim := L6')
      chk_452.2.2 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAlign_ok hx rfl rfl (by rw [he 21 (by omega)]; exact h21))
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h)) ?_, hr'⟩)
    unfold P460
    have e1 : rnd (gOf σNext env) - 1 = rnd g := by omega
    refine ⟨PB.congr he ⟨⟨⟨hB, hbuf.1.2.1, hm.df.trans hbuf.1.2.2⟩, hbuf.2⟩, h23, h24, h27, hrt1⟩,
      by rw [hr']; omega, by rw [hr']; omega, by rw [e1]; exact StU.congr he (hstu1 hstu), ?_⟩
    rw [e1, he 22 (by omega)]
    exact hseg1 hM hseg

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
