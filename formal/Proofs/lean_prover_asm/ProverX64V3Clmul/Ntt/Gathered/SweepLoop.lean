module

public import ProverX64V3Clmul.Ntt.Gathered.SweepCall
public import ProverAsm.Commit.X64.RunLayers.Driver.Layer

/-!
# `GatheredPass::run`'s closure: the inlined `run_layers` transforms the stage

The stage at `a`: `2^g` rows of `64` words, the sub-block `b` of layer `gp.layer`. The machine is, in turn:

- at the head of layer `L` (`RlLayer`): the target `T` is the model's `runLayersLoop` from `L` on the stage;
- in a sweep of radix `2^r`, its closure's captures in the frame, at block `j` with the first `n` blocks swept
  (`RlBlk`);
- at the end (`RlFin`): the stage holds `T`.

`layer_step`, `blk_call`, `blk_back` are the steps; `rl_loop` is the whole, up to a stop.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt ProverAsm.Commit.X64.RunLayers
open ProverAsm.Commit.X64.RunLayers.Driver (radSym_eval shl_ofNat nbOf nbOf_small)
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-- The offsets above RSP the inlined `run_layers` writes. -/
def rlSl : List Nat := 136 :: 336 :: slotR

/-- **The three closures' contracts**, at the calls' stack. -/
structure RlSpecs [Host] (Sc : Nat) : Prop where
  oct : OctSpec (rlLbl 3) Sc
  quad : QuadSpec (rlLbl 2) Sc
  lone : LoneSpec (rlLbl 1) Sc

/-- What the sweeps keep: the claim, the registers, the frame's words, the bytes off the frame's slots and the lines. -/
structure RlAll [Host] (x : GCtx) (D : Nat → Nat → Prop) (l : BitVec 64 × Nat) (len : Nat) (a : BitVec 64) (b L : Nat)
    (d0 : DataMem) (d : MachineData) : Prop where
  run : x.RunG D l len GCtx.busy d
  rsp : reg d .rsp = x.F
  r12 : reg d .r12 = x.ntt
  r14 : reg d .r14 = w64 x.rlTop
  rbp : reg d .rbp = w64 x.gp.layer
  r15 : reg d .r15 = x.pass
  base : ∀ p ∈ x.baseV a b L, Wd d.dmem (x.F + w64 p.1) p.2
  same : SameOutside d0 d.dmem fun p ↦ StkB x.F x.Sc rlSl p ∨ InRange (lineBlock l).1 (lineBlock l).2 p
  kept : Kept d0 d.dmem

/-- The target is the model's loop from layer `L` on `X`. -/
def RlT (x : GCtx) (b : Nat) (T : ProverAsm.Model.Ntt.Buf) (f L : Nat) (X : ProverAsm.Model.Ntt.Buf) : Prop :=
  ∀ q < 2 ^ x.gp.g, ∀ u < 64,
    T q u = runLayersLoop (AdditiveNtt.standard x.gp.D) x.rlTop x.gp.layer b none f L X X q u

/-- The model's sweep of the stage. -/
abbrev rlSw (x : GCtx) (b L : Nat) (X : ProverAsm.Model.Ntt.Buf) : ProverAsm.Model.Ntt.Buf :=
  sweep (AdditiveNtt.standard x.gp.D) x.rlTop x.gp.layer b L X

/-- **At layer `L`'s head.** -/
structure RlLayer [Host] (x : GCtx) (D : Nat → Nat → Prop) (l : BitVec 64 × Nat) (len : Nat) (a : BitVec 64) (b : Nat)
    (T : ProverAsm.Model.Ntt.Buf) (d0 : DataMem) (L : Nat) (d : MachineData) : Prop
    extends RlAll x D l len a b L d0 d where
  lo : x.gp.layer ≤ L
  hi : L < x.rlTop
  rax : reg d .rax = w64 L
  eff : ∃ f, x.rlTop - L ≤ f ∧ RlT x b T f L (bufAt d.dmem a 64)

/-- **In the sweep of layer `L`**, at block `j`, the first `n` swept. -/
structure RlBlk [Host] (x : GCtx) (D : Nat → Nat → Prop) (l : BitVec 64 × Nat) (len : Nat) (a : BitVec 64) (b : Nat)
    (T : ProverAsm.Model.Ntt.Buf) (d0 : DataMem) (r L j n : Nat) (d : MachineData) : Prop
    extends RlAll x D l len a b L d0 d where
  lo : x.gp.layer ≤ L
  hi : L < x.rlTop
  rad : radixLayers (x.rlTop - L) = r
  jlt : j < 2 ^ (L - x.gp.layer)
  rbx : reg d .rbx = w64 j
  r13 : reg d .r13 = w64 (2 ^ (L - x.gp.layer))
  slots : ∀ p ∈ slotR.zip (x.slotV r a L), Wd d.dmem (x.F + w64 p.1) p.2
  eff : ∃ X f, x.rlTop - (L + r) ≤ f ∧ RlT x b T f (L + r) (rlSw x b L X) ∧
    Swept d.dmem a 64 (2 ^ x.gp.g) (2 ^ (x.rlTop - L)) (fun q ↦ decide (q < n)) (rlSw x b L X) X

/-- **The end.** -/
structure RlFin [Host] (x : GCtx) (D : Nat → Nat → Prop) (l : BitVec 64 × Nat) (len : Nat) (a : BitVec 64)
    (T : ProverAsm.Model.Ntt.Buf) (d0 : DataMem) (d : MachineData) : Prop where
  run : x.RunG D l len GCtx.busy d
  rsp : reg d .rsp = x.F
  r12 : reg d .r12 = x.ntt
  r15 : reg d .r15 = x.pass
  same : SameOutside d0 d.dmem fun p ↦ StkB x.F x.Sc rlSl p ∨ InRange (lineBlock l).1 (lineBlock l).2 p
  kept : Kept d0 d.dmem
  eff : ∀ q < 2 ^ x.gp.g, ∀ u < 64, T q u = bufAt d.dmem a 64 q u

/-- The environment of the walks: the frame from the return address's slot. -/
def rlE [Kraken.Labels] (x : GCtx) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(x.F - 8#64, rlN)] (ret := ret)

end

public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-- A smaller set of spills. -/
theorem StkB.mono {F : BitVec 64} {Sc : Nat} {sl sl' : List Nat} (h : ∀ s ∈ sl, s ∈ sl') {p : BitVec 64}
    (hp : StkB F Sc sl p) : StkB F Sc sl' p := hp.imp_right fun ⟨s, hs, h'⟩ ↦ ⟨s, h s hs, h'⟩

/-- **The values a layer's head computes**, in an environment `E` with the head's registers and words. -/
theorem layer_vals {x : GCtx} [Kraken.Labels] {E : Env} {a : BitVec 64} {L r : Nat} (hdim : x.rlTop ≤ 63)
    (hlo : x.gp.layer ≤ L)
    (hhi : L < x.rlTop) (hlt : 8 * (2 ^ x.gp.g * 64) < 2 ^ 64) (h14 : (Sym.reg .r14).eval E = w64 x.rlTop)
    (hax : (Sym.reg .rax).eval E = w64 L) (hbp : (Sym.reg .rbp).eval E = w64 x.gp.layer) :
    radS.eval E = w64 (radixLayers (x.rlTop - L)) ∧ nbR.eval E = w64 (2 ^ (L - x.gp.layer)) ∧
      ((Sym.reg .r12).eval E = x.ntt → (Sym.load 0 56 8).eval E = a →
        (Sym.load 0 80 8).eval E = w64 (2 ^ x.gp.g * 64) → (Sym.load 0 232 8).eval E = w64 64 →
        (∀ o : Nat, (Sym.ptr 0 (o + 8 : Nat)).eval E = x.F + w64 o) → r ≤ x.rlTop - L → r ∈ [1, 2, 3] →
        (slotS r).map (·.eval E) = x.slotV r a L) := by
  have hg : x.rlTop - L ≤ x.gp.g := by unfold GCtx.rlTop; omega
  have hpow : ∀ s ≤ 63, 2 ^ s < 2 ^ 64 := fun s hs ↦ Nat.pow_lt_pow_right (by decide) (by omega)
  have eL : leftR.eval E = w64 (x.rlTop - L) := by
    show (Sym.bin .sub .W64 (.reg .r14) (.reg .rax)).eval E = _
    rw [ev_sub, h14, hax, ofNat_sub (by omega) (by omega)]
  have eN : nbR.eval E = w64 (2 ^ (L - x.gp.layer)) := by
    show nbOf ((Sym.reg .rax).eval E) ((Sym.reg .rbp).eval E) = _
    rw [hax, hbp]
    exact nbOf_small ⟨L, by omega⟩ ⟨x.gp.layer, by omega⟩ hlo
  refine ⟨radSym_eval E eL (by omega), eN, fun hself hbuf hlen hn p hrl hr ↦ ?_⟩
  have eY : (Sym.bin .shl .W64 (.load 0 232 8) leftR).eval E = w64 (x.rlY L) := by
    show BinOp.apply .shl .W64 ((Sym.load 0 232 8).eval E) (leftR.eval E) = _
    have hp2 : 2 ^ (x.rlTop - L) ≤ 2 ^ x.gp.g := Nat.pow_le_pow_right (by decide) hg
    rw [hn, eL, shl_ofNat (by omega) (by omega)]
    rfl
  have hr3 : r ≤ 3 := by simp at hr; omega
  have eS : (Sym.bin .shr .W64 (.bin .shl .W64 (.lit 1) leftR) (.lit r)).eval E = w64 (2 ^ (x.rlTop - L - r)) := by
    show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (w64 1) (leftR.eval E)) (w64 r) = _
    have hp1 := hpow (x.rlTop - L) (by omega)
    rw [eL, shl_ofNat (by omega) (by rw [Nat.one_mul]; exact hp1), Nat.one_mul, shr64 _ _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp1,
      Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide), Nat.mod_eq_of_lt (hpow _ (by omega))]
  have p136 : (Sym.ptr 0 144).eval E = _ := p 136
  have p352 : (Sym.ptr 0 360).eval E = _ := p 352
  have p256 : (Sym.ptr 0 264).eval E = _ := p 256
  have p336 : (Sym.ptr 0 344).eval E = _ := p 336
  have p200 : (Sym.ptr 0 208).eval E = _ := p 200
  have p224 : (Sym.ptr 0 232).eval E = _ := p 224
  have p440 : (Sym.ptr 0 448).eval E = _ := p 440
  have p448 : (Sym.ptr 0 456).eval E = _ := p 448
  unfold slotS GCtx.slotV
  rw [List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [List.map_cons, List.map_nil, eN, eY, eS, p440, p448]
  · unfold capS GCtx.capV
    dsimp only
    split_ifs <;> simp only [List.map_cons, List.map_nil, hself, p136, p352, p256, p336, hbuf, hlen, p200, p224]

/-- **The values the code computes after a call**, in an environment `E` with the loop's registers and words. -/
theorem back_vals {x : GCtx} [Kraken.Labels] {E : Env} {L r j : Nat} (hdim : x.rlTop ≤ 63)
    (hj : j < 2 ^ (L - x.gp.layer))
    (hr : L + r ≤ x.rlTop) (hbx : (Sym.reg .rbx).eval E = w64 j)
    (h13 : (Sym.reg .r13).eval E = w64 (2 ^ (L - x.gp.layer))) (h14 : (Sym.reg .r14).eval E = w64 x.rlTop)
    (hL : (Sym.load 0 144 8).eval E = w64 L) :
    nextB.eval E = w64 (j + 1) ∧ moreB.eval E = decide (j + 1 < 2 ^ (L - x.gp.layer)) ∧
      (nextL r).eval E = w64 (L + r) ∧ (endL r).eval E = decide (x.rlTop ≤ L + r) := by
  have hpow : 2 ^ (L - x.gp.layer) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have eB : nextB.eval E = w64 (j + 1) := by
    show (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval E = _
    rw [ev_add, hbx, ev_lit, ← BitVec.ofNat_add]
  have eN : (nextL r).eval E = w64 (L + r) := by
    unfold nextL
    split_ifs with h1
    · rw [ev_add, hL, ev_lit, ← BitVec.ofNat_add, h1]
    · rw [ev_add, hL, ev_lit, ← BitVec.ofNat_add, Nat.add_comm]
  refine ⟨eB, ?_, eN, ?_⟩
  · show (!(SBool.cmp .eq .W64 (.reg .r13) nextB).eval E) = _
    rw [ev_eq, eB, h13]
    by_cases hc : j + 1 < 2 ^ (L - x.gp.layer)
    · rw [decide_eq_true hc, decide_eq_false fun he ↦ ?_]; · rfl
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rw [decide_eq_false hc, show j + 1 = 2 ^ (L - x.gp.layer) by omega, decide_eq_true rfl]; rfl
  · show (!(SBool.cmp .ult .W64 (nextL r) (.reg .r14)).eval E) = _
    rw [ev_ult, eN, h14, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    by_cases hc : x.rlTop ≤ L + r
    · rw [decide_eq_true hc, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hc, decide_eq_true (by omega)]; rfl

/-- **The radix the head's tests pick.** -/
theorem rad_of_conds [Kraken.Labels] {E : Env} {v r : Nat} (h : radS.eval E = w64 v) (h0 : 0 < v) (h3 : v ≤ 3)
    (hr : r ∈ [1, 2, 3]) (hc : CondsOk E (radC r)) : v = r := by
  have e : ∀ n ≤ 3, (SBool.cmp .eq .W64 radS (.lit n)).eval E = decide (v = n) := fun n hn ↦ by
    rw [ev_eq, h, ev_lit]
    exact decide_eq_decide.mpr ⟨fun he ↦ by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega, fun he ↦ by rw [he]⟩
  have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨c3, c2, -⟩ : (!(SBool.cmp .eq .W64 radS (.lit 3)).eval E) = true ∧
      (SBool.cmp .eq .W64 radS (.lit 2)).eval E = false ∧ True := hc
    rw [e3, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [e2, decide_eq_false_iff_not] at c2
    omega
  · obtain ⟨c2, -⟩ : (SBool.cmp .eq .W64 radS (.lit 2)).eval E = true ∧ True := hc
    rw [e2] at c2
    exact of_decide_eq_true c2
  · obtain ⟨c3, -⟩ : (!(SBool.cmp .eq .W64 radS (.lit 3)).eval E) = false ∧
      (SBool.cmp .eq .W64 radS (.lit 2)).eval E = false ∧ True := hc
    rw [e3, Bool.not_eq_false', decide_eq_true_iff] at c3
    exact c3

section
variable [Host] {x : GCtx} (hx : x.Ok) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len : Nat} {a : BitVec 64}
  {b L : Nat} {T : ProverAsm.Model.Ntt.Buf} {d0 : DataMem}
include hx

/-- A word of the frame off the spills `sl` is kept by a run that writes them, the calls' stack and the lines. -/
theorem frame_keep {f : Nat} {d d' : MachineData} (hr : RtIn x.scr d l len f) {sl : List Nat}
    (hsl : ∀ s ∈ sl, s + 64 ≤ 560)
    (hs : SameOutside d.dmem d'.dmem fun p ↦ StkB x.F x.Sc sl p ∨ InRange (lineBlock l).1 (lineBlock l).2 p)
    {o : Nat} {v : BitVec 64} (ho : o + 64 ≤ 560) (hd : ∀ s ∈ sl, o + 8 ≤ s ∨ s + 8 ≤ o)
    (h : Wd d.dmem (x.F + w64 o) v) : Wd d'.dmem (x.F + w64 o) v := by
  refine h.mono hs fun i hi hp ↦ ?_
  have hF := hx.F_toNat; have hS := hx.S_le; have hsc := hx.sc
  obtain ⟨e1, e2⟩ := hx.F_add (i := o + i) (by omega)
  rw [NativeRustcX64.Sym.addr_add] at hp
  rcases hp with (hp | ⟨s, hs', hp⟩) | hp
  · rw [hx.callStk_iff, e2] at hp; omega
  · have h1 := hsl s hs'; have h2 := hd s hs'
    have e := (hx.F_add (i := s) (by omega)).2
    have := hx.rsp_lt
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e2] at hp
    omega
  · exact hx.line_scratch hr hp (by rw [e1]; exact (hx.frameByte (by omega)).2)

/-- **The walks' environment** is well-formed and matches `rlS`. -/
theorem rl_env {f : Nat} {d : MachineData} (hrun : x.RunG D l len f d) (hrsp : reg d .rsp = x.F) (ret : BitVec 64) :
    (rlE x d ret).WFRo ∧ Match (rlE x d ret) rlS d := by
  have hF := hx.F_toNat; have hS := hx.S_le; have hsc := hx.sc; have hr := hx.rsp_lt
  have e8 : x.F - 8#64 = x.fb + w64 48 := by
    unfold GCtx.F
    rw [BitVec.sub_eq_iff_eq_add, NativeRustcX64.Sym.addr_add x.fb 48 8]
  have e8' : (x.F - 8#64).toNat = x.F.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨Env.wf_of_ro ⟨⟨fun i hi ↦ ?_, by show (x.F - 8#64).toNat + rlN ≤ 2 ^ 64; unfold rlN; omega⟩, trivial⟩
    fun r r' b b' n n' _ hne h1 h2 ↦ ?_, match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial⟩
  · have hi' : i < 464 := hi
    rw [e8, NativeRustcX64.Sym.addr_add]
    exact hrun.kept _ (hx.stack_mapped (hx.frameByte (by omega)).2)
  · match r, r' with
    | 0, 0 => exact absurd rfl hne
    | 0, _ + 1 => cases h2
    | _ + 1, _ => cases h1
  · refine hrsp.trans ?_
    show _ = x.F - 8#64 + w64 8
    rw [BitVec.sub_add_cancel]

omit hx [Host] in
/-- A pointer of the walks' states. -/
theorem rl_ptr [Kraken.Labels] {d : MachineData} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 (o + 8 : Nat)).eval (rlE x d ret) = x.F + w64 o := by
  show x.F - 8#64 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, fr_add]

omit hx [Host] in
/-- A load of the walks. -/
theorem rl_load [Kraken.Labels] {d : MachineData} {ret v : BitVec 64} {o : Nat} (h : Wd d.dmem (x.F + w64 o) v) :
    (Sym.load 0 (o + 8) 8).eval (rlE x d ret) = v := by
  refine load_of_wd ?_
  show Wd d.dmem (x.F - 8#64 + w64 (o + 8)) v
  rw [fr_add]; exact h

/-- **The bytes a block of the walks writes.** -/
theorem rl_within {d d' : MachineData} {ret : BitVec 64} {S : SState} (hwf : (rlE x d ret).WFRo)
    (hm : Match (rlE x d ret) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {sl : List Nat}
    (hsl : ∀ s ∈ sl, s + 64 ≤ 560) (hl : ∀ p ∈ lim, p = (0, 0, 8) ∨ ∃ s ∈ sl, p = (0, s + 8, s + 16)) :
    SameOutside d.dmem d'.dmem (StkB x.F x.Sc sl) := by
  have hF := hx.F_toNat; have hS := hx.S_le; have hsc := hx.sc; have hr := hx.rsp_lt
  have e8 : (x.F - 8#64).toNat = x.F.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine (hm.sameOutside_within hwf hw).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  rcases hl q hq with rfl | ⟨s, hs, rfl⟩ <;> cases hb <;> dsimp only at h1 h2 <;> rw [e8] at h1 h2
  · refine .inl (hx.callStk_iff.mpr ?_)
    omega
  · have h' := hsl s hs
    have e := (hx.F_add (i := s) (by omega)).2
    refine .inr ⟨s, hs, ?_⟩
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e]
    omega

omit hx in
/-- A word a block of the walks writes. -/
theorem rl_put {d d' : MachineData} {ret : BitVec 64} {S : SState} (hm : Match (rlE x d ret) S d') {o : Nat} {v : Sym}
    (ho : o + 16 ≤ rlN) (h : putAt S o v = true) : Wd d'.dmem (x.F + w64 o) (v.eval (rlE x d ret)) := fun t ht ↦ by
  simp only [putAt, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hb := hm.bytesAt_write (r := 0) (o := o + 8) (n := 8) (v := v) rfl (by omega) h t (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [fr_add] at hb
  exact hb

/-- The stage's words are kept by a block that writes the frame. -/
theorem stage_keep {f N : Nat} {d d' : MachineData} (hr : RtIn x.scr d l len f) (hb : Bf l d.dmem a N) {sl : List Nat}
    (hsl : ∀ s ∈ sl, s + 64 ≤ 560) (hs : SameOutside d.dmem d'.dmem (StkB x.F x.Sc sl)) {q u : Nat}
    (hq : q * 64 + u < N) : bufAt d'.dmem a 64 q u = bufAt d.dmem a 64 q u := by
  refine bufAt_frame hs fun i hi hp ↦ ?_
  rw [NativeRustcX64.Sym.addr_add] at hp
  exact hx.bf_stkB hr hb hsl _ (by omega) hp

/-- **A block of the walks that writes the frame's slots `sl`** keeps the sweeps' facts, given the words it changes. -/
theorem RlAll.step {d d' : MachineData} (h : RlAll x D l len a b L d0 d) {ret : BitVec 64} {S : SState}
    (hwf : (rlE x d ret).WFRo) (hm : Match (rlE x d ret) S d') {sl : List Nat} (hsl : ∀ s ∈ sl, s ∈ rlSl)
    (hs : SameOutside d.dmem d'.dmem (StkB x.F x.Sc sl)) (hrsp : reg d' .rsp = x.F)
    (hk : ∀ q ∈ rlKeep, reg d' q = reg d q) {L' : Nat} (hb : ∀ p ∈ x.baseV a b L', Wd d'.dmem (x.F + w64 p.1) p.2) :
    RlAll x D l len a b L' d0 d' := by
  have h560 : ∀ s ∈ rlSl, s + 64 ≤ 560 := by decide
  exact ⟨hx.runG_stack h.run (hm.kept_ro hwf) hs (fun p hp ↦ .inl (hx.stkB (fun s hs ↦ h560 s (hsl s hs)) hp))
      (hm.df.trans h.run.df), hrsp, (hk _ (by simp [rlKeep])).trans h.r12, (hk _ (by simp [rlKeep])).trans h.r14,
    (hk _ (by simp [rlKeep])).trans h.rbp, (hk _ (by simp [rlKeep])).trans h.r15, hb,
    (h.same.trans hs).mono fun p hp ↦ hp.elim id fun hp ↦ .inl (hp.mono hsl), h.kept.trans (hm.kept_ro hwf)⟩

variable {k : Nat} {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
  (C : RlCode code jt cuts)
include hp C

/-- **A layer's head**: to the sweep's loop, at its first block. -/
theorem layer_step (hbf : ∀ d : MachineData, x.RunG D l len GCtx.busy d → Bf l d.dmem a (2 ^ x.gp.g * 64))
    {st : MachineState} (h : RlLayer x D l len a b T d0 L st.data) (hpc : st.pc = Host.addrOf (k + 1029)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ r ∈ [1, 2, 3], st'.pc = Host.addrOf (k + rlHead r) ∧
      RlBlk x D l len a b T d0 r L 0 0 st'.data) st := by
  obtain ⟨lv, hw, hok⟩ := C.layer
  obtain ⟨hwf, hm⟩ := rl_env hx h.run h.rsp 0
  have hD : x.rlTop ≤ x.gp.D := hx.gpOk.layer_g
  have hdim := hx.geo.dim.2
  have hhi := h.hi; have hlo := h.lo
  have hB := hbf _ h.run
  have b0 := h.base
  have eAll := fun r ↦ layer_vals (E := rlE x st.data 0) (a := a) (x := x) (L := L) (r := r) (by omega) hlo hhi
    (hx.bf_lt h.run.rtIn hB) h.r14 h.rax h.rbp
  obtain ⟨eR, eN, -⟩ := eAll 1
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
  · obtain ⟨r, -, h'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hok lf hlf)
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h'
    rw [h'.1]; trivial
  obtain ⟨r, hr, h'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hok lf hlf)
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at h'
  obtain ⟨hs, hc, k1, k2, k3, k4, k5, k6⟩ := h'
  rw [hs] at hpc'
  rw [hc] at hc'
  have hrad : radixLayers (x.rlTop - L) = r :=
    rad_of_conds eR (radixLayers_pos _ (by omega)) (radixLayers_le_three _) hr hc'
  have hSl : SameOutside st.data.dmem st'.data.dmem (StkB x.F x.Sc slotR) :=
    rl_within hx hwf hm' k6 (by decide) fun p hp ↦ by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
      exact .inr ⟨o, ho, rfl⟩
  have eVals := (eAll r).2.2 h.r12 (rl_load (o := 48) (b0 (48, a) (by simp [GCtx.baseV])))
    (rl_load (o := 72) (b0 (72, w64 (2 ^ x.gp.g * 64)) (by simp [GCtx.baseV])))
    (rl_load (o := 224) (b0 (224, w64 64) (by simp [GCtx.baseV]))) (fun o ↦ rl_ptr o) (hrad ▸ radixLayers_le _) hr
  have hstage : ∀ q < 2 ^ x.gp.g, ∀ u < 64, bufAt st'.data.dmem a 64 q u = bufAt st.data.dmem a 64 q u :=
    fun q hq u hu ↦ stage_keep hx h.run.rtIn hB (by decide) hSl (mul_add_lt hq hu)
  obtain ⟨f, hf, htgt⟩ := h.eff
  obtain ⟨f', hf', hnext⟩ := runLayersLoop_next (AdditiveNtt.standard x.gp.D) x.rlTop x.gp.layer b none h.hi hf
    (bufAt st.data.dmem a 64) (bufAt st.data.dmem a 64)
  rw [hrad] at hf' hnext
  refine ⟨r, hr, hpc', ⟨h.toRlAll.step hx hwf hm' (sl := slotR) (by decide) hSl ?_ (fun q hq ↦ hm'.regs q _ (k4 q hq))
    fun p hp ↦ ?_, hlo, hhi, hrad, Nat.two_pow_pos _, hm'.regs _ _ k2, (hm'.regs _ _ k3).trans eN, fun p hp ↦ ?_,
    bufAt st.data.dmem a 64, f', hf', fun q hq u hu ↦ by rw [htgt q hq u hu, hnext]; rfl, fun q hq u hu ↦ ?_⟩⟩
  · refine (hm'.regs _ _ k1).trans ((rl_ptr (x := x) 0).trans ?_)
    rw [show w64 0 = 0#64 from rfl, BitVec.add_zero]
  · have hdis : ∀ o ∈ [136, 336, 48, 72, 224, 440], o + 64 ≤ 560 ∧ ∀ s ∈ slotR, o + 8 ≤ s ∨ s + 8 ≤ o := by decide
    have ho : p.1 ∈ [136, 336, 48, 72, 224, 440] := List.mem_map_of_mem (f := Prod.fst) hp
    exact frame_keep hx h.run.rtIn (by decide) (hSl.mono fun _ h ↦ .inl h) (hdis _ ho).1 (hdis _ ho).2 (b0 p hp)
  · rw [← eVals, List.zip_map_right] at hp
    obtain ⟨⟨o, v⟩, hov, rfl⟩ := List.mem_map.mp hp
    have h464 : ∀ s ∈ slotR, s + 16 ≤ rlN := by decide
    exact rl_put hm' (h464 _ (List.of_mem_zip hov).1) (k5 _ hov)
  · rw [hstage q hq u hu]
    simp

/-- **A block's call**: the block swept, or a stop. -/
theorem blk_call (hbf : ∀ d : MachineData, x.RunG D l len GCtx.busy d → Bf l d.dmem a (2 ^ x.gp.g * 64))
    (hspec : RlSpecs x.Sc) (hbl : b < 2 ^ x.gp.layer) {r j : Nat} (hr : r ∈ [1, 2, 3])
    {st : MachineState} (h : RlBlk x D l len a b T d0 r L j j st.data) (hpc : st.pc = Host.addrOf (k + rlHead r)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + rlRet r) ∧
      RlBlk x D l len a b T d0 r L j (j + 1) st'.data) ∨ AtStop st') st := by
  obtain ⟨lv, hw, hok⟩ := C.blk r hr
  let ret : BitVec 64 := (Host.addrOf (k + rlRet r)).toBitVec
  obtain ⟨hwf, hm⟩ := rl_env hx h.run h.rsp ret
  have hB := hbf _ h.run
  have hlt := hx.bf_lt h.run.rtIn hB
  have hhi := h.hi; have hlo := h.lo
  have hF := hx.F_toNat; have hS := hx.S_le; have hsc := hx.sc
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm', _, hpc'⟩ ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at this
    rw [this.1]; rfl
  have hok := List.all_eq_true.mp hok lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at hok
  obtain ⟨hs, k1, k2, k3, k4, k5⟩ := hok
  rw [hs] at hpc'
  have hSl : SameOutside st.data.dmem st1.data.dmem (StkB x.F x.Sc []) :=
    rl_within hx hwf hm' k5 GCtx.nil_slots fun p hp ↦ .inl (List.mem_singleton.mp hp)
  have hrun1 := hx.runG_stack h.run (hm'.kept_ro hwf) hSl (fun p hp ↦ .inl (hx.stkB GCtx.nil_slots hp))
    (hm'.df.trans h.run.df)
  have hsp1 : rspOf st1.data = x.F - 8#64 := by
    refine (hm'.regs _ _ k3).trans ?_
    show x.F - 8#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hk1 : ∀ q ∈ [Reg64.rbx, .r13] ++ rlKeep, reg st1.data q = reg st.data q := fun q hq ↦ hm'.regs q _ (k4 q hq)
  have hwords : ∀ p ∈ x.baseV a b L ++ slotR.zip (x.slotV r a L), p.1 + 64 ≤ 560 := fun p hp ↦ by
    have h1 : ∀ o ∈ [136, 336, 48, 72, 224, 440], o + 64 ≤ 560 := by decide
    have h2 : ∀ o ∈ slotR, o + 64 ≤ 560 := by decide
    rcases List.mem_append.mp hp with hp | hp
    · exact h1 _ (List.mem_map_of_mem (f := Prod.fst) hp)
    · exact h2 _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1
  have hW0 : x.RlWords r a b L st.data.dmem := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact h.base p hp
    · exact h.slots p hp
  have hW1 : x.RlWords r a b L st1.data.dmem := fun p hp ↦ frame_keep hx h.run.rtIn GCtx.nil_slots
    (hSl.mono fun _ h ↦ .inl h) (hwords p hp) (fun _ h ↦ absurd h List.not_mem_nil) (hW0 p hp)
  have hB1 := hbf _ hrun1
  have hrsi : reg st1.data .rsi = w64 j := (hm'.regs _ _ k2).trans h.rbx
  have hrdi : reg st1.data .rdi = x.F + w64 264 := (hm'.regs _ _ k1).trans (rl_ptr (x := x) 264)
  obtain ⟨m1, pc1⟩ := st1
  obtain ⟨hpc1, hret1⟩ := hpc'
  dsimp only at hpc1 hret1 hm' hSl hrun1 hsp1 hk1 hW1 hB1 hrsi hrdi
  subst hpc1
  refine (hx.sweep_call hrun1 hsp1 hB1 hlo h.jlt hbl hrdi hrsi hspec.oct hspec.quad hspec.lone hr h.rad hW1).mono
    fun st2 h2 ↦ h2.imp_left fun ⟨hpc2, hsp2, hso, hsv, hdf2, hsw⟩ ↦ ⟨hpc2.trans hret1, ?_⟩
  have hY : 0 < x.rlY L := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hfit : (j + 1) * x.rlY L ≤ 2 ^ x.gp.g * 64 := by
    rw [← (GCtx.rl_blocks hlo (Nat.le_of_lt hhi)).2]; exact Nat.mul_le_mul_right _ h.jlt
  have hbk : Bf l m1.dmem (x.rlBlk a L j) (x.rlY L) := hB1.sub hY (by rw [Nat.succ_mul] at hfit; exact hfit)
  have hSc : ∀ p, scratch m1 x.Sc p → StkB x.F x.Sc [] p := fun p hp ↦ .inl (by
    unfold scratch at hp
    rw [hsp1] at hp
    unfold CallStk InRange at *
    omega)
  have hso' : SameOutside m1.dmem st2.data.dmem fun p ↦ StkB x.F x.Sc [] p ∨
      InRange (lineBlock l).1 (lineBlock l).2 p := hso.mono fun p hp ↦ hp.elim (fun hp ↦ .inr (by
    obtain ⟨e, hu⟩ := inRange_base hp
    rw [← e]; exact hbk.line _ hu)) fun hp ↦ .inl (hSc p hp)
  have hrun2 := hx.runG_stack hrun1 hsv.2 hso' (fun p hp ↦ hp.imp_left (hx.stkB GCtx.nil_slots)) hdf2
  have hkeep : ∀ q ∈ [Reg64.rbx, .r13] ++ rlKeep, reg st2.data q = reg st.data q := fun q hq ↦ by
    have hcs : ∀ q ∈ [Reg64.rbx, .r13] ++ rlKeep, calleeSaved q = true := by decide
    exact (hsv.1 q (hcs q hq)).trans (hk1 q hq)
  have hW2 : x.RlWords r a b L st2.data.dmem := fun p hp ↦ frame_keep hx hrun1.rtIn GCtx.nil_slots hso' (hwords p hp)
    (fun _ h ↦ absurd h List.not_mem_nil) (hW1 p hp)
  have hstage1 : ∀ q < 2 ^ x.gp.g, ∀ u < 64, bufAt m1.dmem a 64 q u = bufAt st.data.dmem a 64 q u :=
    fun q hq u hu ↦ stage_keep hx h.run.rtIn hB GCtx.nil_slots hSl (mul_add_lt hq hu)
  obtain ⟨X, f, hf, htgt, hswp⟩ := h.eff
  have hblk := (GCtx.rl_blocks hlo (Nat.le_of_lt hhi)).1
  have hjR : (j + 1) * 2 ^ (x.rlTop - L) ≤ 2 ^ x.gp.g := by rw [← hblk]; exact Nat.mul_le_mul_right _ h.jlt
  have hswp1 : Swept m1.dmem a 64 (2 ^ x.gp.g) (2 ^ (x.rlTop - L)) (fun q ↦ decide (q < j)) (rlSw x b L X) X :=
    fun q hq u hu ↦ by rw [hstage1 q hq u hu]; exact hswp q hq u hu
  have hso2 := hso
  unfold GCtx.rlBlk GCtx.rlY at hso2
  rw [Nat.mul_comm 64] at hso2
  have hall : ∀ q ∈ [Reg64.r12, .r14, .rbp, .r15], reg st2.data q = reg st.data q := fun q hq ↦
    hkeep q (List.mem_append_right _ hq)
  refine ⟨⟨hrun2, hsp2.trans (by rw [hsp1, BitVec.sub_add_cancel]), (hall _ (by simp)).trans h.r12,
    (hall _ (by simp)).trans h.r14, (hall _ (by simp)).trans h.rbp, (hall _ (by simp)).trans h.r15,
    fun p hp ↦ hW2 p (List.mem_append_left _ hp),
    ((h.same.trans hSl).trans hso').mono fun p hp ↦ ?_, (h.kept.trans (hm'.kept_ro hwf)).trans hsv.2⟩, hlo, hhi, h.rad,
    h.jlt, (hkeep _ (by simp)).trans h.rbx, (hkeep _ (by simp)).trans h.r13,
    fun p hp ↦ hW2 p (List.mem_append_right _ hp), X, f, hf, htgt, hswp1.next (fun q hq hqj u hu ↦ ?_)
      fun q hq hqj u hu ↦ ?_⟩
  · have hm : ∀ {p}, StkB x.F x.Sc [] p → StkB x.F x.Sc rlSl p := fun hp ↦
      hp.mono fun _ h ↦ absurd h List.not_mem_nil
    rcases hp with (hp | hp) | hp
    · exact hp
    · exact .inl (hm hp)
    · exact hp.imp_left hm
  · refine (hsw q u hu hqj).trans ?_
    refine sweep_congr x.gp.D x.rlTop x.gp.layer b L hx.gpOk.layer_g hlo hhi _ _ q u fun q' hq' ↦ ?_
    have e : x.rlTop - L + (L - x.gp.layer) = x.gp.g := by unfold GCtx.rlTop at hhi ⊢; omega
    have hq2 : q' < 2 ^ x.gp.g := by
      have := lt_of_sameBlock (k := x.rlTop - L) (a := L - x.gp.layer) hq' (by rw [e]; exact hq)
      rwa [e] at this
    rw [hswp1 q' hq2 u hu]
    unfold SameBlock at hq'
    rw [hq', hqj]
    simp
  · refine bufAt_outside hso2 (by have := hB1.nw; unfold NoWrap at this; exact this) hjR (fun i hi hsci ↦ ?_) hq hu hqj
    exact hx.bf_stkB hrun1.rtIn hB1 GCtx.nil_slots i hi (hSc _ hsci)

/-- **After a call**: the next block, the next layer's head, or the end. -/
theorem blk_back (hbf : ∀ d : MachineData, x.RunG D l len GCtx.busy d → Bf l d.dmem a (2 ^ x.gp.g * 64))
    {r j : Nat} (hr : r ∈ [1, 2, 3])
    {st : MachineState} (h : RlBlk x D l len a b T d0 r L j (j + 1) st.data)
    (hpc : st.pc = Host.addrOf (k + rlRet r)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + rlHead r) ∧
      RlBlk x D l len a b T d0 r L (j + 1) (j + 1) st'.data) ∨ (st'.pc = Host.addrOf (k + 1029) ∧
        RlLayer x D l len a b T d0 (L + r) st'.data) ∨ (st'.pc = Host.addrOf (k + 1203) ∧
          RlFin x D l len a T d0 st'.data)) st := by
  obtain ⟨lv, hw, hok⟩ := C.back r hr
  obtain ⟨hwf, hm⟩ := rl_env hx h.run h.rsp 0
  have hB := hbf _ h.run
  have hhi := h.hi; have hlo := h.lo; have hj := h.jlt
  have hD : x.rlTop ≤ x.gp.D := hx.gpOk.layer_g
  have hdim := hx.geo.dim.2
  have hrle : r ≤ x.rlTop - L := h.rad ▸ radixLayers_le _
  have hr0 : 0 < r := h.rad ▸ radixLayers_pos _ (by omega)
  obtain ⟨eB, eM, eN, eE⟩ := back_vals (E := rlE x st.data 0) (x := x) (L := L) (r := r) (j := j) (by omega) hj
    (by omega)
    h.rbx h.r13 h.r14 (rl_load (o := 136) (h.base (136, w64 L) (by simp [GCtx.baseV])))
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.or_eq_true, List.any_eq_true] at this
    rcases this.2.2 with h' | ⟨b, -, h'⟩ <;> rw [h'.2.1] <;> trivial
  have hok := List.all_eq_true.mp hok lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at hok
  obtain ⟨k1, k2, k3⟩ := hok
  have hrsp : reg st'.data .rsp = x.F := by
    refine (hm'.regs _ _ k1).trans ((rl_ptr (x := x) 0).trans ?_)
    rw [show w64 0 = 0#64 from rfl, BitVec.add_zero]
  have hk : ∀ q ∈ rlKeep, reg st'.data q = reg st.data q := fun q hq ↦ hm'.regs q _ (k2 q hq)
  rcases k3 with ⟨c, s, hmem, q1, q2⟩ | ⟨v, -, c, s, q1, q2, q3, q4⟩
  · rw [c] at hc'
    rw [s] at hpc'
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hSl : SameOutside st.data.dmem st'.data.dmem (StkB x.F x.Sc []) := fun p _ ↦ by rw [hd]
    have hj1 : j + 1 < 2 ^ (L - x.gp.layer) := of_decide_eq_true (eM.symm.trans hc'.1)
    refine .inl ⟨hpc', ⟨h.toRlAll.step hx hwf hm' (sl := []) (fun _ h ↦ absurd h List.not_mem_nil) hSl hrsp hk
      (by rw [hd]; exact h.base), hlo, hhi, h.rad, hj1, (hm'.regs _ _ q1).trans eB, (hm'.regs _ _ q2).trans h.r13,
      by rw [hd]; exact h.slots, by rw [hd]; exact h.eff⟩⟩
  · rw [c] at hc'
    rw [s] at hpc'
    have hSl : SameOutside st.data.dmem st'.data.dmem (StkB x.F x.Sc [136, 336]) :=
      rl_within hx hwf hm' q4 (by decide) fun p hp ↦ .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨136, by decide, rfl⟩
        · exact ⟨336, by decide, rfl⟩)
    have hbase : ∀ p ∈ x.baseV a b (L + r), Wd st'.data.dmem (x.F + w64 p.1) p.2 := fun p hp ↦ by
      have hkp : ∀ {o v}, o ∈ [48, 72, 224, 440] → (o, v) ∈ x.baseV a b L → Wd st'.data.dmem (x.F + w64 o) v :=
        fun {o v} ho hb ↦ by
          have hdis : ∀ o ∈ [48, 72, 224, 440], o + 64 ≤ 560 ∧ ∀ s ∈ [136, 336], o + 8 ≤ s ∨ s + 8 ≤ o := by decide
          exact frame_keep hx h.run.rtIn (by decide) (hSl.mono fun _ h ↦ .inl h) (hdis _ ho).1 (hdis _ ho).2
            (h.base _ hb)
      simp only [GCtx.baseV, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← eN]; exact rl_put (o := 136) hm' (by decide) q2
      · exact rl_put (o := 336) hm' (by decide) q3
      · exact hkp (o := 48) (by decide) (by simp [GCtx.baseV])
      · exact hkp (o := 72) (by decide) (by simp [GCtx.baseV])
      · exact hkp (o := 224) (by decide) (by simp [GCtx.baseV])
      · exact hkp (o := 440) (by decide) (by simp [GCtx.baseV])
    have hall := h.toRlAll.step hx hwf hm' (sl := [136, 336]) (by decide) hSl hrsp hk hbase
    have hj1 : j + 1 = 2 ^ (L - x.gp.layer) := by
      have := of_decide_eq_false (eM.symm.trans hc'.2.1); omega
    obtain ⟨X, f, hf, htgt, hswp⟩ := h.eff
    have hstage : ∀ q < 2 ^ x.gp.g, ∀ u < 64, bufAt st'.data.dmem a 64 q u = rlSw x b L X q u := fun q hq u hu ↦ by
      rw [stage_keep hx h.run.rtIn hB (by decide) hSl (mul_add_lt hq hu)]
      rw [hj1, ← (GCtx.rl_blocks hlo (Nat.le_of_lt hhi)).1] at hswp
      exact hswp.all q (by rw [(GCtx.rl_blocks hlo (Nat.le_of_lt hhi)).1]; exact hq) u hu
    have hend : decide (x.rlTop ≤ L + r) = v := eE.symm.trans hc'.1
    cases v with
    | true =>
      have hge := of_decide_eq_true hend
      refine .inr (.inr ⟨hpc', hall.run, hrsp, hall.r12, hall.r15, hall.same, hall.kept, fun q hq u hu ↦ ?_⟩)
      rw [htgt q hq u hu, runLayersLoop_stop _ _ _ _ _ hge, hstage q hq u hu]
    | false =>
      have hlt := of_decide_eq_false hend
      refine .inr (.inl ⟨hpc', hall, by omega, by omega, (hm'.regs _ _ q1).trans eN, f, hf, fun q hq u hu ↦ ?_⟩)
      rw [htgt q hq u hu]
      refine runLayersLoop_congr x.gp.D x.rlTop x.gp.layer b hD none 64 f _ _ _ _ _ (by omega)
        (fun q' hq' u' hu' ↦ ?_) q (by rw [show x.rlTop - x.gp.layer = x.gp.g by unfold GCtx.rlTop; omega]; exact hq)
        u hu
      rw [show x.rlTop - x.gp.layer = x.gp.g by unfold GCtx.rlTop; omega] at hq'
      rw [hstage q' hq' u' hu']
      exact ⟨rfl, rfl⟩

/-- **The inlined `run_layers`** from a layer's head to its end, or a stop: `m` layers and blocks to go at most. -/
theorem rl_loop (hbf : ∀ d : MachineData, x.RunG D l len GCtx.busy d → Bf l d.dmem a (2 ^ x.gp.g * 64))
    (hspec : RlSpecs x.Sc) (hbl : b < 2 ^ x.gp.layer) : ∀ (m L : Nat) (st : MachineState), x.rlTop - L ≤ m →
      RlLayer x D l len a b T d0 L st.data → st.pc = Host.addrOf (k + 1029) →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1203) ∧
        RlFin x D l len a T d0 st'.data) ∨ AtStop st') st
  | 0, L, _, hm, h, _ => absurd h.hi (by omega)
  | m + 1, L, st, hm, h, hpc => by
    have blocks : ∀ (n j r : Nat) (s : MachineState), r ∈ [1, 2, 3] → 2 ^ (L - x.gp.layer) - j ≤ n →
        RlBlk x D l len a b T d0 r L j j s.data → s.pc = Host.addrOf (k + rlHead r) →
        Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1203) ∧
          RlFin x D l len a T d0 st'.data) ∨ AtStop st') s := by
      intro n
      induction n with
      | zero => intro j r s _ hn h _; exact absurd h.jlt (by omega)
      | succ n ih =>
        intro j r s hr hn h hpc
        refine (blk_call hx hp C hbf hspec hbl hr h hpc).bind fun s1 h1 ↦ ?_
        rcases h1 with ⟨hpc1, h1⟩ | h1
        · refine (blk_back hx hp C hbf hr h1 hpc1).bind fun s2 h2 ↦ ?_
          rcases h2 with ⟨hpc2, h2⟩ | ⟨hpc2, h2⟩ | h2
          · exact ih (j + 1) r s2 hr (by omega) h2 hpc2
          · have hr0 : 0 < r := h.rad ▸ radixLayers_pos _ (by have := h.hi; omega)
            exact rl_loop hbf hspec hbl m (L + r) s2 (by omega) h2 hpc2
          · exact .done _ (.inl h2)
        · exact .done _ (.inr h1)
    exact (layer_step hx hp C hbf h hpc).bind fun s ⟨r, hr, hpc', h'⟩ ↦ blocks _ 0 r s hr (Nat.le_refl _) h' hpc'

end

end

end ProverX64V3Clmul.Ntt.Gathered
