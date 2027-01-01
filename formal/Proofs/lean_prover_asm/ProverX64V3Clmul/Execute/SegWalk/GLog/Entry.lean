module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Tail
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheProbe

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): a copy's lookups

Every copy starts the same way, up to registers: the key's home slot past its bounds check, then
the shared index's probe (`index_entry`, by `idx_probe`); on a miss, the cache's test of its items
and then its probe (`cache_entry`, by `cache_probe`). Each ends at a hit (the copy's own leaves,
the exponent in the slot's or the bucket's `8`) or at the next step.

`RegsAt E env ks m`: the registers `ks` of `m` are what the leaf state `E` says, in `env` (a
walk's start); it carries a copy's registers from its entry walk to its later cuts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Hints.FindProof (Co kOf)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf)
open ProverX64V3Clmul.Execute.WalkMem.Spread (xL)
open ProverAsm.Runtime.HashTable (h2)
open ProverX64V3Clmul.Pool.Fixups (vbyte)
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in)
open LeanVM.Parameters (K)

@[expose] public section

/-- **The registers `ks` of `m` as the leaf state `E` has them**, in `env`. -/
def RegsAt [Kraken.Labels] (E : SState) (env : Env) (ks : List Reg64) (m : MachineData) : Prop :=
  ∀ r ∈ ks, ∀ v, E.reg r = some v → reg m r = v.eval env

/-- The cache has no items (the segment's `216`). -/
def emptyC : SBool := .cmp .eq .W64 (.load 1 216 8) (.lit 0)

/-- The `u32` `x` below `MAX_CELLS` (`cmpl $268435456; jb`). -/
def ltC (x : Sym) : SBool := .cmp .ult .W32 x (.lit 268435456)

/-- The `u32` `x` not below `MAX_CELLS` (`cmpl $268435456; jae`). -/
def geC (x : Sym) : SBool := (ltC x).not

/-- The `u32` `x` at most `MAX_CELLS - 1` (`cmpl $268435455; jbe`). -/
def leC (x : Sym) : SBool :=
  (SBool.cmp .ult .W32 x (.lit 268435455)).or (.cmp .eq .W32 x (.lit 268435455))

/-- The `u32` `x` past `MAX_CELLS - 1` (`cmpl $268435455; ja`). -/
def gtC (x : Sym) : SBool :=
  (SBool.cmp .ult .W32 x (.lit 268435455)).not.and (SBool.cmp .eq .W32 x (.lit 268435455)).not

end

public section

/-- A key's lane, as the probe's `kOf` reads it. -/
theorem kOf_lane (x : K) : kOf x.lane.toBitVec = x := by
  cases x; rfl

theorem leC_core (e : Nat) :
    (decide (e < 268435455) || decide (e = 268435455)) = decide (e < 268435456) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

variable [Kraken.Labels]

section
variable {env : Env} {x : Sym} {e : Nat}

/-- `ltC`, of the `u32` `e`. -/
theorem ltC_eval (hx : x.eval env = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    (ltC x).eval env = decide (e < 268435456) := by
  show CmpOp.apply .ult .W32 (x.eval env) (BitVec.ofNat 64 268435456) = _
  rw [hx, LoopEnv.ult32_apply, LoopEnv.toNat_ofNat64 (by omega), Nat.mod_eq_of_lt he]
  rfl

/-- `geC`, of the `u32` `e`. -/
theorem geC_eval (hx : x.eval env = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    (geC x).eval env = !decide (e < 268435456) := by
  show (!(ltC x).eval env) = _
  rw [ltC_eval hx he]

/-- `leC`, of the `u32` `e`. -/
theorem leC_eval (hx : x.eval env = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    (leC x).eval env = decide (e < 268435456) := by
  show (CmpOp.apply .ult .W32 (x.eval env) (BitVec.ofNat 64 268435455) ||
    CmpOp.apply .eq .W32 (x.eval env) (BitVec.ofNat 64 268435455)) = _
  rw [hx, LoopEnv.ult32_apply, LoopEnv.eq32_apply, LoopEnv.toNat_ofNat64 (by omega),
    Nat.mod_eq_of_lt he]
  exact leC_core e

/-- `gtC`, of the `u32` `e`. -/
theorem gtC_eval (hx : x.eval env = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    (gtC x).eval env = !decide (e < 268435456) := by
  show ((!CmpOp.apply .ult .W32 (x.eval env) (BitVec.ofNat 64 268435455)) &&
    !CmpOp.apply .eq .W32 (x.eval env) (BitVec.ofNat 64 268435455)) = _
  rw [← Bool.not_or]
  exact congrArg (!·) (leC_eval hx he)

end

/-- **`RegsAt` from a match**: the leaf's machine has the registers its state says. -/
theorem RegsAt.of_match {env : Env} {E : SState} {m : MachineData} {ks : List Reg64}
    (hm : Match env E m) : RegsAt E env ks m := fun r _ v hv ↦ hm.regs r v hv

/-- `RegsAt` carries over registers kept. -/
theorem RegsAt.trans {env : Env} {E : SState} {m m' : MachineData} {ks : List Reg64}
    (h : RegsAt E env ks m) (hk : ∀ r ∈ ks, reg m' r = reg m r) : RegsAt E env ks m' :=
  fun r hr v hv ↦ (hk r hr).trans (h r hr v hv)

end

public section

variable [Host] {E : RunCfg} {k : Nat} {z : HCtx}

/-- **The shared index**, from a copy's entry `iE` (the walk's state `SE` matching the entry
machine `z.m0` in the regions `ex`, which the run may read, the key `kE` there `x`'s lane): the home slot past its bounds
check (the entry walk, to the tag test `iT` with `E1`), then the probe (`idx_probe`). `x` found
with exponent `e`, at a leaf of `fs` from a machine `m` of the loop; or not found, at `iM`. The
machine as at the entry (`GI`), the registers `ks` as `E1` has them. -/
theorem index_entry (hpl : Placed code k) (hR : E.Ok) (hI : HIn E z) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {x : K}
    {jt : List (Nat × Nat)} {cuts : List Nat} {iE iT iL iM : Nat} {ex : List Region}
    {SE E0 E1 : SState} {kE kS : Sym} {tR iR sR nR mR pR : Reg64} {ks : List Reg64}
    {fs : List Leaf} {ST0 ST1 ST2 SL0 SL3 : SState}
    (hexR : ∀ e ∈ ex, ∀ i < e.2, E.Rd z.m0.dmem (e.1 + BitVec.ofNat 64 i))
    (hwfE : (genv z z.m0 ex 0).WFRo) (hmE : Match (genv z z.m0 ex 0) SE z.m0)
    (hkE : kE.eval (genv z z.m0 ex 0) = x.lane.toBitVec)
    (hwE : run code jt cuts iE SE = some
      [⟨[(boundAt 2 40 64 kE, true)], E0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 kE, false)], E1, .at iT⟩])
    (hE1 : E1.mem = [] ∧ E1.reg .rsp = some (.ptr 0 8) ∧ E1.reg .rax = some (.ptr 2 0) ∧
      E1.reg mR = some (maskAt 2 40) ∧ E1.reg nR = some (.load 2 40 8) ∧
      E1.reg sR = some (shAt 2 40 kE) ∧ E1.reg iR = some (homeAt 2 40 kE) ∧
      E1.reg tR = some (.load 2 56 8))
    (hwT : run code jt cuts iT (sTag tR iR) = some
      [⟨[(clearAt 3 sR, true)], ST0, .at iM⟩,
       ⟨[(zeroAt nR, true), (clearAt 3 sR, false)], ST1, .at 10649⟩,
       ⟨[(zeroAt nR, false), (clearAt 3 sR, false)], ST2, .at iL⟩])
    (hwL : run code jt cuts iL (sSlot pR iR) = some
      (⟨[(emptyAt 3, true)], SL0, .at iM⟩ :: fs ++
        [⟨[(keyAt 3 kS, false), (emptyAt 3, false)], SL3, .at iL⟩]))
    (hfs : ∀ lf ∈ fs, (keyAt 3 kS, true) ∈ lf.conds ∧ (emptyAt 3, false) ∈ lf.conds ∧
      ∃ i, lf.stop = .at i)
    (hT0 : Quiet ST0 ks ∧ ST0.reg .rax = some (.ptr 2 0))
    (hT2 : Quiet ST2 (mR :: iR :: ks) ∧ ST2.reg .rax = some (.ptr 2 0) ∧
      ST2.reg pR = some (.load 2 32 8))
    (hL0 : Quiet SL0 ks ∧ SL0.reg .rax = some (.ptr 2 0))
    (hL3 : Quiet SL3 (mR :: pR :: ks) ∧ SL3.reg .rax = some (.ptr 2 0) ∧
      SL3.reg iR = some (nextAt iR mR))
    (hkS : ∀ (m : MachineData) (ex' : List Region) (ret : BitVec 64), m.dmem = z.m0.dmem →
      RegsAt E1 (genv z z.m0 ex 0) ks m → kS.eval (genv z m ex' ret) = x.lane.toBitVec)
    {R : MachineState → Prop}
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex' : List Region) (st' : MachineState) (e : Nat),
      GI z m → RegsAt E1 (genv z z.m0 ex 0) ks m → (genv z m ex' 0).WFRo →
      lf.Holds (genv z m ex' 0) k st' → (genv z m ex' 0).load 3 8 4 = BitVec.ofNat 64 e →
      e < 2 ^ 32 → z.s.mem.g.index.find x = some e → Eventually E.tr R st')
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) → GI z st'.data →
      RegsAt E1 (genv z z.m0 ex 0) ks st'.data → z.s.mem.g.index.find x = none →
      Eventually E.tr R st') :
    Eventually E.tr R ⟨z.m0, Host.addrOf (k + iE)⟩ := by
  have hco := H.on.held.co
  set co := idxOf z.gh z.s.mem.g with hcoDef
  set env := genv z z.m0 ex 0 with henv
  obtain ⟨h32, hn, h56, hn'⟩ := genv_idx (ex := ex) (ret := 0) H.on.held.idx
  obtain ⟨e1mem, e1rsp, e1ax, e1cx, e1dx, e1si, e1di, e1r8⟩ := hE1
  refine walk_in hR hpl hwE hwfE (genv_in hR hI hexR) ⟨trivial, trivial, trivial⟩ rfl hmE
    ⟨fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- The home slot past the tags: excluded.
    have hc' : (boundAt 2 40 64 kE).eval env = true := hc
    rw [boundAt_false hco hn hn'] at hc'
    cases hc'
  have P1 : GI z st1.data :=
    ⟨hm1.dmem_eq_ro hwfE e1mem, (hm1.regs .rsp _ e1rsp).trans genv_rsp,
      (hm1.regs .rax _ e1ax).trans genv_gpow, hm1.df.trans H.on.df.df⟩
  have k1 : RegsAt E1 env ks st1.data := RegsAt.of_match hm1
  have hmask : (maskAt 2 40).eval env = BitVec.ofNat 64 (co.n - 1) := by
    rw [maskAt_eval (e := co.e) (hn.trans (by rw [← hco.pow]; rfl)), ← hco.pow]
  refine idx_probe (I := GI z) (fs := fs) hpl hR hI H hw0 (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h hwf hm hmem hrsp hax ↦ h.quiet hwf hm hmem hrsp hax)
    hwT hwL hfs hT0 hT2 hL0 hL3 P1 hpc1 (y := x.lane.toBitVec)
    (fun m ex' ret hd hk ↦ hkS m ex' ret (hd.trans P1.1) (k1.trans hk))
    ((hm1.regs mR _ e1cx).trans hmask) ((hm1.regs nR _ e1dx).trans hn)
    ((hm1.regs sR _ e1si).trans ((shAt_eval hco hn _).trans (by rw [hkE])))
    ((hm1.regs tR _ e1r8).trans h56)
    ((hm1.regs iR _ e1di).trans ((homeAt_eval hco hn _).trans (by rw [hkE])))
    (fun st' hpc' P' _ hk hf ↦ miss st' hpc' P' (k1.trans hk)
      (by simpa only [kOf_lane] using hf))
    (fun lf hlf m ex' st' e Pm _ hk hwfm hH hexp he32 hf ↦
      found lf hlf m ex' st' e Pm (k1.trans hk) hwfm hH hexp he32
        (by simpa only [kOf_lane] using hf))

/-- A cache word at the segment's `192 + o`, in a walk's environment. -/
theorem cache_load {m : MachineData} (hd : m.dmem = z.m0.dmem) {ex : List Region}
    {ret : BitVec 64} {o v : Nat} (hw : WordAt z.m0.dmem (z.sa + 192#64 + BitVec.ofNat 64 o) 8 v) :
    (genv z m ex ret).load 1 (192 + o) 8 = BitVec.ofNat 64 v :=
  LoopEnv.load_of_wordAt genv_base1 (by
    rw [show (genv z m ex ret).mem0 = m.dmem from rfl, hd, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hw)

/-- **The cache**, from its test (`iC`, the walk's state `SC` matching the machine, of the
invariant `I`):
no items to `GPow::find`'s call `iF`, else the probe (`cache_probe`, from `iG`, the control bytes
in `cR`, the key `kS`). The key cached with exponent `e`, at a leaf of the bucket's `fs` from a
machine `m` of `I`; or not cached, at `iF`. -/
theorem cache_entry (hpl : Placed code k) (hR : E.Ok) (hI : HIn E z) (H : HFrame z) (hw0 : GWords z z.m0.dmem) {x : K}
    {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga)
    {jt : List (Nat × Nat)} {cuts : List Nat} {iC iG iB iK iF : Nat} {cR : Reg64} {kS kC : Sym}
    {fs : List Leaf} {SC C0 C1 G0 G1 G2 B0 K2 K3 K4 : SState}
    (hwC : run code jt cuts iC SC = some
      [⟨[(emptyC, true)], C0, .at iF⟩, ⟨[(emptyC, false)], C1, .at iG⟩])
    (kC0 : Keeps z I C0) (kC1 : Keeps z I C1)
    (hC1 : C1.reg .rcx = some (hashOf kC) ∧ C1.vreg .mm0 = some (h2Of kC) ∧
      C1.reg cR = some (.load 1 192 8) ∧ C1.reg .rsi = some (.load 1 200 8) ∧
      C1.reg .rdi = some (.lit 0))
    (hkC : ∀ {m : MachineData}, I m → kC.eval (genv z m [] 0) = x.lane.toBitVec)
    (W : CacheWalks jt cuts cuts cuts iG iB iK iF cR kS fs G0 G1 G2 B0 K2 K3 K4)
    (kG0 : Keeps z I G0) (kG1 : Keeps z I G1) (kG2 : Keeps z I G2) (kB0 : Keeps z I B0)
    (kK2 : Keeps z I K2) (kK3 : Keeps z I K3) (kK4 : Keeps z I K4)
    (hkS : ∀ m ex ret, I m → kS.eval (genv z m ex ret) = x.lane.toBitVec)
    {R : MachineState → Prop}
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → (genv z m ex 0).WFRo → lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      z.s.seg.cache x = some e → Eventually E.tr R st')
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iF) → I st'.data →
      z.s.seg.cache x = none → Eventually E.tr R st')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + iC)) (P : I st.data)
    (hmC : (genv z st.data [] 0).WFRo ∧ Match (genv z st.data [] 0) SC st.data) :
    Eventually E.tr R st := by
  obtain ⟨hd, -, -⟩ := hIon P
  obtain ⟨hwf, hm⟩ := hmC
  set env := genv z st.data [] 0 with henv
  obtain ⟨c1cx, c1x0, c1dx, c1si, c1di⟩ := hC1
  have hc := cache_at H
  have hk : kC.eval env = x.lane.toBitVec := hkC P
  have hitems : env.load 1 216 8 = BitVec.ofNat 64 z.h.cx.t.items :=
    cache_load (o := 24) hd hc.1.items
  have hmask : env.load 1 200 8 = BitVec.ofNat 64 z.h.cx.t.mask := cache_load (o := 8) hd hc.1.mask
  have hptr : env.load 1 192 8 = z.h.cx.ctrl := by
    rw [show (192 : Nat) = 192 + 0 from rfl,
      cache_load (o := 0) hd (by rw [BitVec.add_zero]; exact hc.1.ptr),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine walk_in hR hpl hwC hwf (genv_in hR hI fun _ h ↦ nomatch h) ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc0, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- No items: nothing cached.
    have hlt : z.h.cx.t.items < 2 ^ 64 :=
      lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hc.1.items) (by norm_num)
    have h0 : z.h.cx.t.items = 0 := by
      have h' : CmpOp.apply .eq .W64 (env.load 1 216 8) (BitVec.ofNat 64 0) = true := hc0
      rw [LoopEnv.eq64_apply, hitems, LoopEnv.toNat_ofNat64 hlt] at h'
      simpa using h'
    exact miss st1 hpc1 (kC0 P hwf hm1) (cache_none_of_empty H h0 x)
  -- The probe.
  refine cache_probe (I := I) hpl hR hI H hw0 hIon W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS hpc1
    (kC1 P hwf hm1) ((hm1.regs _ _ c1cx).trans (eval_hashOf hk)) (hm1.regs _ _ c1di)
    ((hm1.regs _ _ c1si).trans hmask) ((hm1.regs _ _ c1dx).trans hptr)
    (h2_bytes hk (hm1.vregs .mm0 _ c1x0)) miss found

end

#guard_axioms index_entry
#guard_axioms cache_entry

end ProverX64V3Clmul.Execute.SegWalk.GLog
