module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Ends
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Probe
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheEnv
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Frame
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): a copy's end and its call of `GPow::find`

Every copy ends the same way, up to where its result goes (`Copy.dst`, a register or a frame
slot): a hit in the shared index or the cache stores the exponent and goes to the join or the
miss by it (`hit_end`); else `GPow::find` and the cache's insert (`find_tail`).

- `ResW l S v`: a leaf `S` stores the result `v` at `l` (the register, or the slot's bytes);
  `ResV l x e`: the value `x` is the result `e` there (the word, or its low `u32`);
  `ResW.res`: the machine at the leaf has the result (`Loc.Res`);
- `LocFit`: a frame slot of at least 4 bytes, between `8(%rsp)` and the cache's word at
  `496(%rsp)` (`LocOk`);
- `within_lim`: a walk's writes, by `writesWithin`, as the return slot and the result's bytes;
- `hit_end`: from a machine as at the entry, a leaf storing the result, to `Post`;
- `find_tail`: from the call of `GPow::find` (`iF`), with the key in neither the index nor the
  cache: `GPow::find`'s walk (`iF`), its return's (`iR`: `None` to the miss, else the result and
  the insert), the insert's return (`iI`: the join or the miss by the result), to `Post`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open LeanVM.Parameters (K)

@[expose] public section

/-- `GPow::find`'s `None` (EAX not `1`). -/
def noneF : SBool := (SBool.cmp .eq .W32 (.reg .rax) (.lit 1)).not

/-- The registers a result's place is. -/
def Loc.regs : Loc → List Reg64
  | .inReg r => [r]
  | .inFrame _ _ => []

/-- The ranges of a walk's region `0` (the frame from `R - 8`) a result's store writes. -/
def Loc.lim : Loc → List (Nat × Nat × Nat)
  | .inReg _ => []
  | .inFrame o n => [(0, o + 8, o + 8 + n)]

/-- **A result's place fits**: a frame slot of at least 4 bytes, from `8(%rsp)` to below the
cache's word at `496(%rsp)`. -/
def LocFit : Loc → Prop
  | .inReg _ => True
  | .inFrame o n => 8 ≤ o ∧ 4 ≤ n ∧ o + n ≤ 496

/-- **A leaf stores the result `v` at `l`**: the register `v`, or the slot's newest writes `v`'s
bytes. -/
def ResW (l : Loc) (S : SState) (v : Sym) : Prop :=
  match l with
  | .inReg r => S.reg r = some v
  | .inFrame o n => ∀ i < n, findWrite 0 (o + 8 + i) S.mem = some (v, i)

instance (l : Loc) (S : SState) (v : Sym) : Decidable (ResW l S v) := by
  cases l <;> unfold ResW <;> infer_instance

/-- **The value `x` is the result `e` at `l`**: a register's word `e`, a slot's low `u32` `e`. -/
def ResV (l : Loc) (x : BitVec 64) (e : Nat) : Prop :=
  match l with
  | .inReg _ => x = BitVec.ofNat 64 e
  | .inFrame _ _ => x.toNat % 2 ^ 32 = e

end

/-! ## The result's place -/

public section

variable [Host] {z : HCtx} {l : Loc}

/-- A place that fits is in the frame past `R + 8`. -/
theorem LocOk.of_fit (H : HFrame z) (hl : LocFit l) : LocOk z l := by
  cases l with
  | inReg r => exact LocOk.inReg r
  | inFrame o n => exact LocOk.inFrame H hl.1 hl.2.2 (by have := hl.2.1; omega)

omit [Host] in
/-- A key's lane read back. -/
theorem key_of_lane (x : K) : (⟨UInt64.ofBitVec x.lane.toBitVec⟩ : K) = x := by
  cases x; rfl

omit [Host] in
/-- A byte of a value, as a byte of its low `u32`. -/
theorem byteOf_u32 {x : BitVec 64} {e i : Nat} (hx : x.toNat % 2 ^ 32 = e) (hi : i < 4) :
    Sym.byteOf x i = UInt8.ofNat (e / 256 ^ i) := by
  unfold Sym.byteOf
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  subst hx
  have h : ∀ j < 4, 2 ^ (8 * j) = 256 ^ j := fun j _ ↦ by rw [Nat.pow_mul]
  rw [h i hi]
  match i, hi with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => rw [show (256 : Nat) ^ 2 = 65536 from rfl]; omega
  | 3, _ => rw [show (256 : Nat) ^ 3 = 16777216 from rfl]; omega

/-- Region `0` of a walk's environment, the frame from `R - 8`. -/
theorem genv_region0 {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (genv z m ex ret).regions[0]? = some (z.R - 8#64, frameRegBytes) :=
  LoopEnv.env_fixed (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl)

/-- **The machine at a leaf storing the result has it.** -/
theorem ResW.res {m m' : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState} {v : Sym}
    {e : Nat} (hl : LocFit l) (hm : Match (genv z m ex ret) S m') (hw : ResW l S v)
    (hv : ResV l (v.eval (genv z m ex ret)) e) : l.Res z m' e := by
  cases l with
  | inReg r => exact (hm.regs r _ hw).trans hv
  | inFrame o n =>
    obtain ⟨-, hn4, hon⟩ := hl
    have he : e < 256 ^ 4 := by
      have : (v.eval (genv z m ex ret)).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hv' : (v.eval (genv z m ex ret)).toNat % 2 ^ 32 = e := hv
      rw [hv'] at this
      exact this
    refine ProverAsm.Runtime.wordAt_of_digits he fun i hi ↦ ?_
    have hb := hm.mem 0 _ _ genv_region0 (o + 8 + i) (by show o + 8 + i < 2808; omega)
    rw [show z.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) = z.R + BitVec.ofNat 64 o +
      BitVec.ofNat 64 i by
        rw [show o + 8 + i = 8 + (o + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
          BitVec.sub_add_cancel, BitVec.ofNat_add, BitVec.add_assoc]] at hb
    rw [hb]
    unfold memByte
    rw [hw i (by omega)]
    exact congrArg some (byteOf_u32 hv hi)

omit [Host] in
/-- **The result stays** while its register and the frame do. -/
theorem Loc.Res.congr {m m' : MachineData} {e : Nat} (h : l.Res z m e)
    (hr : ∀ r ∈ l.regs, reg m' r = reg m r)
    (hd : ∀ p, l.Bytes z p → m'.dmem.get? p = m.dmem.get? p) (hl : LocFit l) :
    l.Res z m' e := by
  cases l with
  | inReg r => exact (hr r List.mem_cons_self).trans h
  | inFrame o n =>
    refine WordAt.of_agree h fun i hi ↦ hd _ ?_
    show InRange (z.R + BitVec.ofNat 64 o) n _
    simp only [InRange]
    rw [show z.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (z.R + BitVec.ofNat 64 o) =
      BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
    have := hl.2.1
    omega

/-- **A frame word, loaded** in a walk's environment (region `0`, from `R - 8`). -/
theorem frame_load {m : MachineData} {ex : List Region} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (z.R + BitVec.ofNat 64 o) n v) :
    (genv z m ex ret).load 0 (o + 8) n = BitVec.ofNat 64 v :=
  LoopEnv.load_of_wordAt genv_base0 (by
    rw [show z.R - 8#64 + BitVec.ofNat 64 (o + 8) = z.R + BitVec.ofNat 64 o by
      rw [show o + 8 = 8 + o by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
        BitVec.sub_add_cancel]]
    exact h)

/-- **A frame slot's result, loaded.** -/
theorem Loc.Res.load {m : MachineData} {ex : List Region} {ret : BitVec 64} {o n e : Nat}
    (h : (Loc.inFrame o n).Res z m e) : (genv z m ex ret).load 0 (o + 8) 4 = BitVec.ofNat 64 e :=
  frame_load h

/-- **Two frame ranges past `R`, one before the other, share no byte.** -/
theorem frame_apart (H : HFrame z) {o1 n1 o2 n2 : Nat} (h1 : o1 + 8 + n1 ≤ frameRegBytes)
    (h2 : o2 + 8 + n2 ≤ frameRegBytes) (h01 : 0 < n1) (h02 : 0 < n2)
    (hd : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) {p : BitVec 64}
    (hp : InRange (z.R + BitVec.ofNat 64 o1) n1 p) : ¬ InRange (z.R + BitVec.ofNat 64 o2) n2 p := by
  intro hq
  obtain ⟨hnw1, e1, -⟩ := FrameAddress.frame_sub H (j := o1 + 8) (n := n1) (by omega) h1 h01
  obtain ⟨hnw2, e2, -⟩ := FrameAddress.frame_sub H (j := o2 + 8) (n := n2) (by omega) h2 h02
  rw [Nat.add_sub_cancel] at hnw1 e1 hnw2 e2
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw1, e1] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw2, e2] at hq
  omega

omit [Host] in
/-- A 32-bit truncation's number. -/
theorem trunc32_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  rw [LoopEnv.trunc32_eval, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

omit [Host] in
/-- A key's lane as a word. -/
theorem ofNat_lane (x : K) : BitVec.ofNat 64 x.lane.toNat = x.lane.toBitVec := by
  rw [show x.lane.toNat = x.lane.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A walk's writes in the result's ranges** are the result's bytes. -/
theorem within_res (H : HFrame z) {m : MachineData} {ex : List Region} {ret a : BitVec 64}
    {p : Nat × Nat × Nat} (hp : p ∈ l.lim)
    (h : ∃ b sz, (genv z m ex ret).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + p.2.2) (hl : LocFit l) :
    l.Bytes z a := by
  cases l with
  | inReg r => cases hp
  | inFrame o n =>
    rw [Loc.lim, List.mem_singleton] at hp
    subst hp
    obtain ⟨b, sz, hb, h1, h2⟩ := h
    rw [genv_region0] at hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    obtain ⟨hnw, e, -⟩ := FrameAddress.frame_sub H (j := o + 8) (n := n) (by omega)
      (by show o + 8 + n ≤ 2808; have := hl.2.2; omega) (by have := hl.2.1; omega)
    rw [Nat.add_sub_cancel] at hnw e
    have h8 : 8 ≤ z.R.toNat := by
      have := H.on.rt.1.1
      rw [H.rsp] at this
      omega
    have e8 : (z.R - 8#64).toNat = z.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
    show InRange (z.R + BitVec.ofNat 64 o) n a
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e]
    rw [e8] at h1 h2
    simp only at h1 h2
    omega

/-- **A walk's writes in region `0`'s first 8 bytes and the result's ranges**: the return slot or
the result's bytes. -/
theorem within_lim (H : HFrame z) (hl : LocFit l) {m : MachineData} {ex : List Region}
    {ret a : BitVec 64}
    (h : ∃ p ∈ ((0 : Nat), (0 : Nat), (8 : Nat)) :: l.lim, ∃ b sz,
      (genv z m ex ret).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + p.2.2) :
    InRange (z.R - 8#64) 8 a ∨ l.Bytes z a := by
  obtain ⟨p, hp, hq⟩ := h
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨b, sz, hb, h1, h2⟩ := hq
    rw [genv_region0] at hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    have hnwF : NoWrap (z.R - 8#64) frameRegBytes := H.frame.noWrap
    have hnw : NoWrap (z.R - 8#64) 8 := by
      unfold NoWrap at hnwF ⊢; simp only [frameRegBytes] at hnwF; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
    exact .inl ⟨by simpa using h1, h2⟩
  · exact .inr (within_res H hp hq hl)

/-- The return slot alone, from a walk's writes at region `0`'s first 8 bytes. -/
theorem within_retSlot (H : HFrame z) {m : MachineData} {ex : List Region} {ret a : BitVec 64}
    (h : ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], ∃ b sz,
      (genv z m ex ret).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + p.2.2) :
    InRange (z.R - 8#64) 8 a :=
  (within_lim H (l := .inReg .rax) trivial h).resolve_right id

/-- RSP at a call leaf, `R - 8`. -/
theorem genv_ret {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 0 0).eval (genv z m ex ret) = z.R - 8#64 := by
  rw [show (Sym.ptr 0 0).eval (genv z m ex ret) = z.R - 8#64 + BitVec.ofNat 64 0 from
    LoopEnv.env_ptr (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl) 0]
  exact BitVec.add_zero _

/-- The segment, in a walk's environment. -/
theorem genv_seg {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 1 0).eval (genv z m ex ret) = z.sa := by
  rw [show (Sym.ptr 1 0).eval (genv z m ex ret) = z.sa + BitVec.ofNat 64 0 from
    LoopEnv.env_ptr (show (gRegs z)[1]? = some (z.sa, segBytes) from rfl) 0]
  exact BitVec.add_zero _

/-- The cache's header, in a walk's environment. -/
theorem genv_cache {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 1 192).eval (genv z m ex ret) = z.sa + 192#64 :=
  LoopEnv.env_ptr (show (gRegs z)[1]? = some (z.sa, segBytes) from rfl) 192

end

public section

variable [Host] {E : RunCfg} {k : Nat} {z : HCtx} {cp : Copy}

/-- **A walk at a cut's machine on its segment** (no region of its own, no register): well
formed, matching. -/
theorem genv_at (H : HFrame z) (hl : LocFit cp.dst) (hw0 : GWords z z.m0.dmem) {σ : RtState}
    {h : SegHdrs} {s : SegMem ProverAsm.Model.Hints.GPow} {tb : Option GPowHdr} {m : MachineData}
    (hS : GSt z cp.dst σ h s tb m) (hr : rspOf m = z.R) (hdf : m.df = false) (ret : BitVec 64) :
    (genv z m [] ret).WFRo ∧ Match (genv z m [] ret) (sNone []) m :=
  ⟨genv_wf H hS.kept (by simp) (by simp),
    genv_match hr (hS.gWords H (LocOk.of_fit H hl) hw0 hr hdf) (by simp) (by simp)⟩

/-- **A hit's end**: from a machine `m` as at the entry (`GI`, the copy's registers kept), a leaf
storing only the result `e` (`ResW`), at the join if `e` is below the bound `b` and else at the
miss, `g_log_below` leaving the machine as it is. -/
theorem hit_end (H : HFrame z) (hl : LocFit cp.dst) {m : MachineData} {ex : List Region}
    {S : SState} {v : Sym} {st : MachineState} {x : K} {e b : Nat} (P : GI z m)
    (hk : ∀ r ∈ cp.kept, reg m r = reg z.m0 r) (hwf : (genv z m ex 0).WFRo)
    (hm : Match (genv z m ex 0) S st.data) (hW : writesWithin S cp.dst.lim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hks : ∀ r ∈ cp.kept, S.reg r = some (.reg r))
    (hw : ResW cp.dst S v) (hv : ResV cp.dst (v.eval (genv z m ex 0)) e)
    (hjoin : e < b → st.pc = Host.addrOf (k + cp.join))
    (hmiss : ¬ e < b → st.pc = Host.addrOf (k + cp.miss))
    (hg : z.s.gLogBelow x b = (if e < b then some e else none, z.s)) :
    Post E k cp z x b st := by
  have hS : GSt z cp.dst z.σ z.h z.s z.tb st.data :=
    ((GSt.start H).congr P.1).write H (LocOk.of_fit H hl) P.2.1 P.2.2.2
      ((hm.regs .rsp _ hrsp).trans genv_rsp) (hm.df.trans P.2.2.2) (hm.kept_ro hwf)
      ((hm.sameOutside_within hwf hW).mono fun _ ⟨_, hp, hq⟩ ↦ within_res H hp hq hl)
  exact post_of hg (fun he ↦ ⟨hjoin he, ResW.res hl hm hw hv⟩) hmiss
    (GSt.toEnd H hS ((hm.regs .rsp _ hrsp).trans genv_rsp) (hm.df.trans P.2.2.2)
      fun r hr ↦ (hm.regs r _ (hks r hr)).trans (hk r hr))

/-- **`GPow::find` and the insert**, from the copy's call of `GPow::find` (`iF`) at a machine as at
the entry (`GI`), the copy's registers kept, the key `x` in neither the shared index nor the cache:
`g_log_below(x, b)`'s result.

The walks: `GPow::find`'s call (`iF`, RDI the `GPow`, RSI the key `kF`, RDX the bound `bF`), its
return's (`iR`: `None` to the miss storing at most the result, else the result `vR` stored and the
insert's call, RDI the cache, RSI the key `kI`, RDX `dI`, EDX's `u32`), the insert's return's
(`iI`, `lv`: the join or the miss by the test `c` of the result against `b`). The registers `ks`
(callee-saved) are kept throughout, the copy's among them. -/
theorem find_tail (hpl : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E z) (hFd : FindE E z.rt z.S) (hC : CacheInsertE E z.rt z.S)
    (hcs : CacheSound z.s) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    (hl : LocFit cp.dst) {x : K} {b : Nat} (hb : b ≤ ProverAsm.Model.Hints.maxIndex)
    (hlk : SharedGPowTable.lookup z.s.mem.g x = none) (hc : z.s.seg.cache x = none)
    {ks : List Reg64} (hks : ∀ r ∈ ks, calleeSaved r = true)
    (hdst : ∀ r ∈ cp.dst.regs, calleeSaved r = true) (hkk : ∀ r ∈ cp.kept, r ∈ ks)
    {jt : List (Nat × Nat)} {cuts : List Nat} {iF iR iI : Nat} {F0 R0 R1 : SState}
    {kF bF kI dI vR : Sym} {c : SBool} {lv : List Leaf}
    (hwF : run code jt cuts iF sNone = some [⟨[], F0, .call gpowFindLabel iR⟩])
    (hF0 : writesWithin F0 [(0, 0, 8)] = true ∧ F0.reg .rsp = some (.ptr 0 0) ∧
      F0.reg .rdi = some (.ptr 2 0) ∧ F0.reg .rsi = some kF ∧ F0.reg .rdx = some bF ∧
      ∀ r ∈ ks, F0.reg r = some (.reg r))
    (hwR : run code jt cuts iR (sNone []) = some
      [⟨[(noneF, true)], R0, .at cp.miss⟩, ⟨[(noneF, false)], R1, .call cacheInsertLabel iI⟩])
    (hR0 : writesWithin R0 cp.dst.lim = true ∧ R0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ ks, R0.reg r = some (.reg r))
    (hR1 : writesWithin R1 ((0, 0, 8) :: cp.dst.lim) = true ∧ R1.reg .rsp = some (.ptr 0 0) ∧
      R1.reg .rdi = some (.ptr 1 192) ∧ R1.reg .rsi = some kI ∧ R1.reg .rdx = some dI ∧
      ResW cp.dst R1 vR ∧ ∀ r ∈ ks, R1.reg r = some (.reg r))
    (hwI : run code jt cuts iI (sNone []) = some lv)
    (hlv : ∀ lf ∈ lv, (lf.S.mem = [] ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ cp.dst.regs ++ ks, lf.S.reg r = some (.reg r)) ∧
      (lf.stop = .at cp.join ∧ (∀ env, CondsOk env lf.conds → c.eval env = true) ∨
        lf.stop = .at cp.miss ∧ (∀ env, CondsOk env lf.conds → c.eval env = false)))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + iF)) (P : GI z st.data)
    (hk : ∀ r ∈ cp.kept, reg st.data r = reg z.m0 r)
    (hkF : ∀ ret, kF.eval (genv z st.data [] ret) = x.lane.toBitVec)
    (hbF : ∀ ret, bF.eval (genv z st.data [] ret) = BitVec.ofNat 64 b)
    (hkI : ∀ (m : MachineData) ret, (∀ r ∈ ks, reg m r = reg st.data r) →
      (∀ p, InRange (frameReg z.R).1 (frameReg z.R).2 p → ¬ InRange (z.R - 8#64) 8 p →
        ¬ cp.dst.Bytes z p → m.dmem.get? p = z.m0.dmem.get? p) →
      kI.eval (genv z m [] ret) = x.lane.toBitVec)
    (hdI : ∀ (m : MachineData) ex ret,
      (dI.eval (genv z m ex ret)).setWidth 32 = (reg m .rdx).setWidth 32)
    (hvR : ∀ (m : MachineData) ex ret e, (reg m .rdx).toNat % 2 ^ 32 = e →
      ResV cp.dst (vR.eval (genv z m ex ret)) e)
    (hcb : ∀ (m : MachineData) ex ret e, (∀ r ∈ ks, reg m r = reg st.data r) →
      cp.dst.Res z m e → e < 2 ^ 32 → c.eval (genv z m ex ret) = decide (e < b)) :
    Eventually E.tr (Post E k cp z x b) st := by
  have hlo := LocOk.of_fit H hl
  have hbi : b < 2 ^ 64 := lt_of_le_of_lt hb (by unfold ProverAsm.Model.Hints.maxIndex; decide)
  obtain ⟨hd, hr, hax, hdf⟩ := P
  have hS0 : GSt z cp.dst z.σ z.h z.s z.tb st.data := (GSt.start H).congr hd
  obtain ⟨hwf, hm⟩ := genv_none H hd hr (by rw [hd]; exact hw0) hax
    (Host.addrOf (k + iR)).toBitVec
  obtain ⟨fw, frsp, frdi, frsi, frdx, fkeep⟩ := hF0
  obtain ⟨rq0, rrsp0, rkeep0⟩ := hR0
  obtain ⟨rw1, rrsp1, rrdi1, rrsi1, rrdx1, rres1, rkeep1⟩ := hR1
  have stop : ∀ st', E.Stp st' → Eventually E.tr (Post E k cp z x b) st' :=
    fun st' h ↦ .done _ (.inr (.inr h))
  refine walk_in hR hpl hwF hwf (genv_in hR hI fun _ h ↦ nomatch h) ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have k1 : ∀ r ∈ ks, reg st1.data r = reg st.data r := fun r hr ↦ hm1.regs r _ (fkeep r hr)
  have hx1 : (⟨UInt64.ofBitVec (reg st1.data .rsi)⟩ : K) = x := by
    rw [show reg st1.data .rsi = _ from hm1.regs _ _ frsi, hkF, key_of_lane]
  refine find_call hF hI hFd H hlo hS0 rfl hr hdf hpc1.1 hpc1.2 ((hm1.regs .rsp _ frsp).trans genv_ret)
    (hm1.df.trans hdf) (hm1.kept_ro hwf)
    ((hm1.sameOutside_within hwf fw).mono fun _ h ↦ within_retSlot H h)
    ((hm1.regs _ _ frdi).trans genv_gpow) ((hm1.regs _ _ frdx).trans (hbF _)) hb
    (fun st2 σ2 h2 tb2 hpc2 hr2 hsv2 hdf2 hS2 hopt ↦ ?_) stop
  rw [hx1] at hopt
  have k2 : ∀ r ∈ ks, reg st2.data r = reg st.data r := fun r hr ↦
    (hsv2.1 r (hks r hr)).trans (k1 r hr)
  obtain ⟨hwf2, hm2⟩ := genv_at H hl hw0 hS2 hr2 hdf2 (Host.addrOf (k + iI)).toBitVec
  set env2 := genv z st2.data [] (Host.addrOf (k + iI)).toBitVec with henv2
  have hfind : SharedGPowTable.find z.s.mem.g x b = z.s.mem.g.findBelow x b := rfl
  have hnoneF : noneF.eval env2 = !decide ((reg st2.data .rax).toNat % 2 ^ 32 = 1) := by
    show (!CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 1)) = _
    rw [LoopEnv.eq32_apply]
    rfl
  have hrax : ((reg st2.data .rax).setWidth 32).toNat = (reg st2.data .rax).toNat % 2 ^ 32 :=
    BitVec.toNat_setWidth _ _
  have hkept : ∀ {m : MachineData}, (∀ r ∈ ks, reg m r = reg st.data r) →
      ∀ r ∈ cp.kept, reg m r = reg z.m0 r := fun h r hr ↦ (h r (hkk r hr)).trans (hk r hr)
  refine walk_in hR hpl hwR hwf2 (genv_in hR hI fun _ h ↦ nomatch h) ⟨trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
  · -- `None`: the miss.
    have hn : z.s.mem.g.findBelow x b = none := by
      have h' : noneF.eval env2 = true := hc3
      rw [hnoneF, Bool.not_eq_true', decide_eq_false_iff_not] at h'
      cases hf : z.s.mem.g.findBelow x b with
      | none => rfl
      | some e =>
        have := hopt.1
        rw [hf] at this
        exact absurd (by rw [← hrax, this]; rfl) h'
    have hr3 : rspOf st3.data = z.R := (hm3.regs .rsp _ rrsp0).trans genv_rsp
    have hS3 := hS2.write H hlo hr2 hdf2 hr3 (hm3.df.trans hdf2) (hm3.kept_ro hwf2)
      ((hm3.sameOutside_within hwf2 rq0).mono fun _ ⟨_, hp, hq⟩ ↦ within_res H hp hq hl)
    exact .done _ (post_none (gLogBelow_find_none hlk hc (hfind.trans hn)) hpc3
      (GSt.toEnd H hS3 hr3 (hm3.df.trans hdf2)
        (hkept fun r hr ↦ (hm3.regs r _ (rkeep0 r hr)).trans (k2 r hr))))
  -- `Some e`: the insert.
  have h1 : (reg st2.data .rax).toNat % 2 ^ 32 = 1 := by
    have h' : noneF.eval env2 = false := hc3
    rw [hnoneF, Bool.not_eq_false', decide_eq_true_eq] at h'
    exact h'
  obtain ⟨e, hf⟩ : ∃ e, z.s.mem.g.findBelow x b = some e := by
    cases hf : z.s.mem.g.findBelow x b with
    | some e => exact ⟨e, rfl⟩
    | none =>
      have := hopt.1
      rw [hf] at this
      rw [← hrax, this] at h1
      cases h1
  have he : e < b := ((H.on.held.inv.findBelow x hb e).mp hf).1
  have he32 : e < 2 ^ 32 :=
    lt_of_lt_of_le he (le_trans hb (by unfold ProverAsm.Model.Hints.maxIndex; decide))
  have hdx : (reg st2.data .rdx).setWidth 32 = BitVec.ofNat 32 e := hopt.2 e hf
  have hdxn : (reg st2.data .rdx).toNat % 2 ^ 32 = e := by
    have := congrArg BitVec.toNat hdx
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [this]
    exact Nat.mod_eq_of_lt he32
  have k3 : ∀ r ∈ ks, reg st3.data r = reg st.data r := fun r hr ↦
    (hm3.regs r _ (rkeep1 r hr)).trans (k2 r hr)
  have hres3 : cp.dst.Res z st3.data e := ResW.res hl hm3 rres1 (hvR _ _ _ _ hdxn)
  have hnote : cacheNote z.s (cacheArgs st3.data).1 (cacheArgs st3.data).2 =
      { z.s with seg.cache := fun y ↦ if y = x then some e else z.s.seg.cache y } := by
    have hsi : reg st3.data .rsi = x.lane.toBitVec :=
      (hm3.regs _ _ rrsi1).trans (hkI _ _ k2 fun p hp hn hb' ↦ hS2.keep H hp hn hb')
    have hv : (UInt32.ofBitVec ((reg st3.data .rdx).setWidth 32)).toNat = e := by
      rw [show reg st3.data .rdx = _ from hm3.regs _ _ rrdx1, hdI, hdx]
      show (BitVec.ofNat 32 e).toNat = e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32]
    simp only [cacheNote, cacheArgs, hsi, hv, key_of_lane]
  refine insert_call hF hI hC H hlo hS2 hcs hr2 hdf2 hpc3.1 hpc3.2 ((hm3.regs .rsp _ rrsp1).trans genv_ret)
    (hm3.df.trans hdf2) (hm3.kept_ro hwf2)
    ((hm3.sameOutside_within hwf2 rw1).mono fun _ h ↦ within_lim H hl h)
    ((hm3.regs _ _ rrdi1).trans genv_cache)
    (fun st4 σ4 h4 tb4 hpc4 hr4 hsv4 hdf4 hS4 hfr4 ↦ ?_) stop
  rw [hnote] at hS4
  have k4 : ∀ r ∈ ks, reg st4.data r = reg st.data r := fun r hr ↦
    (hsv4.1 r (hks r hr)).trans (k3 r hr)
  have hres4 : cp.dst.Res z st4.data e :=
    hres3.congr (fun r hr ↦ hsv4.1 r (hdst r hr))
      (fun p hp ↦ hfr4 p (hlo.bytes H hp).1) hl
  obtain ⟨hwf4, hm4⟩ := genv_at H hl hw0 hS4 hr4 hdf4 0
  have hcv : c.eval (genv z st4.data [] 0) = decide (e < b) := hcb _ _ _ _ k4 hres4 he32
  have hg := gLogBelow_find_some (b := b) hlk hc (hfind.trans hf)
  refine walk_in hR hpl hwI hwf4 (genv_in hR hI fun _ h ↦ nomatch h) (LoopEnv.allOf_forall fun lf hlf ↦ ?_) hpc4 hm4
    (LoopEnv.allOf_forall fun lf hlf st5 ⟨hm5, hc5, hpc5⟩ ↦ ?_)
  · rcases (hlv lf hlf).2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial
  obtain ⟨⟨iq, irsp, ikeep⟩, hjm⟩ := hlv lf hlf
  have hr5 : rspOf st5.data = z.R := (hm5.regs .rsp _ irsp).trans genv_rsp
  have k5 : ∀ r ∈ ks, reg st5.data r = reg st.data r := fun r hr ↦
    (hm5.regs r _ (ikeep r (List.mem_append_right _ hr))).trans (k4 r hr)
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq_ro hwf4 iq
  have hE : GLogEnd z cp { z.s with seg.cache := fun y ↦ if y = x then some e else z.s.seg.cache y }
      st5.data :=
    GSt.toEnd H (hS4.congr hd5) hr5 (hm5.df.trans hdf4) (hkept k5)
  have hres5 : cp.dst.Res z st5.data e :=
    hres4.congr (fun r hr ↦ hm5.regs r _ (ikeep r (List.mem_append_left _ hr)))
      (fun p _ ↦ by rw [hd5]) hl
  rcases hjm with ⟨hs, hcj⟩ | ⟨hs, hcm⟩
  · have hb5 := hcj _ hc5
    rw [hcv] at hb5
    have hpc' : st5.pc = Host.addrOf (k + cp.join) := by rw [hs] at hpc5; exact hpc5
    exact .done _ (post_of hg (fun _ ↦ ⟨hpc', hres5⟩)
      (fun h ↦ absurd (of_decide_eq_true hb5) h) hE)
  · have hb5 := hcm _ hc5
    rw [hcv] at hb5
    have hpc' : st5.pc = Host.addrOf (k + cp.miss) := by rw [hs] at hpc5; exact hpc5
    exact .done _ (post_of hg (fun h ↦ absurd h (of_decide_eq_false hb5)) (fun _ ↦ hpc') hE)

end

#guard_axioms find_tail
#guard_axioms hit_end

end ProverX64V3Clmul.Execute.SegWalk.GLog
