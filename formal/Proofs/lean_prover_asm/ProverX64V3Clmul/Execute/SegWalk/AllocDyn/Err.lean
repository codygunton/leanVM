module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Walks
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Exit
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Setup
import ProverX64V3Clmul.Execute.SegWalk.LowWord
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `AllocDyn` handler (x86-64): the entry and the error exit

The handler runs as an `ObsKit` piece over its own context `c` (`X`): the cell `t = fp + size`,
the hint's fields `ptr` (ghost 60) and `size` (61), the frame range it writes before 4242 `48(%rsp)`
(`fr`).

- `oPre`, `entryShape`, `entry_at`: the entry (557) at the cut `entry`;
- `exit_of`: from a cut after `ExecError::new` (`afterErr1`, `afterErr2`, `afterErr3`, the result
  at `eo(%rsp)`), the leaf to 9896 that copies it to `848(%rsp)` is the error exit
  (`AllocKit.errOut_9896`); its niche's branch to 4242 is excluded;
- `err1_at`: `fp + size ≥ MAX_CELLS`, `ExecError::new` of `OutOfMemory` from the entry;
- `err2_at`: the word read not in `K` (`inK_eval`, the test `R13 | R14 = 0`), `ExecError::new` of
  `NotInK` from the observe's cut `obs`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocDyn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE regions_rs base_rs)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre DynAt fw kept ErrRes errOut_9896 dynExits)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (K E)

@[expose] public section

/-- **The handler's piece**: its context, the cell `fp + size`, the hint's fields. -/
abbrev X (c : HCtx) (ptr size : Nat) : PCtx := ObsKit.X c (c.fp + size) (fs ptr size)

/-- The frame range the handler writes before 4242 as a piece: `ptr` at `48(%rsp)`. -/
def fr : List (Nat × Nat) := [(48, 4)]

/-- What the cuts after `ExecError::new` keep: the frame and the segment. -/
def QE (c : HCtx) (g : Nat → BitVec 64) : Prop := g 17 = c.R - 8#64 ∧ g 20 = c.sa

end

public section

/-- The ghosts after `ExecError::new` but its result's are the call's environment's. -/
theorem gC_other [Kraken.Labels] {eo gc gp : Nat} {env : Env} {d : MachineData} {j : Nat}
    (hc : j ≠ gc) (hp : j ≠ gp) : gC [] [] (errResAt eo gc gp) env d j = env.vars j := by
  have e1 : (gc == j) = false := beq_false_of_ne fun h ↦ hc h.symm
  have e2 : (gp == j) = false := beq_false_of_ne fun h ↦ hp h.symm
  simp only [gC, List.find?_nil, errResAt, List.find?_cons, e1, e2]
  rfl

/-- The error's capacity after the call, ghost `gc`: the word at region 0's `eo + 8`. -/
theorem gC_cap [Kraken.Labels] (eo gc gp : Nat) (env : Env) (d : MachineData) :
    gC [] [] (errResAt eo gc gp) env d gc =
      word d.dmem (env.base 0 + BitVec.ofNat 64 (eo + 8)) := by
  simp only [gC, errResAt, List.find?_nil, List.find?_cons, beq_self_eq_true]

/-- **The cell `fp + size`** as the code forms it from `fp` (ghost 55) and a `u32` field (ghost
`j`, `size` at 61). -/
theorem t_eval [Kraken.Labels] {env : Env} {fp sz j : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (h61 : env.vars j = BitVec.ofNat 64 sz) (hsz : sz < 2 ^ 32) :
    (Sym.bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var j))).eval env =
      BitVec.ofNat 64 (fp + sz) := by
  show BinOp.apply .add .W64 (env.vars 55) ((Sym.un (.bytes 0 4) .W64 (.var j)).eval env) = _
  rw [Arith.Put.u32v_eval h61 hsz, h55]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofNat_add]

/-- **The test `fp + size < MAX_CELLS`.** -/
theorem tLt_eval [Kraken.Labels] {env : Env} {fp sz j : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (h61 : env.vars j = BitVec.ofNat 64 sz) (hfp : fp < 2 ^ 32) (hsz : sz < 2 ^ 32) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var j)))
      (.lit 268435456)).eval env = decide (fp + sz < 268435456) := by
  show CmpOp.apply .ult .W64 (Sym.eval env _) (BitVec.ofNat 64 268435456) = _
  rw [t_eval h55 h61 hsz, FrameAddress.ult_ofNat (by omega) (by decide)]

/-- **`ExecError::new`'s result is not the `Ok` niche**: its first word, below `2^63`. -/
theorem niche_false [Kraken.Labels] {env : Env} {o : Nat}
    (hm : Mapped env.mem0 (env.base 0 + BitVec.ofNat 64 o) 8)
    (hcap : (word env.mem0 (env.base 0 + BitVec.ofNat 64 o)).toNat < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 18446744073709551615)).eval env = false := by
  have hw := LoopEnv.wordAt_load (env := env) (r := 0) (o := o) (n := 8) rfl hm le_rfl
  rw [FrameAddress.word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hcap
  have hne : env.load 0 o 8 ≠ BitVec.ofNat 64 18446744073709551615 := fun he ↦ by
    rw [he] at hcap
    exact absurd hcap (by decide)
  show CmpOp.apply .eq .W64 (env.load 0 o 8) (BitVec.ofNat 64 18446744073709551615) = false
  simp [CmpOp.apply, low, Width.bits, hne]

/-! ## `fp + size ≥ MAX_CELLS`: `OutOfMemory` -/

theorem dynE_oom {c : HCtx} {ptr size nf : Nat} (h : ¬ c.fp + size < maxCells) :
    AllocKit.dynE c.s c.fp nf ptr size = .error .outOfMemory := by
  simp only [AllocKit.dynE, AllocKit.cellThen, h, ↓reduceIte]

/-! ## The word not in `K`: `NotInK` -/

theorem dynE_notInK {c : HCtx} {ptr size nf : Nat} (hlt : c.fp + size < maxCells)
    (hnk : ¬ ((AllocKit.obsW c.s (c.fp + size)).c1 = 0 ∧ (AllocKit.obsW c.s (c.fp + size)).c2 = 0)) :
    AllocKit.dynE c.s c.fp nf ptr size = .error (.notInK (AllocKit.obsW c.s (c.fp + size))) := by
  unfold AllocKit.dynE AllocKit.cellThen
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have e : ProverAsm.Model.Execute.inK (AllocKit.obsW c.s (c.fp + size)) =
      .error (.notInK (AllocKit.obsW c.s (c.fp + size))) := ite_eq_right_of_eq_false _ _ (eq_false hnk)
  rw [e]

theorem or2_eq_zero (p q : BitVec 64) : p ||| q = 0#64 ↔ p = 0#64 ∧ q = 0#64 := by
  constructor
  · intro h
    have hb : ∀ i, (p ||| q).getLsbD i = false := fun i ↦ by rw [h]; simp
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
      have := hb i <;> simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this <;>
      simp [this]
  · rintro ⟨rfl, rfl⟩; rfl

/-- A lane of `K` is zero exactly when its bits are. -/
theorem k_zero_iff (a : K) : a = 0 ↔ a.lane.toBitVec = 0#64 := by
  obtain ⟨a⟩ := a
  show K.ofLane a = K.ofLane 0 ↔ _
  rw [K.ofLane.injEq]
  exact ⟨fun h ↦ by rw [h]; rfl, UInt64.toBitVec_inj.1⟩

/-- **The test `in_k`** (`movq %r13, %rax; orq %r14, %rax; je`): lane `2`, lane `1` zero. -/
theorem inK_eval [Kraken.Labels] {env : Env} {a b : Sym} {v : E}
    (ha : a.eval env = v.c2.lane.toBitVec) (hb : b.eval env = v.c1.lane.toBitVec) :
    (SBool.cmp .eq .W64 (.bin .or .W64 a b) (.lit 0)).eval env = decide (v.c1 = 0 ∧ v.c2 = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, ha, hb]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine Bool.eq_iff_iff.2 ?_
  rw [beq_iff_eq, decide_eq_true_iff, or2_eq_zero, k_zero_iff, k_zero_iff]
  exact And.comm

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

/-- **The handler's precondition as `ObsKit`'s**, the hint's two fields its first 16 bytes. -/
theorem oPre (H : Pre c nf) (hh : DynAt c.m0.dmem c.q ptr size) :
    ObsKit.OPre c 16 (fs ptr size) :=
  { H.toHandlerPre with
    locals2 := H.locals2
    fields := fun f hf ↦ by
      simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨hh.1, by simp, by simp⟩
      · exact ⟨hh.2, by simp, by simp⟩
    nLe := by decide }

omit [Host] in
/-- The entry cut has `ObsKit`'s shape. -/
theorem entryShape : ObsKit.EntryShape entry 16 (fs ptr size) [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The handler's entry is at the cut `entry`.** -/
theorem entry_at (H : Pre c nf) (hh : DynAt c.m0.dmem c.q ptr size) :
    At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c (c.fp + size) (fs ptr size) fr)
      (gE (X c ptr size)) ⟨c.m0, Host.addrOf (k + 557)⟩ :=
  ObsKit.entry_at (oPre H hh) (fun _ h ↦ by cases h) entryShape

/-- The entry's environment. -/
abbrev E0 (k : Nat) (c : HCtx) (ptr size : Nat) : Env :=
  entry.envAt k (gE (X c ptr size)) c.m0

/-! ## The error exit -/

/-- **A dirty frame byte of a cut over `rs` with the dirty ranges `dirtyRs`** is one the handler
writes. -/
theorem dirty_fw (H : HFrame c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {g : Nat → BitVec 64} (hg : QE c g) {d : MachineData}
    {p : BitVec 64} (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p := by
  by_contra hfw
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl), hg.1, hg.2] at hb
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ 2808 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [FrameAddress.sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl (.inl ?_))
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inl (.inr (.inl (hin 32 28 (by decide) (by decide) (by omega) (by omega)))))
  · exact hfw (.inl (.inr (.inr (.inl (hin 200 104 (by decide) (by decide) h1 (by omega))))))
  · exact hfw (.inr (.inl (hin 536 104 (by decide) (by decide) h1 (by omega))))
  · exact hfw (.inr (.inr (hin 856 104 (by decide) (by decide) h1 (by omega))))
  · exact hfw (.inl (.inr (.inr (.inr (.inr (.inr (.inr
      (hin 1544 48 (by decide) (by decide) h1 (by omega)))))))))
  · have hpS : InRange c.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp hpS

/-- **From a cut after `ExecError::new` to the error exit 9896**: the cut `A` (the frame and the
segment, RSP `R`) with the error's body, its result at `eo(%rsp)`; the leaf to 9896 copies its 104
bytes to `848(%rsp)` (`hcp`: `copiesAt`, or nothing written and `eo = 848`) and loads its first word
into RAX, its `u32` at `8` into R12 (`n` bytes). -/
theorem exit_of (H : HFrame c) {A : Cut2} (hArs : A.rs = rs) {eo tag : Nat} {s1 : SegMem GPow}
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g, Q g → QE c g) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH A (PErrAt c eo 62 s1 tag Q) g st)
    (heo : 8 ≤ eo ∧ eo + 112 ≤ 2808) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 9896))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A exitDyn 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered [] [] A exitDyn) = true)
    (hcp : (lim = limCopy ∧ WalkMem.copiesAt S.mem 0 856 104 (eo + 8) = true) ∨
      (lim = [] ∧ eo = 848))
    {n : Nat} (hn : 4 ≤ n ∧ n ≤ 8) (hrax : S.reg .rax = some (.load 0 (eo + 8) 8))
    (hr12 : S.reg .r12 = some (.load 0 (eo + 16) n)) :
    ErrOut c (fw c) kept s1 (ErrRes c 9896 tag) st'.data := by
  obtain ⟨hq, hdf, -, hbody⟩ := hA.p
  obtain ⟨h17, h20⟩ := hQ g hq
  set env := A.envAt k g st.data with henv
  have hreg := regions_rs (k := k) (B := A) (rest := []) (by rw [hArs]; rfl) (g := g)
    (d := st.data)
  have h0 : env.regions[0]? = some (c.R - 8#64, 2808) := by rw [hreg, h17]; rfl
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq h0
  have hwf := hA.wf
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hwf
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  -- Region 0's offset `j + 8` is `j(%rsp)`.
  have sub8 : ∀ j, c.R - 8#64 + BitVec.ofNat 64 (j + 8) = c.R + BitVec.ofNat 64 j := fun j ↦ by
    rw [FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]
  have ea : ∀ (a : BitVec 64) (x z : Nat),
      a + BitVec.ofNat 64 x + BitVec.ofNat 64 z = a + BitVec.ofNat 64 (x + z) := fun a x z ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmap0 : ∀ i < 2808, (st.data.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ hwf.mapped 0 _ _ h0 i hi
  -- The exit cut and the handler's end.
  have hB : At2 k c.m0 8 (Out c) NoH exitDyn (fun g _ ↦ Q g) (gOf [] env) st' :=
    hA.next (B := exitDyn) (σ := []) (p := 2) hm hpc hok (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        (ha.elim id False.elim))) hq
  have hgB : gOf [] env = g := funext fun j ↦ rfl
  have hE := exit_endG (fw := fw c) (kept := kept) H hB
    (by rw [hgB, regions_rs (k := k) (B := exitDyn) (rest := []) rfl, h17]; rfl) rfl
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl)
    (hm.df.trans hdf) fun p hp hpf ↦
      dirty_fw (B := exitDyn) H rfl rfl (by rw [hgB]; exact ⟨h17, h20⟩) hp hpf
  -- What the leaf writes: the copy at `848(%rsp)`, or nothing.
  have hnil : lim = [] → ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun hl p ↦
    hm.sameOutside_within hwf (FrameAddress.edgeOk2_lim hok) p fun ⟨q, hq, _⟩ ↦ by
      rw [hl] at hq; cases hq
  have hsame : ∀ p, ¬ InRange (c.R + 848#64) errBytes p →
      st'.data.dmem.get? p = st.data.dmem.get? p := by
    rcases hcp with ⟨rfl, -⟩ | ⟨hl, -⟩
    · intro p hp
      refine hm.sameOutside_within hwf (FrameAddress.edgeOk2_lim hok) p
        fun ⟨q, hq, b, sz, hb, hl1, hl2⟩ ↦ hp ?_
      simp only [limCopy, List.mem_singleton] at hq
      subst hq
      rw [h0] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at hl1 hl2
      have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := 856)
        (by unfold NoWrap at hnwF; omega)
      rw [FrameAddress.sub8_add _ _ (by decide)] at e
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by
        rw [e]; unfold NoWrap at hnwF; simp only [errBytes]; omega), e]
      simp only [errBytes]; omega
    · exact fun p _ ↦ hnil hl p
  have hcopy : ∀ i < errBytes, st'.data.dmem.get? (c.R + 848#64 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 i) := by
    intro i hi
    rcases hcp with ⟨-, hc⟩ | ⟨hl, rfl⟩
    · have := WalkMem.Match.copy_bytes hm hc h0 (by decide) (fun j hj ↦ by
        rw [hb0]; exact hmap0 _ (by omega)) i hi
      rw [show (848#64 : BitVec 64) = BitVec.ofNat 64 848 from rfl, ea, ← sub8, ea, ← sub8,
        show 848 + i + 8 = 856 + i by omega, show eo + i + 8 = eo + 8 + i by omega, this, hb0]
      rfl
    · exact hnil hl _
  -- The registers: the error's first word, its `u32` at `8`.
  have hmapE : ∀ o m, o + m ≤ 2808 → Mapped env.mem0 (env.base 0 + BitVec.ofNat 64 o) m :=
    fun o m hom i hi ↦ by
      rw [hb0, ea]; exact hmap0 _ (by omega)
  have wax := LoopEnv.wordAt_load (env := env) (r := 0) (o := eo + 8) (n := 8) hb0
    (by rw [← hb0]; exact hmapE _ _ (by omega)) le_rfl
  have w12 := LoopEnv.wordAt_load (env := env) (r := 0) (o := eo + 16) (n := n) hb0
    (by rw [← hb0]; exact hmapE _ _ (by omega)) hn.2
  rw [sub8] at wax
  rw [show eo + 16 = (eo + 8) + 8 by omega, sub8] at w12
  have cp : ∀ {o m v : Nat}, o + m ≤ errBytes →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 o) m v →
      WordAt st'.data.dmem (c.R + 848#64 + BitVec.ofNat 64 o) m v := fun hle hw ↦
    WalkMem.wordAt_copy (fun i hi ↦ hcopy _ (by omega)) hw
  have hrax' : WordAt st'.data.dmem (c.R + 848#64) 8 (reg st'.data .rax).toNat := by
    have h := cp (o := 0) (m := 8) (by decide) (by rw [BitVec.add_zero]; exact wax)
    rw [BitVec.add_zero] at h
    rw [show reg st'.data .rax = env.load 0 (eo + 8) 8 from hm.regs .rax _ hrax]
    exact h
  have hr12' : WordAt st'.data.dmem (c.R + 856#64) 4 ((reg st'.data .r12).setWidth 32).toNat := by
    have hlow := wordAt_low (n := 4) (m := n - 4)
      (by rw [show 4 + (n - 4) = n by omega]; exact w12)
    have h := cp (o := 8) (m := 4) (by decide) (by rw [ea]; exact hlow)
    rw [show (848#64 : BitVec 64) = BitVec.ofNat 64 848 from rfl, ea] at h
    rw [show reg st'.data .r12 = env.load 0 (eo + 16) n from hm.regs .r12 _ hr12,
      BitVec.toNat_setWidth, show (2 : Nat) ^ 32 = 256 ^ 4 by norm_num]
    exact h
  exact errOut_9896 H hbody hE hk hcopy hsame hrax' hr12'

/-! ## The calls of `ExecError::new` -/

/-- **A cut's writes in region 0** (the frame from `R - 8`, `lo < hi ≤ 2808`) are frame bytes. -/
theorem lim_frame (H : HFrame c) {env : Env}
    (h0 : env.regions[0]? = some (c.R - 8#64, 2808)) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808) :
    ∀ a, InLim env lim a → InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hqh⟩ := hl q hq
  rw [hq0, h0] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  exact FrameAddress.frame_of H (by omega) (by simp only [frameRegBytes]; omega) (by omega)

/-- **A cut over `rs`'s regions** (the frame, the segment) are data memory at the entry. -/
theorem rs_mapped (H : HFrame c) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (h17 : g 17 = c.R - 8#64) (h20 : g 20 = c.sa) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb
  rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl), h17, h20] at hb
  have hr : r < 2 := by simpa using (List.getElem?_eq_some_iff.mp hb).1
  interval_cases r <;>
    simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact H.frame.mapped
  · exact H.on.held.mapped _ List.mem_cons_self

/-- **The step from the entry to a piece's cut**, writing the handler's (`c.W`). -/
theorem stepped_W (H : HFrame c) {s' : SegMem GPow} {Q : SegHdrs → Prop} {m : MachineData}
    (hst : PutKit.Stepped (X c ptr size) fr s' Q m) :
    ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s' tb' c.m0 m ∧ Q h' := by
  obtain ⟨σ', h', tb', hs, hq⟩ := hst
  have hW : ∀ p, PutKit.WP (X c ptr size) fr p → c.W p := fun p hp ↦ by
    change scratchRet c.m0 (c.S + 8) p ∨ InRange (c.R - 8#64) 8 p ∨
      ∃ q ∈ fr, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p at hp
    rcases hp with hp | hp | ⟨q, hq, hp⟩
    · exact .inl hp
    · exact .inr (PutKit.slot_frame (X := X c ptr size) H hp)
    · rw [show q = (48, 4) from List.mem_singleton.1 hq] at hp
      exact .inr ((FrameAddress.frame_sub H (j := 56) (n := 4) (by decide) (by decide)
        (by decide)).2.2 p hp)
  exact ⟨σ', h', tb', hs.mono hW, hq⟩

/-- **From a cut after `ExecError::new` with its result at `eo(%rsp)`**: the walk's leaf to 4242
is the `Ok` niche, excluded. -/
theorem niche_of {A : Cut2} (hArs : A.rs = rs) {eo tag : Nat} {s1 : SegMem GPow}
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g, Q g → QE c g) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH A (PErrAt c eo 62 s1 tag Q) g st)
    (heo : eo + 16 ≤ 2808) (h62 : g 62 = word st.data.dmem (c.R - 8#64 + BitVec.ofNat 64 (eo + 8)))
    (hc : (SBool.cmp .eq .W64 (.load 0 (eo + 8) 8) (.lit 18446744073709551615)).eval
      (A.envAt k g st.data) = true) : False := by
  obtain ⟨hq, -, hcap, -⟩ := hA.p
  have h0 : (A.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [regions_rs (k := k) (B := A) (rest := []) (by rw [hArs]; rfl), (hQ g hq).1]; rfl
  have hb0 : (A.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  rw [h62] at hcap
  rw [niche_false (fun i hi ↦ by
      rw [hb0, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA.wf.mapped 0 _ _ h0 _ (by omega))
    (by rw [hb0]; exact hcap)] at hc
  cases hc

/-- **`fp + size ≥ MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit
9896, or a stop entry in the call. -/
theorem err1_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : Pre c nf)
    (hh : DynAt c.m0.dmem c.q ptr size) (hlt : ¬ c.fp + size < maxCells) {st1 : MachineState}
    (hm : Match (E0 k c ptr size) wEntry.S0 st1.data)
    (hpc : Stop.Ok (E0 k c ptr size) k st1 (.call execErrorNewLabel 1195)) :
    Eventually ρ.tr (AllocKit.SpecQ ρ k dynExits c (AllocKit.dynE c.s c.fp nf ptr size))
      st1 := by
  have hA := entry_at (k := k) H hh
  have hg := PutKit.gE_gh H.toHFrame (ObsKit.X_exOk (c := c) (t := c.fp + size) (fs := fs ptr size))
  have ho := ObsKit.ogh hg
  have h0 : (E0 k c ptr size).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [regions_rs (k := k) (B := entry) (rest := [(50, 16)]) rfl, hg.base]; rfl
  obtain ⟨-, -, -, hrsp, hrdi, hrcx⟩ := ok_entryErr
  obtain ⟨htag, -, -, hrsi, -, -⟩ := ok_errTags
  obtain ⟨σ0, h0', tb0, hs0, -⟩ :=
    stepped_W H.toHFrame (PutKit.stepped_refl (X := X c ptr size) (fr := fr) H.toHFrame)
  refine (err_callAt (eo := 528) (fo := 1536) (gc := 62) (gp := 63) (tag := 6) (Q := QE c)
    (B := afterErr1) hp.ok hp.full hp.hin hE H.toPieceCore (by decide) (by decide) (.inl (by decide)) hA rfl h0
    (fun r b n hb i hi ↦ hA.wf.mapped r b n hb i hi) hs0
    rfl H.rsp H.on.df hm hpc rfl ok_entryErr.1 ok_entryErr.2.1
    (lim_frame H.toHFrame h0 (by decide)) ok_entryErr.2.2.1 hrsp
    (by rw [hrdi]; rfl) (by rw [hrcx]; rfl) ((hm.regs .rsi _ hrsi).trans ho.prog)
    (fun i hi ↦ htag i hi) rfl (by decide) (by decide) (by decide) rfl
    (fun _ q hq ↦ by cases hq)
    (fun d ↦ ⟨(gC_other (by decide) (by decide)).trans hg.base,
      (gC_other (by decide) (by decide)).trans hg.sa⟩)).bindR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | h2
  · have h62 : gC [] [] (errResAt 528 62 63) (E0 k c ptr size) st2.data 62 =
        word st2.data.dmem (c.R - 8#64 + BitVec.ofNat 64 (528 + 8)) := by
      rw [gC_cap, Env.base_eq h0]
    refine hp.walk hA2 (obs_cut hp hA2.p) wAfterErr1 ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl ↦ (niche_of rfl (fun _ h ↦ h) hA2 (by decide) h62 hl.2.1.1).elim,
        fun st' hl ↦ ?_, trivial⟩
    obtain ⟨hm', -, hpc'⟩ := hl
    exact .done _ (.inr (.inl ⟨9896, by simp [dynExits], hpc', .outOfMemory, 6, c.s,
      dynE_oom hlt, rfl, exit_of H.toHFrame rfl (fun _ h ↦ h) hA2 (by decide) hm' hpc'
        ok_err1Exit.1 ok_err1Exit.2 (.inl ⟨rfl, ok_err1Leaf.1⟩) (n := 4) (by decide)
        ok_err1Leaf.2.1 ok_err1Leaf.2.2⟩))
  · exact .done _ (.inr (.inr h2))

/-- **The word read not in `K`**: from the observe's cut `obs`, the call of `ExecError::new` of
`NotInK`, then the error exit 9896, or a stop entry in the call. -/
theorem err2_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : Pre c nf)
    (hlt : c.fp + size < maxCells)
    (hnk : ¬ ((AllocKit.obsW c.s (c.fp + size)).c1 = 0 ∧ (AllocKit.obsW c.s (c.fp + size)).c2 = 0))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (GetKit.OD (X c ptr size) fr) g st) :
    Eventually ρ.tr (AllocKit.SpecQ ρ k dynExits c (AllocKit.dynE c.s c.fp nf ptr size))
      st := by
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have ho := ObsKit.ogh hg
  have hv : AllocKit.obsW c.s (c.fp + size) = (GetKit.sl (X c ptr size)).1.word :=
    congrArg ProverAsm.Model.Execute.Cell.word (GetKit.observe_fst (X := X c ptr size))
  obtain ⟨σ1, h1, tb1, hs1, -⟩ := stepped_W H.toHFrame hst
  have h0 : (obs.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [regions_rs (k := k) (B := obs) (rest := []) rfl, hg.base]; rfl
  have hrsp0 : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ (rfl : obs.S.reg .rsp = some (.ptr 0 8))]
    show (obs.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [Env.base_eq h0]
    exact BitVec.sub_add_cancel _ _
  refine hp.walk hA (obs_cut hp hA.p) wObs ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- In `K`: excluded.
    obtain ⟨-, hc, -⟩ := hl
    have h : (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).eval
        (obs.envAt k g st.data) = true := hc.1
    rw [inK_eval (env := obs.envAt k g st.data) (a := .var 26) (b := .var 25) hw.2.2 hw.2.1,
      ← hv] at h
    exact absurd (of_decide_eq_true h) hnk
  · obtain ⟨hm, -, hpc⟩ := hl
    obtain ⟨-, -, -, hrsp, hrdi, hrcx⟩ := ok_obsErr
    obtain ⟨-, htag, -, -, hrsi, -⟩ := ok_errTags
    refine (err_callAt (eo := 192) (fo := 1536) (gc := 62) (gp := 63) (tag := 2) (Q := QE c)
      (A := obs) (B := afterErr2) hp.ok hp.full hp.hin hE H.toPieceCore (by decide) (by decide) (.inl (by decide)) hA
      rfl h0 (rs_mapped H.toHFrame (B := obs) rfl hg.base hg.sa) hs1
      (GetKit.so_seg_own (X := X c ptr size)) hrsp0 hdf hm hpc rfl ok_obsErr.1 ok_obsErr.2.1
      (lim_frame H.toHFrame h0 (by decide)) ok_obsErr.2.2.1 hrsp
      (by rw [hrdi]; rfl) (by rw [hrcx]; rfl) ((hm.regs .rsi _ hrsi).trans ho.prog)
      (fun i hi ↦ htag i hi) rfl (by decide) (by decide) (by decide) rfl
      (fun _ q hq ↦ by cases hq)
      (fun d ↦ ⟨(gC_other (by decide) (by decide)).trans hg.base,
        (gC_other (by decide) (by decide)).trans hg.sa⟩)).bindR fun st2 h2 ↦ ?_
    rcases h2 with hA2 | h2
    · have h62 : gC [] [] (errResAt 192 62 63) (obs.envAt k g st.data) st2.data 62 =
          word st2.data.dmem (c.R - 8#64 + BitVec.ofNat 64 (192 + 8)) := by
        rw [gC_cap, Env.base_eq h0]
      refine hp.walk hA2 (obs_cut hp hA2.p) wAfterErr2 ⟨trivial, trivial, trivial⟩
        ⟨fun st' hl ↦ (niche_of rfl (fun _ h ↦ h) hA2 (by decide) h62 hl.2.1.1).elim,
          fun st' hl ↦ ?_, trivial⟩
      obtain ⟨hm', -, hpc'⟩ := hl
      exact .done _ (.inr (.inl ⟨9896, by simp [dynExits], hpc', _, 2, GetKit.so (X c ptr size),
        dynE_notInK hlt hnk, (Arith.Back.keeps_observe c.s (c.fp + size)).2,
        exit_of H.toHFrame rfl (fun _ h ↦ h) hA2 (by decide) hm' hpc'
          ok_err2Exit.1 ok_err2Exit.2 (.inl ⟨rfl, ok_err2Leaf.1⟩) (n := 8) (by decide)
          ok_err2Leaf.2.1 ok_err2Leaf.2.2⟩))
    · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.AllocDyn
