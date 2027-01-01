module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushE1
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Frees.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Next
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Iface
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's frees

From the put's end (8125, `AtPut`) to the row (8143, `RowPre`): `free` of `place_value`'s block
when its capacity is not zero, then of the prior words' block (capacity `n`) and of the cells'
(capacity `4`), each through R15 (`free`'s address, `Pre.r15`).

- `FW`: the six words the frees read; `FS`: the placed write's state with the temporary blocks
  `T`, the words, RBX the segment;
- `fEnv`, `fEnv_ok`: the walks' template at a state;
- `callPre`: the state at a call (RSP `R - 8`, memory changed only in the return slot): `free`'s
  precondition and `PAt` there;
- `free_step`: one free, from its directive to the next;
- `frees_run`: the three, `AtPut` to `RowPre`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Frees

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The words the frees read**: the cells' pointer and capacity `4`, the prior words' pointer
and capacity `n`, `place_value`'s pointer and capacity. -/
structure FW (c : OpCtx) (cp pp : BitVec 64) (n : Nat) (hv : VecHdr) (d : DataMem) : Prop where
  w96 : WordAt d (c.R + 96#64) 8 cp.toNat
  w112 : WordAt d (c.R + 112#64) 8 4
  w144 : WordAt d (c.R + 144#64) 8 pp.toNat
  w472 : WordAt d (c.R + 472#64) 8 n
  w160 : WordAt d (c.R + 160#64) 8 hv.ptr.toNat
  w512 : WordAt d (c.R + 512#64) 8 hv.cap.toNat

/-- **The frees' state** at `d`, the temporary blocks `T`, the row's words `v`. -/
def FS [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (s : SegMem GPow) (cp pp : BitVec 64) (n : Nat) (hv : VecHdr)
    (v : RowV) (T : List Region) (d : MachineData) : Prop :=
  ∃ σ1 h1 tb1 hk', PAt c la hk ks lanes σ1 h1 s tb1 hk' T d ∧ FW c cp pp n hv d.dmem ∧
    reg d .rbx = c.sa ∧ RowP c d.dmem v

/-- The template's ghosts at `m`: R15, RBX and the six words. -/
def fV (m : MachineData) (cp pp : BitVec 64) (n : Nat) (hv : VecHdr) (j : Nat) : BitVec 64 :=
  if j = 15 then reg m .r15 else if j = 56 then reg m .rbx else if j = 50 then cp
  else if j = 51 then 4#64 else if j = 52 then pp else if j = 53 then BitVec.ofNat 64 n
  else if j = 54 then hv.ptr else if j = 55 then hv.cap else 0

/-- The template's environment at `m`, the return to `i'`. -/
def fEnv [Host] (k : Nat) (R : BitVec 64) (m : MachineData) (cp pp : BitVec 64) (n : Nat)
    (hv : VecHdr) (i' : Nat) : Env :=
  fT.env m [(R - 8#64, 2808)] (fV m cp pp n hv) (Host.addrOf (k + i')).toBitVec

end

public section

variable [Kraken.Labels]

theorem cz_eval {env : Env} (j : Nat) :
    (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = decide (env.vars j = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rfl

omit [Kraken.Labels] in
theorem ne_of_apart {x y : Region} (h : Apart x.1 x.2 y.1 y.2) (hx : 0 < x.2) : x ≠ y := by
  rintro rfl
  have := apart_self_pos h
  omega

omit [Kraken.Labels] in
theorem drop3 {x y z : Region} (hxz : x ≠ z) (hyz : y ≠ z) : tempsAfter [x, y, z] [z] [] = [x, y] := by
  simp [tempsAfter, hxz, hyz]

omit [Kraken.Labels] in
theorem drop2 {x y : Region} (hxy : x ≠ y) : tempsAfter [x, y] [y] [] = [x] := by
  simp [tempsAfter, hxy]

omit [Kraken.Labels] in
theorem drop1 (x : Region) : tempsAfter [x] [x] [] = [] := by
  simp [tempsAfter]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow} {tb1 : Option GPowHdr}
  {T : List Region} {m : MachineData} {v : RowV}

/-- **The template at a state**: well formed, and the state is the template's. -/
theorem fEnv_ok (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {cp pp : BitVec 64}
    {n : Nat} {hv : VecHdr} (W : FW c cp pp n hv m.dmem) (hn : n < 2 ^ 64) (i' : Nat) :
    (fEnv k c.R m cp pp n hv i').WFRo ∧ Match (fEnv k c.R m cp pp n hv i') fT.S m := by
  have hb0 : (fEnv k c.R m cp pp n hv i').base 0 = c.R - 8#64 := Env.base_eq rfl
  have kw : ∀ {o : Nat} {x : BitVec 64} {v : Nat}, WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      x.toNat = v → ∀ i < 8, m.dmem.get? ((fEnv k c.R m cp pp n hv i').base 0 +
        BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) := fun hw hx i hi ↦ by
    rw [hb0]
    exact FrameAddress.known_of_wordAt (FrameAddress.frameW hw) hx i hi
  refine ⟨Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨M.frame.mapped, M.frame.noWrap⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb'), ?_⟩
  refine Tpl.match_of ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [fT] at hp)
    (fun p hp ↦ by simp [fT] at hp) (fun p hp ↦ by simp [fT] at hp) (fun w hw ↦ ?_)
    (fun p hp ↦ by simp [fT] at hp)
  · simp only [fT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf m = (fEnv k c.R m cp pp n hv i').base 0 + BitVec.ofInt 64 8
      rw [hb0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rfl
    · rfl
  · simp only [fT, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kw (o := 96) W.w96 rfl
    · exact kw (o := 112) W.w112 rfl
    · exact kw (o := 144) W.w144 rfl
    · exact kw (o := 472) W.w472 (by show (BitVec.ofNat 64 n).toNat = n; rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn])
    · exact kw (o := 160) W.w160 rfl
    · exact kw (o := 512) W.w512 rfl

/-- **A frame byte at `R + o`** is not the return slot (`R - 8` to `R`). -/
theorem not_ret (H : OpPre c) {o len : Nat} (hl : 0 < len) (hol : o + len ≤ 2800) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 o) len p) :
    ¬ ((c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 8) := by
  have HF := H.toHFrame
  obtain ⟨nw, e, -⟩ := Arith.frame_range HF hl hol
  have hT := HF.on.rt.1.1
  rw [HF.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have := (ProverX64V3Clmul.Runtime.inRange_iff nw).1 hp
  rw [e] at this
  rw [e8]
  omega

/-- **A frame word at `R + o`** off the return slot and off `G` is kept by a leaf writing the
return slot and a call whose gift is `G`. -/
theorem word_keep (H : OpPre c) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    {m1 m2 : MachineData} (hso : ∀ p, ¬ ((c.R - 8#64).toNat ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + 8) → m1.dmem.get? p = m.dmem.get? p)
    (hk1 : Kept m.dmem m1.dmem) (hr1 : rspOf m1 = c.R - 8#64) {σ2 : RtState}
    {G Gr : BitVec 64 → Prop} (hrt : RtPostRel c.rt c.S σ1 σ2 G Gr m1 m2)
    (hG : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ G p) {o v : Nat} (ho : o + 8 ≤ 2800)
    (hw : WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v) :
    WordAt m2.dmem (c.R + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    obtain ⟨-, -, hin⟩ := Arith.frame_range H.toHFrame (o := o) (k := 8) (by decide) ho
    have hp := inRange_off0 (b := c.R + BitVec.ofNat 64 o) (n := 8) hi
    have hF := hin _ hp
    rw [Cells.frame_keep_call M hk1 hr1 hrt hF (hG _ hF)]
    exact hso _ (not_ret H (by decide) ho hp)

/-- **A frame byte at `R + o`**, as `word_keep`. -/
theorem byte_keep (H : OpPre c) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    {m1 m2 : MachineData} (hso : ∀ p, ¬ ((c.R - 8#64).toNat ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + 8) → m1.dmem.get? p = m.dmem.get? p)
    (hk1 : Kept m.dmem m1.dmem) (hr1 : rspOf m1 = c.R - 8#64) {σ2 : RtState}
    {G Gr : BitVec 64 → Prop} (hrt : RtPostRel c.rt c.S σ1 σ2 G Gr m1 m2)
    (hG : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ G p) {o : Nat} (ho : o < 2800) :
    m2.dmem.get? (c.R + BitVec.ofNat 64 o) = m.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  obtain ⟨-, -, hin⟩ := Arith.frame_range H.toHFrame (o := o) (k := 1) (by decide) (by omega)
  have hp : InRange (c.R + BitVec.ofNat 64 o) 1 (c.R + BitVec.ofNat 64 o) := by
    have := inRange_off0 (b := c.R + BitVec.ofNat 64 o) (n := 1) (i := 0) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hF := hin _ hp
  rw [Cells.frame_keep_call M hk1 hr1 hrt hF (hG _ hF)]
  exact hso _ (not_ret H (by decide) (by omega) hp)

/-- **At a call**: RSP `R - 8`, memory changed since `m` only in the return slot, R15 and the
direction flag kept: the state with RSP `R` at the call's memory, and the callee's
`SegCallPre`. -/
theorem callPre (H : OpPre c) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {m1 : MachineData}
    (hk1 : Kept m.dmem m1.dmem)
    (hso : ∀ p, ¬ ((c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 8) →
      m1.dmem.get? p = m.dmem.get? p)
    (hr1 : rspOf m1 = c.R - 8#64) (hr15 : reg m1 .r15 = reg m .r15) (hdf : m1.df = false) :
    SameOutside m.dmem m1.dmem (OwnW c T) ∧
      SegCallPre c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1 := by
  have hX : ∀ p, ((c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 8) →
      OwnW c T p := fun p hp ↦ .inl (Cells.fw_of_fwOk H (q := (0, 0, 8)) (by decide)
        (by simpa using hp.1) (by simpa using hp.2))
  have hso1 : SameOutside m.dmem m1.dmem (OwnW c T) := fun p hp ↦
    (hso p fun h ↦ hp (hX p h))
  let m1' : MachineData := { m1 with regs := m1.regs.set64 .rsp c.R }
  have hr1' : rspOf m1' = c.R :=
    show (m1.regs.set64 .rsp c.R).get64 .rsp = _ from get64_set64_self _ _ _
  have M1 : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m1' :=
    PAt.of_writes M hk1 hso1 (fun _ h ↦ h) hr1' hdf
      (by
        show (m1.regs.set64 .rsp c.R).get64 .r15 = _
        rw [get64_set64_ne _ _ (by decide : Reg64.rsp ≠ Reg64.r15)]
        exact hr15)
      (M.segW.of_agree fun i hi ↦ hso _ (not_ret H (o := 0) (len := 8) (by decide) (by decide) (by
        have := inRange_off0 (b := c.R + BitVec.ofNat 64 0) (n := 8) hi
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this ⊢
        exact this)))
  exact ⟨hso1, SegOn.call M1.on M1.frame hr1' M1.align hr1 hdf (fun _ h ↦ h) (fun _ _ ↦ rfl)⟩

/-- **One free** (see the module's docstring), its capacity's ghost `cv` (value `vc`) and its
pointer's `pv` (value `vp`), the block `(vp, sz)` of `T` when `vc` is not zero; the temporary
blocks after it `T'`. -/
theorem free_step (hp : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 1 1) (H : OpPre c) (hF : c.rt.budget ≤ c.S)
    (hr15 : reg c.m0 .r15 = (Kraken.label! "free").toBitVec) {i i' cv pv : Nat} {S0 S1 : SState}
    (hw : run code jtF [i'] i fT.S = some
      [⟨[(SBool.cmp .eq .W64 (.var cv) (.lit 0), true)], S0, .at i'⟩,
        ⟨[(SBool.cmp .eq .W64 (.var cv) (.lit 0), false)], S1, .callAt (.var 15) i'⟩])
    (h0 : skipLeafOk S0 = true) (h1c : callLeafOk S1 pv = true)
    {cp pp : BitVec 64} {n : Nat} {hv : VecHdr} (hn : n < 2 ^ 64) {vc vp : BitVec 64}
    (hcv : ∀ m, fV m cp pp n hv cv = vc) (hpv : ∀ m, fV m cp pp n hv pv = vp) {sz : Nat}
    (hblk : vc ≠ 0 → (vp, sz) ∈ T) {T' : List Region} (hT0 : vc = 0 → T' = T)
    (hT1 : vc ≠ 0 → tempsAfter T [(vp, sz)] [] = T') {m : MachineData}
    (S : FS c la hk ks lanes s cp pp n hv v T m) :
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + i') ∧ FS c la hk ks lanes s cp pp n hv v T' st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨σ1, h1, tb1, hk', M, W, hrbx, hrow⟩ := S
  obtain ⟨hwf, hm⟩ := fEnv_ok (k := k) M W hn i'
  set E := fEnv k c.R m cp pp n hv i' with hE
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq rfl
  have hv15 : E.vars 15 = reg m .r15 := rfl
  have hv56 : E.vars 56 = reg m .rbx := rfl
  have hnw : NoWrap (c.R - 8#64) 2808 := M.frame.noWrap
  -- a leaf's memory: changed in its ranges `lim` only
  have leafMem : ∀ {S : SState} {lim : List (Nat × Nat × Nat)} {d : MachineData},
      Match E S d → writesWithin S lim = true →
      SameOutside m.dmem d.dmem (fun a ↦ ∃ p ∈ lim, ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) := fun hm' hl ↦
    hm'.sameOutside_within hwf hl
  refine hp.toUnder.walk_then hw hwf (env_in fun b hb ↦ by
    rw [List.mem_singleton.1 (show b ∈ [(c.R - 8#64, 2808)] from hb)]; exact hp.toUnder.frame _ le_rfl) ⟨trivial, rfl, trivial⟩ rfl hm
    ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `vc = 0`: past the call
    obtain ⟨hm0, ⟨hc, -⟩, hpc⟩ := hl
    dsimp only at hc
    rw [cz_eval, show E.vars cv = vc from hcv m] at hc
    have hvc : vc = 0 := by simpa using hc
    simp only [skipLeafOk, Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨⟨hrsp, hr15'⟩, hrbx'⟩, hwl⟩ := h0
    have hsame : ∀ a, st'.data.dmem.get? a = m.dmem.get? a := fun a ↦
      leafMem hm0 hwl a fun ⟨_, hq, _⟩ ↦ by cases hq
    refine .done _ (.inl ⟨hpc, ?_⟩)
    rw [hT0 hvc]
    have hrsp' : rspOf st'.data = c.R := by
      show st'.data.regs.get64 .rsp = _
      rw [hm0.regs .rsp _ hrsp]
      show E.base 0 + BitVec.ofInt 64 8 = _
      rw [hb0]; exact BitVec.sub_add_cancel _ _
    refine ⟨σ1, h1, tb1, hk', PAt.of_writes M (hm0.kept_ro hwf) (X := fun _ ↦ False)
      (fun a _ ↦ hsame a) (fun _ h ↦ h.elim) hrsp' (hm0.df.trans M.df)
      (by show st'.data.regs.get64 .r15 = _; rw [hm0.regs .r15 _ hr15']; rfl)
      (M.segW.of_agree fun i _ ↦ hsame _),
      ⟨W.w96.of_agree fun i _ ↦ hsame _, W.w112.of_agree fun i _ ↦ hsame _,
        W.w144.of_agree fun i _ ↦ hsame _, W.w472.of_agree fun i _ ↦ hsame _,
        W.w160.of_agree fun i _ ↦ hsame _, W.w512.of_agree fun i _ ↦ hsame _⟩, ?_,
      hrow.agree fun o _ _ ↦ hsame _⟩
    show st'.data.regs.get64 .rbx = _
    rw [hm0.regs .rbx _ hrbx']
    exact hrbx
  · -- `vc ≠ 0`: `free` of the block
    obtain ⟨hm1, ⟨hc, -⟩, hpc⟩ := hl
    dsimp only at hc
    rw [cz_eval, show E.vars cv = vc from hcv m] at hc
    have hvc : vc ≠ 0 := by simpa using hc
    have hb := hblk hvc
    simp only [callLeafOk, Bool.and_eq_true, beq_iff_eq] at h1c
    obtain ⟨⟨⟨⟨hrsp, hrdi⟩, hr15'⟩, hrbx'⟩, hwl⟩ := h1c
    have hso : ∀ p, ¬ ((c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 8) →
        st1.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
      leafMem hm1 hwl p fun ⟨q, hq, b, sz, hbq, h1, h2⟩ ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        have hbq' : (some (c.R - 8#64, 2808) : Option (BitVec 64 × Nat)) = some (b, sz) := hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq'
        obtain ⟨rfl, rfl⟩ := hbq'
        exact hp ⟨by simpa using h1, by simpa using h2⟩
    have hk1 := hm1.kept_ro hwf
    have hr1 : rspOf st1.data = c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]; exact BitVec.add_zero _
    have hr15m : reg st1.data .r15 = reg m .r15 := by
      show st1.data.regs.get64 .r15 = _; rw [hm1.regs .r15 _ hr15']; rfl
    have hrbxm : reg st1.data .rbx = reg m .rbx := by
      show st1.data.regs.get64 .rbx = _; rw [hm1.regs .rbx _ hrbx']; rfl
    have hrdiv : reg st1.data .rdi = vp := by
      show st1.data.regs.get64 .rdi = _; rw [hm1.regs .rdi _ hrdi]; exact hpv m
    have hdf1 : st1.data.df = false := hm1.df.trans M.df
    obtain ⟨hso1, SC⟩ := callPre H M hk1 hso hr1 hr15m hdf1
    have hbL := mem_L_of_T (la := la) (hk' := hk') hb
    obtain ⟨hmap, hnwb, hpos⟩ := M.mapped _ hbL
    have hlive : (vp, sz) ∈ σ1.live := (M.live _ (List.mem_append_right _ hb)).1
    have ht : Int64.ofBitVec ((Sym.var 15).eval E) = Kraken.label! "free" := by
      show Int64.ofBitVec (reg m .r15) = _
      rw [M.r15, hr15, Int64.ofBitVec_toBitVec]
    have hE : c.rt = ρ.rt := hp.hin.rt
    have hFn := hp.ok.free c.S (hE ▸ hF) σ1 sz
    rw [← hE] at hFn
    obtain ⟨-, hstk, hnF, hkr⟩ := M.free_in hp hR hrm SC.toSegOn hr1 hb
    refine NativeRustcX64.Sym.Cfg.call_leafSR (env := E) (Stp := ρ.Stp) (l := "free") ⟨hpc.1.trans ht, hpc.2⟩ (RowKit.specOrStop_of hFn)
      ⟨⟨SC.rt, by rw [hrdiv]; exact hlive, by rw [hrdiv]; exact hstk, (by call_rule hdf1), by rw [hrdiv]; exact hnF⟩, hp.hin.onStk hr1⟩
      (fun st2 hpc2 hrsp2 hq ↦ .done _ (.inl ⟨hpc2.trans rfl, ?_⟩)) fun st h ↦ .done _ (.inr h)
    obtain ⟨⟨σ2, hcase, hhkF⟩, hdf2⟩ := hq
    rw [hrdiv] at hcase
    rcases hcase with ⟨h0, -⟩ | ⟨-, hrt, hlv⟩
    · exact absurd h0 ((M.on.rt.2.2.1).2.2 _ hlive).2.2.1
    have hGf : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ InRange vp sz p :=
      fun p hf hg ↦ M.T_not_frame ⟨_, hb, hg⟩ hf
    have hla := M.on.rt.2.2.1
    have hseg2 : WordAt st2.data.dmem c.R 8 c.sa.toNat := by
      have h0 : WordAt m.dmem (c.R + BitVec.ofNat 64 0) 8 c.sa.toNat := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW
      have := word_keep H M hso hk1 hr1 hrt hGf (o := 0) (by decide) h0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    have M2 := PAt.call M hk1 hso1 (fun _ h ↦ h) hr1 hrt (hkr hrt) (fun _ h ↦ h) (old := [(vp, sz)]) (new := [])
      (fun p hp ↦ .inr ⟨_, List.mem_singleton_self _, hp⟩)
      (fun p hp hf ↦ (hGf p hf hp).elim)
      (fun b hb' ↦ by rw [List.mem_singleton.1 hb']; exact hb)
      (fun b ↦ by rw [hlv, mem_erase_iff hla.2.1 hpos]; simp)
      (fun _ h ↦ by cases h) ⟨(fun _ h ↦ by cases h), List.Pairwise.nil⟩
      (by rw [hrsp2, hr1]; exact BitVec.sub_add_cancel _ _) hdf2
      ((hrt.1.1 .r15 (by decide)).trans hr15m)
      hseg2 hhkF
    rw [hT1 hvc] at M2
    refine ⟨σ2, h1, tb1, hk', M2, ⟨word_keep H M hso hk1 hr1 hrt hGf (o := 96) (by decide) W.w96,
      word_keep H M hso hk1 hr1 hrt hGf (o := 112) (by decide) W.w112,
      word_keep H M hso hk1 hr1 hrt hGf (o := 144) (by decide) W.w144,
      word_keep H M hso hk1 hr1 hrt hGf (o := 472) (by decide) W.w472,
      word_keep H M hso hk1 hr1 hrt hGf (o := 160) (by decide) W.w160,
      word_keep H M hso hk1 hr1 hrt hGf (o := 512) (by decide) W.w512⟩, ?_,
      hrow.agree fun o _ h2 ↦ byte_keep H M hso hk1 hr1 hrt hGf h2⟩
    exact (hrt.1.1 .rbx (by decide)).trans (hrbxm.trans hrbx)

/-- `Eventually` from a state given by its pc. -/
theorem from_pc {P : MachineState → Prop} {i : Nat} {Q : MachineData → Prop}
    (h : ∀ m, Q m → Eventually ρ.tr P ⟨m, Host.addrOf (k + i)⟩) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hQ : Q st.data) : Eventually ρ.tr P st := by
  obtain ⟨d, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  exact h d hQ

/-- **The frees** (8125 to 8143): from `AtPut`, `free` of the three temporary blocks, to the
row with `RowPre`. -/
theorem frees_run (hp : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 1 1) (H : OpPre c) (hF : c.rt.budget ≤ c.S)
    (hr15 : reg c.m0 .r15 = (Kraken.label! "free").toBitVec) {cc : Fin 8} {m : MachineData}
    (hA : AtPut c la hk ks lanes cc v s m) :
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8143) ∧ RowPre c la hk ks lanes v s st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 8125)⟩ := by
  obtain ⟨σ1, h1, tb1, hk', cp, pp, hv, M, ⟨wcp, wcap, wpp, wn⟩, w512, w160, hrbx, hrow⟩ := hA
  have hn := placedCells_le cc
  have hn64 : placedCells cc < 2 ^ 64 := Nat.lt_of_le_of_lt hn.2 (by decide)
  set n := placedCells cc with hnd
  set x : Region := (cp, 16) with hx
  set y : Region := (pp, 16 * n) with hy
  set z : Region := (hv.ptr, 16 * hv.cap.toNat) with hz
  have hT : cpBlocks cc cp pp ++ hv.block 16 = [x, y] ++ hv.block 16 := rfl
  have hblk1 : hv.cap ≠ 0 → hv.block 16 = [z] := fun h ↦ by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h
    · rfl
  have hblk0 : hv.cap = 0 → hv.block 16 = [] := fun h ↦ by
    unfold VecHdr.block
    split
    · rfl
    · exact absurd h ‹_›
  have hd := M.tempsDisj.2
  have hpos := M.tempsPos
  rw [hT] at hd hpos
  have hxy : x ≠ y := ne_of_apart ((List.pairwise_cons.1 hd).1 y (by simp))
    (hpos x (by simp))
  have hxz : hv.cap ≠ 0 → x ≠ z := fun h ↦ ne_of_apart ((List.pairwise_cons.1 hd).1 z
    (by rw [hblk1 h]; simp)) (hpos x (by simp))
  have hyz : hv.cap ≠ 0 → y ≠ z := fun h ↦ ne_of_apart
    ((List.pairwise_cons.1 (List.pairwise_cons.1 hd).2).1 z (by rw [hblk1 h]; simp))
    (hpos y (by simp))
  have W : FW c cp pp n hv m.dmem := ⟨wcp, wcap, wpp, wn, w160, w512⟩
  have S0 : FS c la hk ks lanes s cp pp n hv v (cpBlocks cc cp pp ++ hv.block 16) m :=
    ⟨σ1, h1, tb1, hk', M, W, hrbx, hrow⟩
  have hn0 : BitVec.ofNat 64 n ≠ 0 := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    simp at this; omega
  refine (free_step (i := 8125) (i' := 8131) (cv := 55) (pv := 54) hp hR hrm H hF hr15 wF0 f0_skip
    f0_call hn64 (vc := hv.cap) (vp := hv.ptr) (sz := 16 * hv.cap.toNat) (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun h ↦ by rw [hT, hblk1 h]; exact List.mem_append_right _ (List.mem_singleton_self _))
    (T' := [x, y])
    (fun h ↦ by rw [hT, hblk0 h]; rfl) (fun h ↦ by rw [hT, hblk1 h]; exact drop3 (hxz h) (hyz h))
    S0).bindR fun st h ↦ h.elim (fun ⟨hpc, S1⟩ ↦ from_pc (fun m S ↦ ?_) hpc S1) fun h ↦ .done _ (.inr h)
  refine (free_step (i := 8131) (i' := 8137) (cv := 53) (pv := 52) hp hR hrm H hF hr15 wF1 f1_skip
    f1_call hn64 (vc := BitVec.ofNat 64 n) (vp := pp) (sz := 16 * n) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ List.mem_cons_of_mem _ (List.mem_singleton_self _)) (T' := [x])
    (fun h ↦ absurd h hn0)
    (fun _ ↦ drop2 hxy) S).bindR fun st h ↦ h.elim (fun ⟨hpc, S2⟩ ↦ from_pc (fun m S ↦ ?_) hpc S2) fun h ↦ .done _ (.inr h)
  refine (free_step (i := 8137) (i' := 8143) (cv := 51) (pv := 50) hp hR hrm H hF hr15 wF2 f2_skip
    f2_call hn64 (vc := 4#64) (vp := cp) (sz := 16) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ List.mem_singleton_self _) (T' := []) (fun h ↦ absurd h (by decide)) (fun _ ↦ drop1 x) S).monoR
    fun st h ↦ h.imp_left fun ⟨hpc, _, _, _, _, M2, _, hrbx2, hrow2⟩ ↦
      ⟨hpc, { M2.toMidL with rbx := hrbx2, rowP := hrow2 }⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Frees
