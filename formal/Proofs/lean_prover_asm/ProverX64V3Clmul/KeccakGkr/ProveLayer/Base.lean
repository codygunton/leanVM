module

public import ProverX64V3Clmul.KeccakGkr.Skip.Calls
public import ProverX64V3Clmul.KeccakGkr.Skip.InitCall
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.KeepsBy
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipSite
import ProverAsm.Heavy

/-!
# `prove_layer`'s state between cuts (x86-64)

`LSt c r X dr m0 σ m`: the machine `m` with the runtime at `σ`, in `prove_layer`'s frame (the
dispatch's `DispCtx`, `skipK`), RSP the frame's offset `r` (`16`; `8` at a callee's entry): the bytes
`X` of the caller hold what they held in `m0`, and so does the frame off the ranges `dr`.

- `LSt.walk`: across a walk that writes only the frame, in the ranges `dr'`.
- `LSt.rtPre`, `LSt.call`: a callee's precondition on the runtime, and the state at its return.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)

public section

/-- An offset off the ranges `dr`. -/
@[expose] def OffR (dr : List (Nat × Nat)) (j : Nat) : Prop := ∀ ab ∈ dr, ¬ (ab.1 ≤ j ∧ j < ab.2)

/-- **The state between cuts** (see the module's docstring). -/
structure LSt [Kraken.Labels] (c : DispCtx) (r : Nat) (X : BitVec 64 → Prop) (dr : List (Nat × Nat))
    (m0 : MachineData) (σ : RtState) (m : MachineData) : Prop where
  fr : FrameOk skipK c
  off : ∀ q, X q → ¬ skipK.Stk c q
  rsp : rspOf m = c.base + BitVec.ofNat 64 r
  df : m.df = false
  rbp : reg m .rbp = reg m0 .rbp
  stk : ∀ q, skipK.Stk c q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1
  rt : RtAt c.rt σ m.dmem
  keep : ∀ q, X q → m.dmem.get? q = m0.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σ.own q
  low : (0, 16) ∈ dr
  frame : ∀ j < 74480, OffR dr j →
    m.dmem.get? (c.base + BitVec.ofNat 64 j) = m0.dmem.get? (c.base + BitVec.ofNat 64 j)
  hole : HoleKept m0 m

variable [Kraken.Labels] {c : DispCtx} {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)}
  {m0 m m' : MachineData} {σ σ' : RtState}

theorem gotApart_ne {q : BitVec 64} (h : GotApart q 1) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : q ≠ gotAddr l + BitVec.ofNat 64 i := fun e ↦
  h l hl i hi (by rw [← e]; unfold InRange; simp)

/-- A word of the frame off the ranges is the start's. -/
theorem LSt.word (h : LSt c r X dr m0 σ m) {o n v : Nat} (ho : o + n ≤ 74480)
    (hoff : ∀ i < n, OffR dr (o + i)) (hw : WordAt m0.dmem (c.base + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.base + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [add_add_ofNat]
    exact h.frame _ (by omega) (hoff i hi)

/-- A word of the caller's bytes is the start's. -/
theorem LSt.wordX (h : LSt c r X dr m0 σ m) {a : BitVec 64} {n v : Nat}
    (hX : ∀ i < n, X (a + BitVec.ofNat 64 i)) (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree fun i hi ↦ (h.keep _ (hX i hi)).1

/-- **Across writes** in the frame's ranges `dr'` and in bytes `D` off the caller's, the stack, the
runtime's and the GOT slots. -/
theorem LSt.writesD (h : LSt c r X dr m0 σ m) {r' : Nat} {dr' : List (Nat × Nat)} {D : BitVec 64 → Prop}
    (hsub : ∀ ab ∈ dr, ab ∈ dr') (hr : rspOf m' = c.base + BitVec.ofNat 64 r') (hdf : m'.df = false) (hbp : reg m' .rbp = reg m .rbp)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange c.base 74480 q ∨ D q))
    (hD : ∀ q, D q → ¬ X q ∧ ¬ skipK.Stk c q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ (m.dmem.get? q).isSome)
    (hf : ∀ j < 74480, OffR dr' j →
      m'.dmem.get? (c.base + BitVec.ofNat 64 j) = m.dmem.get? (c.base + BitVec.ofNat 64 j)) :
    LSt c r' X dr' m0 σ m' := by
  have hst : ∀ q, InRange c.base 74480 q → skipK.Stk c q := fun q hq ↦ h.fr.frame_stk hq
  obtain ⟨hinv, hla, hgs⟩ := h.rt
  refine ⟨h.fr, h.off, hr, hdf, hbp.trans h.rbp, fun q hq ↦ ⟨hk q (h.stk q hq).1, (h.stk q hq).2⟩,
    ⟨c.rt.inv_frame σ _ _ hinv fun q hq ↦ hs q fun h' ↦ h'.elim (fun h' ↦ (h.stk q (hst q h')).2.1 hq)
      fun h' ↦ (hD q h').2.2.1 hq,
      LiveApart.of_kept hla hk, GotSlots.of_sameOutside hgs hs fun l hl i hi h' ↦ h'.elim
        (fun h' ↦ gotApart_ne (h.stk _ (hst _ h')).2.2 hl hi rfl)
        fun h' ↦ gotApart_ne (hD _ h').2.2.2.1 hl hi rfl⟩, fun q hq ↦ ?_, hsub _ h.low, fun j hj ho ↦
      (hf j hj ho).trans (h.frame j hj fun ab hab ↦ ho ab (hsub ab hab)),
    h.hole.trans (HoleKept.of_sameOutside hs fun q hq ↦ hq.elim (fun h' ↦ (h.stk q (hst q h')).1)
      fun h' ↦ (hD q h').2.2.2.2)⟩
  have he := hs q fun h' ↦ h'.elim (fun h' ↦ h.off q hq (hst q h')) fun h' ↦ (hD q h').1 hq
  exact ⟨he.trans (h.keep q hq).1, by rw [he]; exact (h.keep q hq).2.1, (h.keep q hq).2.2⟩

/-- `LSt.writesD` with the frame's writes only. -/
theorem LSt.writes (h : LSt c r X dr m0 σ m) {r' : Nat} {dr' : List (Nat × Nat)}
    (hsub : ∀ ab ∈ dr, ab ∈ dr') (hr : rspOf m' = c.base + BitVec.ofNat 64 r') (hdf : m'.df = false) (hbp : reg m' .rbp = reg m .rbp)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (InRange c.base 74480))
    (hf : ∀ j < 74480, OffR dr' j →
      m'.dmem.get? (c.base + BitVec.ofNat 64 j) = m.dmem.get? (c.base + BitVec.ofNat 64 j)) :
    LSt c r' X dr' m0 σ m' :=
  h.writesD (D := fun _ ↦ False) hsub hr hdf hbp hk (fun q hq ↦ hs q fun h' ↦ hq (.inl h')) (fun _ h ↦ h.elim) hf

/-- **Across a walk that writes only the frame**, in the ranges `dr'`. -/
theorem LSt.walk (h : LSt c r X dr m0 σ m) {env : Env} {S : SState} (hm : Match env S m')
    (hwf : env.WFRo) (h0 : env.mem0 = m.dmem) (hd : env.df = m.df)
    (hb : env.regions[0]? = some (c.base, 74480)) (hwi : writesIn [0] S = true) {ws dr' : List (Nat × Nat)}
    (hko : keepsBy 0 74480 ws S.mem = true) (hsub : ∀ ab ∈ dr, ab ∈ dr') (hws : ∀ ab ∈ ws, ab ∈ dr')
    {r' : Nat} (hsp : S.reg .rsp = some (.ptr 0 (r' : Int)))
    (hrb : S.reg .rbp = some (.reg .rbp)) (hrg : env.regs .rbp = reg m .rbp := by rfl) : LSt c r' X dr' m0 σ m' := by
  refine h.writes hsub ((hm.regs .rsp _ hsp).trans ?_) (hm.df.trans (hd.trans h.df))
    ((hm.regs .rbp _ hrb).trans hrg) (h0 ▸ hm.kept_ro hwf) (fun q hq ↦ ?_) fun j hj ho ↦ ?_
  · show env.base 0 + BitVec.ofInt 64 (r' : Int) = _
    rw [Env.base_eq hb, BitVec.ofInt_natCast]
  · rw [get?_of_unwritten hm hwf hwi fun r hr b sz hb' hin ↦ ?_, h0]
    rw [List.mem_singleton] at hr; subst hr; rw [hb] at hb'; cases hb'; exact hq hin
  · have := hm.mem 0 c.base 74480 hb j hj
    unfold memByte at this
    rw [keepsBy_none hko hj fun ab hab ↦ ho ab (hws ab hab), h0] at this
    exact this

/-- **A callee's precondition on the runtime**, at its entry. -/
theorem LSt.rtPre (h : LSt c 8 X dr m0 σ m) {Si : Nat} (hSi : Si + 8 ≤ c.S) : RtPre c.rt Si σ m := by
  obtain ⟨hinv, hla, hgs⟩ := h.rt
  have hst : ∀ q, scratchRet m Si q → skipK.Stk c q := fun q hq ↦ scratchRet_stk h.fr h.rsp hSi hq
  exact ⟨stackOk_of h.fr h.rsp hSi fun q hq ↦ (h.stk q hq).1, hinv, hla, fun q hq ↦ (h.stk q (hst q hq)).2.1, hgs,
    fun l hl i hi hq ↦ gotApart_ne (h.stk _ (hst _ hq)).2.2 hl hi rfl⟩

/-- **The state after what may run on the stack below the frame** (`Z`: any byte of the stack but the frame's from `16` on), from its effect: it writes `Z`, the frame's ranges
`dr` and bytes `D` off the caller's and the stack, and it may take the bytes `G`, off both too. -/
theorem LSt.callZ (h : LSt c r X dr m0 σ m) {Z W G D : BitVec 64 → Prop} (hF : Skip.Frame c.rt σ σ' W G m m') (hr : rspOf m' = c.base + 16#64)
    (hdf : m'.df = false) (hbp : reg m' .rbp = reg m .rbp) (hZ : ∀ q, Z q → skipK.Stk c q ∧ ∀ j < 74480, 16 ≤ j → q ≠ c.base + BitVec.ofNat 64 j)
    (hW : ∀ q, W q → Z q ∨ (∃ ab ∈ dr, ∃ j < 74480, ab.1 ≤ j ∧ j < ab.2 ∧
      q = c.base + BitVec.ofNat 64 j) ∨ D q)
    (hD : ∀ q, D q → ¬ X q ∧ ¬ skipK.Stk c q) (hG : ∀ q, G q → ¬ X q ∧ ¬ skipK.Stk c q) :
    LSt c 16 X dr m0 σ' m' := by
  have hown : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ G q → ¬ σ'.own q := fun q h1 h2 h3 ho ↦ by
    rcases hF.2.2.2.2.1 q ho with h' | h' | h'
    · exact h2 h'
    · exact not_isNone_of_isSome h1 h'
    · exact h3 h'
  refine ⟨h.fr, h.off, hr, hdf, hbp.trans h.rbp, fun q hq ↦ ?_, ⟨hF.2.1, hF.2.2.1, hF.2.2.2.2.2.1⟩, fun q hq ↦ ?_, h.low,
    fun j hj ho ↦ ?_, h.hole.trans hF.hole⟩
  · obtain ⟨h1, h2, h3⟩ := h.stk q hq
    have hg : ¬ G q := fun h' ↦ (hG q h').2 hq
    exact ⟨hF.1 q (fun h' ↦ h'.elim h2 hg) h1, hown q h1 h2 hg, h3⟩
  · obtain ⟨h1, h2, h3⟩ := h.keep q hq
    have hg : ¬ G q := fun h' ↦ (hG q h').1 hq
    refine ⟨(hF.2.2.2.1 q fun h' ↦ ?_).trans h1, hF.1 q (fun h' ↦ h'.elim h3 hg) h2, hown q h2 h3 hg⟩
    rcases h' with h' | h' | h' | h'
    · exact h3 h'
    · rcases hW q h' with h' | ⟨ab, -, j, hj, -, -, rfl⟩ | h'
      · exact h.off q hq (hZ q h').1
      · exact h.off _ hq (h.fr.frame_stack hj)
      · exact (hD q h').1 hq
    · exact hg h'
    · exact not_isNone_of_isSome h2 h'
  · have hsj := h.fr.frame_stack (o := j) hj
    obtain ⟨h1, h2, h3⟩ := h.stk _ hsj
    refine (hF.2.2.2.1 _ fun h' ↦ ?_).trans (h.frame j hj ho)
    rcases h' with h' | h' | h' | h'
    · exact h2 h'
    · have hbj := h.fr.base_add (o := j) hj
      rcases hW _ h' with h' | ⟨ab, hab, j', hj', h1', h2', he⟩ | h'
      · refine ho _ h.low ⟨Nat.zero_le _, ?_⟩
        by_contra hj16
        exact (hZ _ h').2 j hj (by simpa using hj16) rfl
      · have := congrArg BitVec.toNat he
        rw [hbj, h.fr.base_add hj'] at this
        obtain rfl : j = j' := by omega
        exact ho ab hab ⟨h1', h2'⟩
      · exact (hD _ h').2 hsj
    · exact (hG _ h').2 hsj
    · exact not_isNone_of_isSome h1 h'

/-- **The state at a callee's return**, from its effect: it writes its stack, the frame's ranges
`dr` and bytes `D` off the caller's and the stack, and it may take the bytes `G`, off both too. -/
theorem LSt.call (h : LSt c 8 X dr m0 σ m) {Si : Nat} (hSi : Si + 8 ≤ c.S)
    {W G D : BitVec 64 → Prop} (hF : Skip.Frame c.rt σ σ' W G m m') (hr : rspOf m' = rspOf m + 8#64)
    (hdf : m'.df = false) (hbp : reg m' .rbp = reg m .rbp)
    (hW : ∀ q, W q → scratch m Si q ∨ (∃ ab ∈ dr, ∃ j < 74480, ab.1 ≤ j ∧ j < ab.2 ∧
      q = c.base + BitVec.ofNat 64 j) ∨ D q)
    (hD : ∀ q, D q → ¬ X q ∧ ¬ skipK.Stk c q) (hG : ∀ q, G q → ¬ X q ∧ ¬ skipK.Stk c q) :
    LSt c 16 X dr m0 σ' m' := by
  have h16 : rspOf m' = c.base + 16#64 := by rw [hr, h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  refine h.callZ hF h16 hdf hbp (fun q hq ↦ ⟨scratchRet_stk h.fr h.rsp hSi (scratchRet_of_scratch hq), fun j hj h1 e ↦ ?_⟩) hW hD hG
  subst e
  have hbj := h.fr.base_add (o := j) hj
  rcases callee_low h.fr h.rsp hSi hq with h' | h'
  · have := h.fr.top
    have := h.fr.f24
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hbj] at h'
    omega
  · have := (h.fr.out_stack h').2
    omega

omit [Kraken.Labels] in
/-- **A callee's stack and return address** from region `0`'s `8`: the frame's lowest `16` bytes or
the callees' stack below the frame. -/
theorem scratchRet_low {K : DispSite} (hf : FrameOk K c) {m : MachineData} (hr : rspOf m = c.base + 8#64) {Si : Nat}
    (hSi : Si + 8 ≤ c.S) {q : BitVec 64} (h : scratchRet m Si q) :
    InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q := by
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
  have hs := hf.stk_iff.mp (scratchRet_stk hf hr hSi h)
  by_cases hq : c.base.toNat ≤ q.toNat
  · refine .inl ?_
    unfold scratchRet InRange at h
    rw [hr] at h
    unfold InRange
    bv_omega
  · exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)

/-- A frame byte from offset `16` on is off a callee's stack. -/
theorem LSt.offScratch (h : LSt c 8 X dr m0 σ m) {Si : Nat} (hSi : Si + 8 ≤ c.S) {o : Nat} (h16 : 16 ≤ o)
    (ho : o < 74480) : ¬ scratchRet m Si (c.base + BitVec.ofNat 64 o) := fun hq ↦ by
  have hb := h.fr.base_add (o := o) ho
  have := h.fr.top; have := h.fr.f24
  rcases scratchRet_low h.fr h.rsp hSi hq with hq | hq
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
    omega
  · have := (h.fr.out_stack hq).2
    omega

/-- The frame's bytes are off the GOT slots. -/
theorem LSt.gotFrame (h : LSt c r X dr m0 σ m) {o n : Nat} (ho : o + n ≤ 74480) :
    GotApart (c.base + BitVec.ofNat 64 o) n := fun l hl i hi hin ↦ by
  obtain ⟨j, hj, he⟩ := Skip.eq_add_of_inRange hin
  rw [add_add_ofNat] at he
  exact gotApart_ne (h.stk _ (h.fr.frame_stack (o := o + j) (show o + j < 74480 by omega))).2.2 hl hi he.symm

/-- The frame's bytes are mapped and none the runtime's. -/
theorem LSt.frameAt (h : LSt c r X dr m0 σ m) {o : Nat} (ho : o < 74480) :
    (m.dmem.get? (c.base + BitVec.ofNat 64 o)).isSome ∧ ¬ σ.own (c.base + BitVec.ofNat 64 o) :=
  let h' := h.stk _ (h.fr.frame_stack (o := o) ho)
  ⟨h'.1, h'.2.1⟩

/-- The state with its own memory as the start. -/
theorem LSt.rebase (h : LSt c r X dr m0 σ m) : LSt c r X [(0, 16)] m σ m :=
  ⟨h.fr, h.off, h.rsp, h.df, rfl, h.stk, h.rt, fun q hq ↦ ⟨rfl, (h.keep q hq).2⟩, List.mem_singleton.mpr rfl,
    fun _ _ _ ↦ rfl, HoleKept.refl m⟩

/-- Two stretches in turn. -/
theorem LSt.trans {r' : Nat} {dr' : List (Nat × Nat)} (h : LSt c r X dr m0 σ m) (h' : LSt c r' X dr' m σ' m') :
    LSt c r' X (dr ++ dr') m0 σ' m' :=
  ⟨h'.fr, h'.off, h'.rsp, h'.df, h'.rbp.trans h.rbp, h'.stk, h'.rt, fun q hq ↦
    ⟨(h'.keep q hq).1.trans (h.keep q hq).1, (h'.keep q hq).2⟩, List.mem_append_left _ h.low,
    fun j hj ho ↦ (h'.frame j hj fun ab hab ↦ ho ab (List.mem_append_right _ hab)).trans
      (h.frame j hj fun ab hab ↦ ho ab (List.mem_append_left _ hab)), h.hole.trans h'.hole⟩

/-- A live block is mapped, off the caller's bytes' stack and none the runtime's. -/
theorem LSt.live (h : LSt c r X dr m0 σ m) {p : BitVec 64 × Nat} (hl : p ∈ σ.live) :
    Mapped m.dmem p.1 p.2 ∧ NoWrap p.1 p.2 ∧ p.1 ≠ 0 ∧
      ∀ i < p.2, ¬ σ.own (p.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hn, h0, -⟩ := h.rt.2.1.2.2 p hl
  exact ⟨hm, hn, h0, h.rt.2.1.1 p hl⟩

/-! ## Environments: the frame, other regions, a GOT slot -/

/-- The environment of a walk: the frame, the regions `rs` past it, the read-only ones `ro`, the
return address `ret`. -/
@[expose] def LEnv (m : MachineData) (c : DispCtx) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine m ((c.base, 74480) :: rs) (fun _ ↦ 0) ret with roRegions := ro }

/-- A region of a walk past the frame: data memory, off the frame. -/
@[expose] def Reg1 (c : DispCtx) (m : MachineData) (e : BitVec 64 × Nat) : Prop :=
  0 < e.2 ∧ Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ ∀ q, InRange e.1 e.2 q → ¬ InRange c.base 74480 q

omit [Kraken.Labels] in
/-- Two ranges without a common byte are apart. -/
theorem apart_of_off {a b : BitVec 64} {n l : Nat} (ha : NoWrap a n) (hb : NoWrap b l) (hn : 0 < n)
    (hl : 0 < l) (h : ∀ q, InRange a n q → ¬ InRange b l q) : Apart b l a n := by
  unfold NoWrap at ha hb
  unfold Apart
  by_contra hc
  have h1 : (BitVec.ofNat 64 (max a.toNat b.toNat)).toNat = max a.toNat b.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]
  refine h (BitVec.ofNat 64 (max a.toNat b.toNat)) ?_ ?_ <;>
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), h1] <;> omega

/-- The environment is well formed when every region past the frame is read-only and off it. -/
theorem LSt.wf (h : LSt c r X dr m0 σ m) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hrs : ∀ e ∈ rs, Reg1 c m e) (hro : ∀ j < rs.length, j + 1 ∈ ro) : (LEnv m c rs ro ret).WFRo := by
  have hfN : NoWrap c.base 74480 := h.fr.frame_nw
  have hget : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (LEnv m c rs ro ret).regions[i]? = some (b, n) →
      (i = 0 ∧ b = c.base ∧ n = 74480) ∨ (i ≠ 0 ∧ i - 1 < rs.length ∧ (b, n) ∈ rs) := by
    intro i b n hi
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c.base, 74480) = _ from hi))
      exact .inl ⟨rfl, rfl, rfl⟩
    | succ i' =>
      have hi : rs[i']? = some (b, n) := hi
      exact .inr ⟨by omega, (List.getElem?_eq_some_iff.mp hi).1, List.mem_of_getElem? hi⟩
  refine ⟨fun i b n hi ↦ ?_, fun i b n hi ↦ ?_, fun i i' b b' n n' hr hne hi hi' ↦ ?_⟩
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hfN
    · exact (hrs _ he).2.2.1
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact fun j hj ↦ (h.stk _ (h.fr.frame_stack hj)).1
    · exact (hrs _ he).2.1
  · rcases hget hi with ⟨rfl, rfl, rfl⟩ | ⟨h0, hlt, -⟩
    · rcases hget hi' with ⟨rfl, -, -⟩ | ⟨-, -, he⟩
      · exact absurd rfl hne
      · obtain ⟨hpos, -, hN, hoff⟩ := hrs _ he
        exact apart_of_off hN hfN hpos (by decide) hoff
    · exact absurd (by have := hro _ hlt; rwa [Nat.sub_add_cancel (by omega)] at this) hr

/-- A range of the caller's bytes is a region of a walk. -/
theorem LSt.regX (h : LSt c r X dr m0 σ m) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hN : NoWrap a n)
    (hX : ∀ q, InRange a n q → X q) : Reg1 c m (a, n) :=
  ⟨hn, fun _ hi ↦ (h.keep _ (hX _ (inRange_of_lt a hi))).2.1, hN,
    fun q hq hin ↦ h.off q (hX q hq) (h.fr.frame_stk hin)⟩

/-- A runtime function's GOT slot is a region of a walk, and holds its address. -/
theorem LSt.regGot (h : LSt c r X dr m0 σ m) {f : Label} (hf : f ∈ runtimeSyms) :
    Reg1 c m (gotAddr f, 8) ∧ WordAt m.dmem (gotAddr f) 8 (Kraken.label! f).toBitVec.toNat := by
  obtain ⟨hw, hN, -⟩ := h.rt.2.2.1 f hf
  refine ⟨⟨show 0 < 8 by decide, hw.1, hN, fun q hq hin ↦ ?_⟩, hw⟩
  obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
  exact gotApart_ne (h.stk _ (h.fr.frame_stk hin)).2.2 hf hi rfl

/-- The environment of a walk whose last region is a runtime function's GOT slot is well formed. -/
theorem LSt.wfG (h : LSt c r X dr m0 σ m) {f : Label} (hf : f ∈ runtimeSyms) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hrs : ∀ e ∈ rs, Reg1 c m e) (hro : ∀ j < rs.length, j + 1 ∈ ro) :
    (LEnv m c (rs ++ [(gotAddr f, 8)]) ((rs.length + 1) :: ro) ret).WFRo :=
  h.wf (fun e he ↦ (List.mem_append.mp he).elim (hrs e) fun he ↦
    List.mem_singleton.mp he ▸ (h.regGot hf).1) fun j hj ↦ by
      rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_cons_of_mem _ (hro j hj)
      · exact List.mem_cons_self

end

@[expose] public section

/-- A walk's state: the regions' sizes `rs`, the frame first, the read-only ones `ro`, and last the GOT
slot of `f`, holding its address. -/
def gS (f : Label) (rs ro : List Nat) (known : List (Reg64 × Sym)) (lb : List (Label × Nat))
    (al : List (Sym × Nat × Int)) : SState :=
  (initRo (rs.length :: ro) (rs ++ [8]) known lb []
    ((.label (f ++ "@GOTPCREL"), rs.length, 0) :: al)).withKnownBytes rs.length 0 8 (.label f)

end

public section

variable [Kraken.Labels] {c : DispCtx} {m : MachineData}

omit [Kraken.Labels] in
theorem regionsOk_append : ∀ {ss ss' : List Nat} {es es' : List (BitVec 64 × Nat)}, RegionsOk ss es →
    ss.length = es.length → RegionsOk ss' es' → RegionsOk (ss ++ ss') (es ++ es')
  | [], _, [], _, _, _, h => h
  | _ :: _, _, (_, _) :: _, _, h, hl, h' => ⟨h.1, regionsOk_append h.2 (Nat.succ.inj hl) h'⟩

/-- `gS` describes the machine, from the facts on its registers, labels and aliases. -/
theorem gS_match {f : Label} {rs : List (BitVec 64 × Nat)} {ss ro : List Nat} {ret : BitVec 64}
    {known : List (Reg64 × Sym)} {lb : List (Label × Nat)} {al : List (Sym × Nat × Int)}
    (hs : RegionsOk ss rs) (hl : ss.length = rs.length)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 =
      p.2.eval (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret)) known)
    (hlb : AllOf (fun p ↦ (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) lb)
    (hal : AllOf (fun p ↦ p.1.eval (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret) =
      (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret).base p.2.1 +
        BitVec.ofInt 64 p.2.2) al)
    (hg : WordAt m.dmem (gotAddr f) 8 (Kraken.label! f).toBitVec.toNat) :
    Match (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret) (gS f (74480 :: ss) ro known lb al)
      m := by
  have hb : (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret).base (ss.length + 1) = gotAddr f := by
    refine Env.base_eq (n := 8) ?_
    show ((c.base, 74480) :: (rs ++ [(gotAddr f, 8)]))[ss.length + 1]? = _
    rw [List.getElem?_cons_succ, hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have h0 : Match (LEnv m c (rs ++ [(gotAddr f, 8)]) ((ss.length + 1) :: ro) ret)
      (initRo ((ss.length + 1) :: ro) (74480 :: (ss ++ [8])) known lb []
        ((.label (f ++ "@GOTPCREL"), ss.length + 1, 0) :: al)) m :=
    match_ofMachine_ro (m := m) (regions := (c.base, 74480) :: (rs ++ [(gotAddr f, 8)]))
      ⟨rfl, regionsOk_append hs hl ⟨rfl, trivial⟩⟩ hk hlb (by trivial) ⟨by
        refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) hb).symm
        exact (BitVec.add_zero _).symm, hal⟩
  exact h0.withKnownBytes (r := ss.length + 1) (off := 0) (n := 8) (v := .label f) (got_bytes hb hg)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
