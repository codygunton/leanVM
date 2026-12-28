module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Setup
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s allocation path (x86-64): the cuts' frame and the error paths

- the frame at a cut over `rs`: `rs_mapped`, `dirty_fw` (a dirty frame byte is one the path
  writes, `fw`), `lim_frame`, `bound_rs` (the lookup's alignment), `exit_conds`;
- `err1_at`: `fp + ptr ≥ MAX_CELLS`: `ExecError::new` from the entry (`ErrStep.err_call`, the
  machine as at the entry), then the error exit 9593, the error's first 12 bytes in RAX and EBX;
- `err2_at`: `next_free + size > MAX_CELLS`: the same, then the error exit 9580.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (Out NoH edgeOk2_lim niche_ne toNat_ofNat_lt wordAt_lt)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

/-- The entry's environment. -/
abbrev E0 (k : Nat) (c : HCtx) (ptr nf : Nat) : Env := entry.envAt k (gE c ptr nf) c.m0

theorem E0_regions (H : PathPre c ptr size nf) :
    (E0 k c ptr nf).regions = [(c.R - 8#64, frameBytes), (c.sa, 272), (c.ga, 648),
      (addrOf spillLabel, 16)] :=
  regions_gh (k := k) rfl (gE_gh H)

/-- The numbers the code tests: `fp`, `ptr`, `next_free`, the size. -/
theorem nums (H : PathPre c ptr size nf) :
    c.fp < 2 ^ 32 ∧ ptr < 2 ^ 32 ∧ nf < 2 ^ 32 ∧ size < 2 ^ 32 := by
  refine ⟨H.locals.fpLt, by simpa using wordAt_lt H.alloc.ptr, by simpa using wordAt_lt H.alloc.nf,
    ?_⟩
  rw [← H.r12]
  exact BitVec.isLt _

/-- **A step to the machine itself**, memory as at the entry. -/
theorem step_refl (H : PathPre c ptr size nf) {d : MachineData}
    (hsame : ∀ p, d.dmem.get? p = c.m0.dmem.get? p) :
    SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h c.s c.tb
      c.m0 d :=
  SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1
    H.on.held.live (fun p hp ↦ by rw [hsame]; exact hp) (fun p _ ↦ hsame p) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) (H.on.held.agree (fun p hp ↦ by rw [hsame]; exact hp)
      fun p _ ↦ hsame p) rfl (fun _ h ↦ h.elim)

/-- The kept ghosts across an edge whose new ghosts `σ` are none of them. -/
theorem Gh.over {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) {σ : List (Nat × Sym)}
    (hσ : ∀ j ∈ ghK, σ.lookup j = none) {B : Cut2} {d : MachineData} :
    Gh c ptr size nf (gOf σ (B.envAt k g d)) :=
  hg.of_eq fun j hj ↦ by
    simp only [gOf, sv, hσ j hj, Option.getD_none]
    rfl

theorem Gh.err {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) {B : Cut2} {d d' : MachineData} :
    Gh c ptr size nf (gC [] [] errRes (B.envAt k g d) d') := by
  have hne : ∀ j ∈ ghK, j ≠ 40 ∧ j ≠ 42 := by decide
  exact hg.of_eq fun j hj ↦ CellAddress.gC_err (hne j hj).1 (hne j hj).2

/-! ## The cuts' frame -/

/-- A cut over `rs`'s regions are data memory at the entry. -/
theorem rs_mapped (H : PathPre c ptr size nf) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (hg : Gh c ptr size nf g) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb
  rw [regions_gh hrs hg] at hb
  obtain ⟨⟨m0, -⟩, ⟨m1, -⟩, ⟨m2, -⟩, ⟨m3, -⟩, -⟩ := entry_regions_ok H
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hb).1
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact m0
  · exact m1
  · exact m2
  · exact m3

/-- **A frame byte in a dirty range of `baseDirty` is one the path writes** (`fw`). -/
theorem dirty_fw (H : PathPre c ptr size nf) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = baseDirty)
    {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) {d : MachineData} {p : BitVec 64}
    (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p := by
  by_contra hfw
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [regions_gh (k := k) hrs hg] at hb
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
  simp only [baseDirty, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr (.inl (hin 32 28 (by decide) (by decide) h1 (by omega))))
  · exact hfw (.inr (.inr (.inl (hin 200 104 (by decide) (by decide) h1 (by omega)))))
  · exact hfw (.inr (.inr (.inr (.inl (hin 532 52 (by decide) (by decide) h1 (by omega))))))
  · exact hfw (.inr (.inr (.inr (.inr (.inl (hin 856 16 (by decide) (by decide) h1 (by omega)))))))
  · exact hfw (.inr (.inr (.inr (.inr (.inr (.inl (hin 1100 4 (by decide) (by decide) h1 (by omega))))))))
  · exact hfw (.inr (.inr (.inr (.inr (.inr (.inr (hin 1544 48 (by decide) (by decide) h1 (by omega))))))))
  · have hpS : InRange c.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp hpS

/-- The lookup's alignment, as the cuts' bound states it. -/
theorem lk_bound (H : PathPre c ptr size nf) {env : Env} (hb : env.base 3 = addrOf spillLabel) :
    ((alignFact 3 16).1.eval env).toNat < (alignFact 3 16).2 := by
  have hlk := H.on.consts.1 spillLabel (by simp [lookupLabels, spillLabel])
  show (BinOp.apply .and .W64 (env.base 3 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hlk.2.1
  omega

/-- The lookup's bound at a cut over `rs`. -/
theorem bound_rs (H : PathPre c ptr size nf) {B : Cut2} (hrs : B.rs = rs)
    (hbd : B.bounds = [alignFact 3 16]) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g)
    {d : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  exact lk_bound H (Env.base_eq (by rw [regions_gh hrs hg]; rfl))

/-- A walk's writes in region 0 (`(0, lo, hi)`, `hi ≤ frameBytes`) are frame bytes. -/
theorem lim_frame (H : PathPre c ptr size nf) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (hg : Gh c ptr size nf g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes) :
    ∀ a, InLim (B.envAt k g d) lim a → InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hqh⟩ := hl q hq
  simp only [frameBytes] at hqh
  rw [hq0, regions_gh hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  exact FrameAddress.frame_of H.toHFrame (by omega) (by simp only [frameRegBytes]; omega)
    (by omega)

/-- The handler's end at an exit cut over `rs`, its dirty ranges `baseDirty`: `ErrStep.err_out`'s
side conditions. -/
theorem exit_conds (H : PathPre c ptr size nf) {B : Cut2} (hrs : B.rs = rs)
    (hd : B.dirty = baseDirty) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.R - 8#64, FrameAddress.frameBytes + 8) ∧
      (∀ p, InLim (B.envAt k g d) B.dirty p →
        InRange (frameReg c.R).1 (frameReg c.R).2 p → fw c p) :=
  ⟨by rw [regions_gh hrs hg]; rfl, fun _ h hp ↦ dirty_fw H hrs hd hg h hp⟩

/-- **A cut over `rs` is within the run's bytes.** -/
theorem cut_rs (hp : On ρ k c) {B : Cut2} (hrs : B.rs = rs) (hro : B.ro = [2, 3]) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) (d : DataMem) :
    B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_regs (regions_gh (k := 0) (d := c.m0) hrs hg) (by
    rw [hro]
    exact ⟨(hp.frameR d).reg, (hp.segR d).reg, hp.hin.ga.reg (by decide), (hp.lookup (l := spillLabel) (by decide)).reg (by decide), trivial⟩)

/-! ## The error paths -/

/-- **The error exit 9593** from the cut after `ExecError::new` of the cell. -/
theorem err1_exit (hp : On ρ k c) (H : PathPre c ptr size nf) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr1
      (PErr c c.s outOfMemoryTag (Gh c ptr size nf)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9593) ∧
      ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st'.data) st := by
  obtain ⟨hg, -, hcap, -⟩ := hA.p
  refine hp.walk hA (cut_rs hp (B := afterErr1) rfl rfl hA.p.1 _) wErr1 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hg' : Gh c ptr size nf (gOf [] (afterErr1.envAt k g st.data)) := hg.over (by decide)
    obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitErr1) (d := st'.data) H rfl rfl hg'
    obtain ⟨hB, hE⟩ := err_out (E := exitErr1) (p := 4) (kept := kept) H.toHFrame hA hm hpc
      ok_err1Exit.1 ok_err1Exit.2 (by decide) rfl (bound_rs H rfl rfl hg') hg' h0 rfl
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hd
    have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide) rfl rfl
    exact .done _ ⟨hpc, ErrOut.of_body hE.toHandlerEnd (ErrBodyS.res hE.err
      fun _ h ↦ ⟨h, hR.1, hR.2⟩)⟩
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErr1.envAt k g st.data) = false := hc.1
    rw [niche_ne (env := afterErr1.envAt k g st.data) hcap] at h0
    exact absurd h0 (by decide)

/-- **The error exit 9580** from the cut after `ExecError::new` of the region. -/
theorem err2_exit (hp : On ρ k c) (H : PathPre c ptr size nf) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr2
      (PErr c c.s outOfMemoryTag (Gh c ptr size nf)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9580) ∧
      ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st'.data) st := by
  obtain ⟨hg, -, -, -⟩ := hA.p
  refine hp.walk hA (cut_rs hp (B := afterErr2) rfl rfl hA.p.1 _) wErr2 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : Gh c ptr size nf (gOf [] (afterErr2.envAt k g st.data)) := hg.over (by decide)
  obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitErr2) (d := st'.data) H rfl rfl hg'
  obtain ⟨-, hE⟩ := err_out (E := exitErr2) (p := 4) (kept := kept) H.toHFrame hA hm hpc
    ok_err2Exit.1 ok_err2Exit.2 (by decide) rfl (bound_rs H rfl rfl hg') hg' h0 rfl
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hd
  exact .done _ ⟨hpc, hE⟩

/-- **RSP at a cut over `rs`**, RSP `ptr 0 8`: `R`. -/
theorem cut_rsp {B : Cut2} (hrs : B.rs = rs) (hS : B.S.reg .rsp = some (.ptr 0 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (hg : Gh c ptr size nf g) : rspOf st.data = c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hS]
  show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
  rw [Env.base_eq (by rw [regions_gh hrs hg]; rfl : (B.envAt k g st.data).regions[0]? = _)]
  exact BitVec.sub_add_cancel _ _

/-- **`fp + ptr ≥ MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit
9593, or a stop entry in the call. -/
theorem err1_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : PathPre c ptr size nf)
    {st1 : MachineState} (hm : Match (E0 k c ptr nf) wEntry.S1 st1.data)
    (hpc : Stop.Ok (E0 k c ptr nf) k st1 (.call execErrorNewLabel 4254)) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 9593) ∧
      ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st.data) ∨ ρ.Stp st) st1 := by
  have hA := entry_at (k := k) H
  have hg := gE_gh H
  obtain ⟨-, -, -, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_entryErr1
  refine (err_call hp.ok hp.full hp.hin (tag := 6) (B := afterErr1) (Q := Gh c ptr size nf) hE H.toPieceCore hA rfl
    (by rw [E0_regions H]; rfl) (rs_mapped H rfl hg) (step_refl H fun _ ↦ rfl) rfl H.rsp H.on.df
    hm hpc rfl ok_entryErr1.1 ok_entryErr1.2.1
    (lim_frame H rfl hg (by decide)) ok_entryErr1.2.2.1 hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans hg.prog) ok_entryErr1_tag rfl (by decide) (by decide) (by decide) rfl
    (fun _ ↦ bound_rs H rfl rfl hg.err) (fun _ ↦ hg.err)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (err1_exit hp H h2).monoR fun _ h ↦ .inl h
  · exact .done _ (.inr h2)

/-- **`next_free + size > MAX_CELLS`**: from the region's check `chk2`, the call of
`ExecError::new`, then the error exit 9580, or a stop entry in the call. -/
theorem err2_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : PathPre c ptr size nf)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH chk2 (P0 c ptr size nf) g st) {st1 : MachineState}
    (hm : Match (chk2.envAt k g st.data) wChk2.S0 st1.data)
    (hpc : Stop.Ok (chk2.envAt k g st.data) k st1 (.call execErrorNewLabel 9654)) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 9580) ∧
      ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨ ρ.Stp st) st1 := by
  obtain ⟨hg, hsame, hdf⟩ := hA.p
  obtain ⟨-, -, -, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_chk2Err2
  refine (err_call hp.ok hp.full hp.hin (tag := 6) (B := afterErr2) (Q := Gh c ptr size nf) hE H.toPieceCore hA rfl
    (by rw [regions_gh rfl hg]; rfl) (rs_mapped H rfl hg) (step_refl H hsame) rfl
    (cut_rsp rfl rfl hA hg) hdf hm hpc rfl ok_chk2Err2.1 ok_chk2Err2.2.1
    (lim_frame H rfl hg (by decide)) ok_chk2Err2.2.2.1 hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans hg.prog2) ok_chk2Err2_tag rfl (by decide) (by decide) (by decide) rfl
    (fun _ ↦ bound_rs H rfl rfl hg.err) (fun _ ↦ hg.err)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (err2_exit hp H h2).monoR fun _ h ↦ .inl h
  · exact .done _ (.inr h2)

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
