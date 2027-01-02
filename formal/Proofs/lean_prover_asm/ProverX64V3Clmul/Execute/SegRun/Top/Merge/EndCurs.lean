module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndNext
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# The streams' cursors at the merge's end in `segments::run` (x86-64): the loops

`curs4_walk` (`3584`, four a step) and `curs1_walk` (`3607`, one a step), to `AtEndFree` (`3614`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Start)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply mul_apply)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Execute.SegRun (runBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.Ends (cT_eval)
open ProverX64V3Clmul.Trace (ofNat_toNat')

public section

variable [Host] {c : Ctx} {it o a : BitVec 64} {h : VecHdr} {r : Run} {S : Start} {mx k : Nat} {d0 d d' : DataMem}
  {A B : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## One cursor at a time (`3607`) -/

/-- The registers at `3607`: the streams' cursor at `RCX`, `end`'s cursors from `k0` on at `RDX`, `i` of `n` done. -/
@[expose] def Curs1R (h : VecHdr) (a : BitVec 64) (k0 i n : Nat) (m : MachineData) : Prop :=
  reg m .rcx = nextAt h (k0 + i) ∧ reg m .rdx = a + BitVec.ofNat 64 (8 * k0) ∧ reg m .rsi = BitVec.ofNat 64 i ∧
    reg m .rax = BitVec.ofNat 64 n

/-- **A step of `m` cursors**: a leaf that copies `m` of `end`'s cursors into the streams' (regions `14`, `15`). -/
theorem CursSt.copy (C : EndCtx c o a h r.streams.size S d0) (H : CursSt c it o a h r S mx d0 A k g st) {m s1 s2 : Nat}
    (hrs : A.rs = Serial.baseRs ++ [outR, (46, s1), (47, s2)]) (h1 : 40 * m ≤ s1 + 32) (hm0 : 0 < m)
    (hks : k + m ≤ r.streams.size) (hkc : k + m ≤ S.cursors.length) {T : SState}
    (hm : Match (A.envAt c.k g st.data) T st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin T lim = true)
    (hlim : ∀ l ∈ lim, l.1 = 14 ∧ ∃ j < m, l.2 = (40 * j, 40 * j + 8))
    (hf : ∀ j < m, ∀ x < 8, findWrite 14 (40 * j + x) T.mem = some (.load 15 (8 * j) 8, x)) :
    EndRun c h r S mx d0 st'.data.dmem (k + m) := by
  have hRg := regions_of H.base hrs
  have hr14 : (A.envAt c.k g st.data).regions[14]? = some (nextAt h k, s1) := by
    show (A.regions g)[14]? = _
    rw [hRg, ← H.g46]
    rfl
  have hb15 : (A.envAt c.k g st.data).base 15 = a + BitVec.ofNat 64 (8 * k) :=
    (Env.base_eq (n := s2) (show (A.regions g)[15]? = _ by rw [hRg]; rfl)).trans H.g47
  refine H.run.step C hks (hm.kept_ro H.at2.wf) (fun p hp ↦ ?_) fun i h2 h3 ↦ ?_
  · clear hb15
    refine hm.sameOutside_within H.at2.wf hw p fun ⟨l, hl, b, sz, hb, h4, h5⟩ ↦ ?_
    obtain ⟨e1, j, hj, e2⟩ := hlim l hl
    rw [e1, hr14] at hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [e2] at h4 h5
    refine hp (k + j) (Nat.le_add_right _ _) (by omega) ?_
    obtain ⟨e3, h6⟩ := C.nat (show k + j < r.streams.size by omega)
    obtain ⟨e4, -⟩ := C.nat (show k < r.streams.size by omega)
    rw [e4] at h4 h5
    dsimp only at h4 h5
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e3]; omega), e3]
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    have hj : j < m := by omega
    have hv := H.run.curs C (i := k + j) (by omega)
    rw [← nextAt_add]
    refine LibcWitness.wordAt_of_write hm hr14 (o := 40 * j) (n := 8) (by omega) (hf j hj) ?_
    rw [load_of (off := 8 * j) hb15 (v := S.cursors.getD (k + j) 0) (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      exact hv), BitVec.toNat_ofNat]
    have := wordAt8_lt hv
    omega

/-- The leaf's RSP. -/
theorem leaf_R {T : SState} (h0 : (A.envAt c.k g st.data).base 0 = c.R - 8#64)
    (hm : Match (A.envAt c.k g st.data) T st'.data) (hr : T.reg .rsp = some (.ptr 0 8)) : rspOf st'.data = c.R := by
  show st'.data.regs.get64 .rsp = _
  rw [hm.regs _ _ hr]
  show (A.envAt c.k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [h0]
  exact ProverX64V3Clmul.Execute.Ends.R_sub_add c.R

/-- **One cursor** (`3607`): the next one (`kN`), or `3614` after the last (`kF`). -/
theorem curs1_step (hp : PlacedBut 3626 code c.k) (hL : Layout c) (C : EndCtx c o a h r.streams.size S d0) {k0 n u i : Nat}
    (hks : k0 + n = min S.cursors.length r.streams.size) {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, AtEndFree c h r S mx d0 st' → Eventually (step1 Host.exe) R st') (hi : i + (u + 1) = n)
    (H : CursSt c it o a h r S mx d0 cCurs1 (k0 + i) g st) (hr : Curs1R h a k0 i n st.data)
    (kN : 0 < u → ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      CursSt c it o a h r S mx d0 cCurs1 (k0 + (i + 1)) g' st' → Curs1R h a k0 (i + 1) n st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h60 := C.lt60
  have hcap := C.le
  -- arithmetic apart from the machine's words
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ : n < 2 ^ 64 ∧ i + 1 < 2 ^ 64 ∧ k0 + i + 1 ≤ r.streams.size ∧
      k0 + i + 1 ≤ S.cursors.length ∧ k0 + i < r.streams.size ∧ 40 * (k0 + i) + 32 + 8 ≤ 40 * h.cap.toNat := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have a7 : n ≠ i + 1 → 0 < u ∧ k0 + (i + 1) < r.streams.size ∧
      40 * (k0 + (i + 1)) + 32 + 8 ≤ 40 * h.cap.toNat ∧ 8 * (k0 + (i + 1)) + 8 ≤ 8 * S.cursors.length := fun hne ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have a8 : 8 * k0 + (i + 1) * 8 = 8 * (k0 + (i + 1)) := by omega
  obtain ⟨rcx, rdx, rsi, rax⟩ := hr
  have hrs : cCurs1.rs = Serial.baseRs ++ [outR, (46, 8), (47, 8)] := rfl
  have hRg := regions_of H.base hrs
  have hb0 : (cCurs1.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cCurs1.regions g)[0]? = _ by rw [hRg]; rfl)
  have hr14 : (cCurs1.regions g)[14]? = some (nextAt h (k0 + i), 8) := by
    rw [hRg, ← H.g46]
    rfl
  obtain ⟨xsp, xcx, xsi, xdx, xax, hw, hf⟩ := wCurs1_leaf
  have ec : (SBool.not (.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.reg .rsi) (.lit 1)))).eval
      (cCurs1.envAt c.k g st.data) = !decide (n = i + 1) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .rax) (BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 1))) = _
    rw [rax, rsi, add_ofNat_apply, eq64 a1 a2]
  have hrun : ∀ {st' : MachineState}, Match (cCurs1.envAt c.k g st.data) wCurs1.S0 st'.data →
      EndRun c h r S mx d0 st'.data.dmem (k0 + i + 1) := fun hm ↦
    H.copy C hrs (by decide) (by decide) a3 a4 hm hw
      (fun l hl ↦ by
        obtain rfl := List.mem_singleton.mp hl
        exact ⟨rfl, 0, by decide, rfl⟩)
      fun j hj x hx ↦ by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        exact hf x hx
  refine At2.walkB hp H.at2 wCurs1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- one more
    have hne : n ≠ i + 1 := by
      have h1 := ec.symm.trans hc.1
      simpa using h1
    have e46 : gOf wCurs1_σ0 (cCurs1.envAt c.k g st.data) 46 = nextAt h (k0 + (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg st.data .rcx) = _
      rw [rcx, add_apply, BitVec.add_comm]
      exact nextAt_add h (k0 + i) 1
    have esi : BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
      rw [rsi, add_ofNat_apply]
    have e47 : BinOp.apply .add .W64 (reg st.data .rdx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rsi)
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = a + BitVec.ofNat 64 (8 * (k0 + (i + 1))) := by
      rw [esi, rdx, mul_apply, add_apply, BitVec.add_assoc, ← BitVec.ofNat_add, a8]
    obtain ⟨b1, b2, b3, b4⟩ := a7 hne
    refine kN b1 _ st' (curs_next hL C H.base H.o45 H.at2 hm hpc (B := cCurs1) (σ := wCurs1_σ0) (by decide)
      (s1 := 8) (s2 := 8) (a1 := .reg .rcx) (a2 := .bin .add .W64 (.reg .rdx) (x8 (.reg .rsi))) rfl rfl rfl
      (by decide) wCurs1_edges.1 (win_cov C hr14 (by decide) a5 a6 wCurs1_cov) (hm.df.trans H.df)
      (hrun hm) b2 rfl e46 e47 (by decide) (by decide) b3 b4 ((hm.regs _ _ xcx).trans e46)
      fun _ ↦ ?_) ⟨(hm.regs _ _ xcx).trans e46, (hm.regs _ _ xdx).trans rdx, (hm.regs _ _ xsi).trans esi,
        (hm.regs _ _ xax).trans rax⟩
    show BinOp.apply .add .W64 (st'.data.regs.get64 .rdx) (BinOp.apply .mul .W64 (st'.data.regs.get64 .rsi)
      (BitVec.ofNat 64 8)) = _
    rw [hm.regs _ _ xdx, hm.regs _ _ xsi]
    exact e47
  · -- the last
    have he : n = i + 1 := by
      have h1 := ec.symm.trans hc.1
      simpa using h1
    refine kF st' ⟨hpc, leaf_R hb0 hm xsp, hm.df.trans H.df, ?_⟩
    rw [← hks, he]
    exact hrun hm

/-- **The last cursors, one at a time** (`3607`), `k0 + i` of `k0 + n` moved, to `3614`. -/
theorem curs1_walk (hp : PlacedBut 3626 code c.k) (hL : Layout c) (C : EndCtx c o a h r.streams.size S d0) {k0 n : Nat}
    (hks : k0 + n = min S.cursors.length r.streams.size) {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, AtEndFree c h r S mx d0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + (u + 1) = n →
      CursSt c it o a h r S mx d0 cCurs1 (k0 + i) g st → Curs1R h a k0 i n st.data → Eventually (step1 Host.exe) R st := by
  intro u
  induction u with
  | zero =>
    exact fun i g st hi H hr ↦ curs1_step hp hL C hks kF hi H hr fun h ↦ absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    exact fun i g st hi H hr ↦ curs1_step hp hL C hks kF hi H hr fun _ g' st' H' hr' ↦
      ih (i + 1) g' st' (by omega) H' hr'

/-! ## Four cursors at a time (`3584`) -/

/-- The registers at `3584`: the streams at `RCX`, the cursor's at `RDI`, `k` done, `n` in all. -/
@[expose] def Curs4R (h : VecHdr) (k n : Nat) (m : MachineData) : Prop :=
  reg m .rdi = nextAt h k ∧ reg m .rcx = h.ptr ∧ reg m .rsi = BitVec.ofNat 64 k ∧
    reg m .rdx = BitVec.ofNat 64 (4 * (n / 4)) ∧ reg m .rax = BitVec.ofNat 64 (n % 4)

/-- **Four cursors** (`3584`): the next four (`kN`), the last ones (`kL`), or `3614` (`kF`). -/
theorem curs4_step (hp : PlacedBut 3626 code c.k) (hL : Layout c) (C : EndCtx c o a h r.streams.size S d0) {n u : Nat}
    (hks : n = min S.cursors.length r.streams.size) {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, AtEndFree c h r S mx d0 st' → Eventually (step1 Host.exe) R st')
    (kL : 0 < n % 4 → ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      CursSt c it o a h r S mx d0 cCurs1 (4 * (n / 4) + 0) g' st' → Curs1R h a (4 * (n / 4)) 0 (n % 4) st'.data →
      Eventually (step1 Host.exe) R st') (hi : k + 4 * (u + 1) = 4 * (n / 4))
    (H : CursSt c it o a h r S mx d0 cCurs4 k g st) (hr : Curs4R h k n st.data)
    (kN : 0 < u → ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      CursSt c it o a h r S mx d0 cCurs4 (k + 4) g' st' → Curs4R h (k + 4) n st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h60 := C.lt60
  have hcap := C.le
  -- arithmetic apart from the machine's words
  obtain ⟨a1, a2, a3, a4, a5, a6, a9⟩ : 4 * (n / 4) < 2 ^ 64 ∧ 4 + k < 2 ^ 64 ∧ k + 4 ≤ r.streams.size ∧
      k + 4 ≤ S.cursors.length ∧ k < r.streams.size ∧ 40 * k + 32 + 128 ≤ 40 * h.cap.toNat ∧ n % 4 < 2 ^ 64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have a7 : 4 * (n / 4) ≠ 4 + k → 0 < u ∧ k + 4 < r.streams.size ∧
      40 * (k + 4) + 32 + 128 ≤ 40 * h.cap.toNat ∧ 8 * (k + 4) + 32 ≤ 8 * S.cursors.length := fun hne ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have a8 : (4 + k) * 8 = 8 * (k + 4) := by omega
  have b5 : 4 * (n / 4) = 4 + k → n % 4 = 0 → n = k + 4 := by omega
  have b6 : 4 * (n / 4) = 4 + k → n % 4 ≠ 0 → 4 * (n / 4) + 0 = k + 4 ∧ 4 * (n / 4) = k + 4 ∧
      k + 4 < r.streams.size ∧ 40 * (k + 4) + 32 + 8 ≤ 40 * h.cap.toNat ∧ 8 * (k + 4) + 8 ≤ 8 * S.cursors.length :=
    fun h1 h2 ↦ by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have b7 : 32 + (4 + k + (4 + k) * 4) * 8 = 40 * (k + 4) + 32 := by omega
  obtain ⟨rdi, rcx, rsi, rdx, rax⟩ := hr
  have hrs : cCurs4.rs = Serial.baseRs ++ [outR, (46, 128), (47, 32)] := rfl
  have hRg := regions_of H.base hrs
  have hb0 : (cCurs4.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cCurs4.regions g)[0]? = _ by rw [hRg]; rfl)
  have hr14 : (cCurs4.regions g)[14]? = some (nextAt h k, 128) := by
    rw [hRg, ← H.g46]
    rfl
  have l128 : (Sym.load 0 136 8).eval (cCurs4.envAt c.k g st.data) = a :=
    (load_of (off := 136) hb0 (by
      rw [show c.R - 8#64 + BitVec.ofNat 64 136 = c.R + BitVec.ofNat 64 128 from frame_add c 128]
      exact H.run.frame C C.w128 (by decide))).trans (ofNat_toNat' _)
  obtain ⟨hall, ⟨x0cx, x0dx, x0ax, x0si, x0di⟩, x2cx, x2dx, x2si, x2ax⟩ := wCurs4_leaf
  have esi : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rsi) = BitVec.ofNat 64 (4 + k) := by
    rw [rsi, add_ofNat_apply]
  have ec : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .rsi)))).eval
      (cCurs4.envAt c.k g st.data) = !decide (4 * (n / 4) = 4 + k) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .rdx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rsi))) = _
    rw [rdx, esi, eq64 a1 a2]
  have ez : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (cCurs4.envAt c.k g st.data) = decide (n % 4 = 0) := by
    refine (cT_eval _ (.reg .rax)).trans ?_
    show decide (reg st.data .rax = 0) = _
    rw [rax]
    exact decide_eq_decide.mpr (ProverX64V3Clmul.Execute.Ends.ofNat_eq_zero a9)
  have hrun : ∀ {T : SState} {st' : MachineState}, T ∈ [wCurs4.S0, wCurs4.S1, wCurs4.S2] →
      Match (cCurs4.envAt c.k g st.data) T st'.data → EndRun c h r S mx d0 st'.data.dmem (k + 4) := fun hT hm ↦ by
    obtain ⟨-, hw, hf⟩ := hall _ hT
    refine H.copy C hrs (by decide) (by decide) a3 a4 hm hw (fun l hl ↦ ?_) hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    exacts [⟨rfl, 0, by decide, rfl⟩, ⟨rfl, 1, by decide, rfl⟩, ⟨rfl, 2, by decide, rfl⟩, ⟨rfl, 3, by decide, rfl⟩]
  have e47 : BinOp.apply .add .W64 ((Sym.load 0 136 8).eval (cCurs4.envAt c.k g st.data)) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rsi)) (BitVec.ofNat 64 8)) =
        a + BitVec.ofNat 64 (8 * (k + 4)) := by
    rw [l128, esi, mul_apply, add_apply, a8]
  refine At2.walkB hp H.at2 wCurs4 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- four more
    have hne : 4 * (n / 4) ≠ 4 + k := by
      have h1 := ec.symm.trans hc.1
      simpa using h1
    have e46 : gOf wCurs4_σ0 (cCurs4.envAt c.k g st.data) 46 = nextAt h (k + 4) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (reg st.data .rdi) = _
      rw [rdi, add_apply, BitVec.add_comm]
      exact nextAt_add h k 4
    obtain ⟨b1, b2, b3, b4⟩ := a7 hne
    refine kN b1 _ st' (curs_next hL C H.base H.o45 H.at2 hm hpc (B := cCurs4) (σ := wCurs4_σ0) (by decide)
      (s1 := 128) (s2 := 32) (a1 := .reg .rdi) (a2 := .bin .add .W64 (fl 128 8) (x8 (.reg .rsi))) rfl rfl rfl
      (by decide) wCurs4_edges.1 (win_cov C hr14 (by decide) a5 a6 wCurs4_cov.1) (hm.df.trans H.df)
      (hrun (by simp) hm) b2 rfl e46 e47 (by decide) (by decide) b3 b4
      ((hm.regs _ _ x0di).trans e46) fun hl ↦ ?_)
      ⟨(hm.regs _ _ x0di).trans e46, (hm.regs _ _ x0cx).trans rcx,
        (hm.regs _ _ x0si).trans (esi.trans (by rw [Nat.add_comm])), (hm.regs _ _ x0dx).trans rdx,
        (hm.regs _ _ x0ax).trans rax⟩
    show BinOp.apply .add .W64 (Env.load _ 0 136 8) (BinOp.apply .mul .W64 (st'.data.regs.get64 .rsi)
      (BitVec.ofNat 64 8)) = _
    rw [hl, hm.regs _ _ x0si]
    rw [l128] at e47
    exact e47
  · -- none left
    have he : 4 * (n / 4) = 4 + k := by
      have h1 := ec.symm.trans hc.2.1
      simpa using h1
    have hz : n % 4 = 0 := of_decide_eq_true (ez.symm.trans hc.1)
    refine kF st' ⟨hpc, leaf_R hb0 hm (hall _ (by simp)).1, hm.df.trans H.df, ?_⟩
    rw [← hks, b5 he hz]
    exact hrun (by simp) hm
  · -- up to three left
    have he : 4 * (n / 4) = 4 + k := by
      have h1 := ec.symm.trans hc.2.1
      simpa using h1
    have hz : n % 4 ≠ 0 := of_decide_eq_false (ez.symm.trans hc.1)
    obtain ⟨ek, ek', b2, b3, b4⟩ := b6 he hz
    have e46 : gOf wCurs4_σ2 (cCurs4.envAt c.k g st.data) 46 = nextAt h (k + 4) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rsi)) (BinOp.apply .mul .W64
          (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rsi)) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))) = _
      rw [rcx, esi, mul_apply, add_ofNat_apply, mul_apply, add_apply, add_apply, nextAt_eq, add_left_comm,
        ← BitVec.ofNat_add, b7]
    refine kL (Nat.pos_of_ne_zero hz) _ st' (ek ▸ curs_next hL C H.base H.o45 H.at2 hm hpc (B := cCurs1)
      (σ := wCurs4_σ2) (by decide) (s1 := 8) (s2 := 8) (a1 := .reg .rcx)
      (a2 := .bin .add .W64 (.reg .rdx) (x8 (.reg .rsi))) rfl rfl rfl (by decide) wCurs4_edges.2.2
      (win_cov C hr14 (by decide) a5 a6 wCurs4_cov.2) (hm.df.trans H.df) (hrun (by simp) hm)
      b2 rfl e46 e47 (by decide) (by decide) b3 b4 ((hm.regs _ _ x2cx).trans e46) fun _ ↦ ?_)
      ⟨by rw [ek]; exact (hm.regs _ _ x2cx).trans e46, ?_, hm.regs _ _ x2si, (hm.regs _ _ x2ax).trans rax⟩
    · refine (hm.regs _ _ x2dx).trans (e47.trans ?_)
      rw [ek']
    · show BinOp.apply .add .W64 (st'.data.regs.get64 .rdx) (BinOp.apply .mul .W64 (st'.data.regs.get64 .rsi)
        (BitVec.ofNat 64 8)) = _
      rw [hm.regs _ _ x2dx, hm.regs _ _ x2si]
      refine Eq.trans ?_ e47
      show BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
      rw [mul_apply, add_apply]
      exact BitVec.add_zero _

/-- **The cursors four at a time, then one** (`3584` to `3614`). -/
theorem curs4_walk (hp : PlacedBut 3626 code c.k) (hL : Layout c) (C : EndCtx c o a h r.streams.size S d0) {n : Nat}
    (hks : n = min S.cursors.length r.streams.size) {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, AtEndFree c h r S mx d0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u k : Nat) (g : Nat → BitVec 64) (st : MachineState), k + 4 * (u + 1) = 4 * (n / 4) →
      CursSt c it o a h r S mx d0 cCurs4 k g st → Curs4R h k n st.data → Eventually (step1 Host.exe) R st := by
  have last : 0 < n % 4 → ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      CursSt c it o a h r S mx d0 cCurs1 (4 * (n / 4) + 0) g' st' → Curs1R h a (4 * (n / 4)) 0 (n % 4) st'.data →
      Eventually (step1 Host.exe) R st' := fun h0 g' st' H' hr ↦
    curs1_walk hp hL C (k0 := 4 * (n / 4)) (n := n % 4) (by omega) kF (n % 4 - 1) 0 g' st' (by omega) H' hr
  intro u
  induction u with
  | zero =>
    exact fun k g st hi H hr ↦ curs4_step hp hL C hks kF last hi H hr fun h ↦ absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    exact fun k g st hi H hr ↦ curs4_step hp hL C hks kF last hi H hr fun _ g' st' H' hr' ↦
      ih (k + 4) g' st' (by omega) H' hr'

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
