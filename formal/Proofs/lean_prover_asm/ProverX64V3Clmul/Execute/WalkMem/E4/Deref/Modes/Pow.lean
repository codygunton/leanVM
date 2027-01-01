module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Post
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowLoads

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Pc` and `Fp`, the stride

`Pc` and `Fp` are one code with `k` (`pc + 2`, `fp`): `GPow::note(k)` (its stride covered, then
`g^k` found in the index or `Index::insert`ed), then `put(a2, g^k)`.

- `powK`: the mode's `k`; `powAt`: where its code starts (`4870`, `4926`), `k`'s stride covered.
- `PowOk`: from there, the modes' end (`ModesPost`).
- `extend_step`: `k`'s stride not covered: `GPow::extend(&mut g, k)` (`6816`, `6826`), back at
  `powAt` with the model's `gGrow k`, which `derefMode` does first (`derefMode_gGrow`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (Mem Run derefMode maxCells)
open ProverAsm.Model.Hints (GPow maxIndex)

@[expose] public section

/-- The mode's exponent: `pc + 2` (`Pc`), `fp` (`Fp`). -/
def powK (r : Run) : DerefMode → Nat
  | .pc => r.pc + 2
  | .fp => r.fp
  | .cell => 0

/-- Where the mode's code starts, `k`'s stride covered. -/
def powAt : DerefMode → Nat
  | .pc => 4870
  | .fp => 4926
  | .cell => 0

/-- `GPow::extend`'s call for the mode. -/
def extendAt : DerefMode → Nat
  | .pc => 6816
  | .fp => 6826
  | .cell => 0

/-! ## The model -/

theorem extendLoop_size (step : LeanVM.Parameters.K) :
    ∀ (n : Nat) (t : GPow), (GPow.extendLoop step n t).strides.size = t.strides.size + n
  | 0, t => rfl
  | n + 1, t => by
    rw [GPow.extendLoop, extendLoop_size step n]
    simp only [Array.size_push]
    omega

/-- `grow_to` covers. -/
theorem growTo_covers (t : GPow) (k : Nat) : k / ProverAsm.Model.Hints.stride < (t.growTo k).strides.size := by
  unfold GPow.growTo GPow.extend
  split
  · rw [extendLoop_size]; omega
  · omega

theorem growTo_growTo (t : GPow) (k : Nat) : (t.growTo k).growTo k = t.growTo k := by
  have h := growTo_covers t k
  show (if (t.growTo k).strides.size ≤ k / ProverAsm.Model.Hints.stride then _ else _) = _
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega)

/-- **`gGrow k` before the mode's write** changes nothing: `g_note(k)` grows to `k` first. -/
theorem derefMode_gGrow (x : Mem GPow) (r : Run) (a2 a3 : Nat) {mode : DerefMode}
    (hm : mode ≠ .cell) :
    derefMode (x.gGrow (powK r mode)) r a2 a3 mode = derefMode x r a2 a3 mode := by
  have e : ∀ k, (x.gGrow k).gNote k = x.gNote k := fun k ↦ by
    show ({ x with g := GPow.note (GPow.growTo x.g k) k } : Mem GPow) = { x with g := GPow.note x.g k }
    simp only [GPow.note, growTo_growTo]
  cases mode with
  | cell => exact absurd rfl hm
  | pc => simp only [derefMode, powK, e]
  | fp => simp only [derefMode, powK, e]

variable [Host]

/-- **`Pc`/`Fp` from its start**: R11 the `Mem`, R12 `k`'s stride `k / 64`, R13 `pc + 2`, R14
`a2`, R15 `a3`, RSI the strides' count, `k` below `MAX_INDEX` and its stride covered. -/
def PowOk (c : Ctx) : Prop :=
  ∀ {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 k : Nat} {mode : DerefMode}
    {st : MachineState}, mode ≠ .cell →
    Placed ExecuteMem.code k → On c s0 L m0 → ModeRun c s0 L m0 o1 a2 a3 s st.data →
    st.pc = Host.addrOf (k + powAt mode) → reg st.data .r11 = c.ma →
    reg st.data .r12 = BitVec.ofNat 64 (powK s0.r mode / 64) →
    reg st.data .r13 = BitVec.ofNat 64 (s0.r.pc + 2) → reg st.data .r14 = BitVec.ofNat 64 a2 →
    reg st.data .r15 = BitVec.ofNat 64 a3 → reg st.data .rsi = BitVec.ofNat 64 s.mem.g.strides.size → powK s0.r mode < maxIndex →
    s.mem.g.covers (powK s0.r mode) = true →
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 s.mem) st

/-- The modes' end for `x` is the modes' end for `x'` of the same `derefMode`. -/
theorem ModesPost.congr {c : Ctx} {k : Nat} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 : Nat}
    {mode : DerefMode} {a2 a3 : Nat} {x x' : Mem GPow}
    (he : derefMode x s0.r a2 a3 mode = derefMode x' s0.r a2 a3 mode) {st : MachineState}
    (h : ModesPost c k s0 L m0 o1 mode a2 a3 x st) : ModesPost c k s0 L m0 o1 mode a2 a3 x' st := by
  rcases h with ⟨hpc, s', hT, hm⟩ | ⟨hk, hpc, s', eb, f, hon, hst, he', hb, hm⟩ | h
  · exact .inl ⟨hpc, s', hT, he ▸ hm⟩
  · exact .inr (.inl ⟨hk, hpc, s', eb, f, hon, hst, he', hb, he ▸ hm⟩)
  · exact .inr (.inr (h.imp (And.imp_left fun ⟨f, hf⟩ ↦ ⟨f, he ▸ hf⟩)))

/-- The walks back from `GPow::extend` (`6817`, `6827`). -/
def extendRet : DerefMode → Nat
  | .pc => 6817
  | .fp => 6827
  | .cell => 0

/-- **`k`'s stride not covered**: at `GPow::extend`'s call (`extendAt`), RDI `ma + 48`, RSI `k`;
the call's return covers `k`, then `PowOk`. -/
theorem extend_step {c : Ctx} {k : Nat} (hpl : Placed ExecuteMem.code k) {s0 s : LS} {L : Nat}
    {m0 : MachineData} {o1 a2 a3 : Nat} {mode : DerefMode} (hc : mode ≠ .cell)
    (h0 : On c s0 L m0) {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + extendAt mode)) (hrdi : reg st.data .rdi = c.ma + 48#64)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (powK s0.r mode))
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (s0.r.pc + 2))
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 a2) (hr15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (powK s0.r mode / 64))
    (hkI : powK s0.r mode < maxIndex)
    (hnc : s.mem.g.strides.size ≤ powK s0.r mode / ProverAsm.Model.Hints.stride)
    (hext : MemExtendSpec c.rt c.S) (hbaby : BabyBlocksPos) (hpow : PowOk c) :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 s.mem) st := by
  have hk64 : powK s0.r mode < 2 ^ 64 := by
    have : maxIndex = 2 ^ 30 := rfl
    omega
  have hcall : ∃ S, NativeRustcX64.Sym.run ExecuteMem.code jt [] (extendAt mode) sNone =
      some [⟨[], S, .call ProverX64V3Clmul.Hints.gpowExtendLabel (extendRet mode)⟩] ∧
      callLeaf S = true := by
    cases mode with
    | cell => exact absurd rfl hc
    | pc => exact ⟨_, wC6816, call_leaves _ (by simp)⟩
    | fp => exact ⟨_, wC6826, call_leaves _ (by simp)⟩
  obtain ⟨S, hw, hS⟩ := hcall
  refine h.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.gGrow (powK s0.r mode))
    (rt := fun _ _ ↦ True) hpl h0 hw hS hpc (hext s.σ s.hm s.mem s.tb c.ma).at
    (fun m1 hr _ _ hpre ↦ ⟨hpre, by rw [hr .rdi (by decide), hrdi], by
      rw [hr .rsi (by decide), hrsi, E1.toNat_ofNat_lt hk64]; exact hnc, by
      rw [hr .rsi (by decide), hrsi, E1.toNat_ofNat_lt hk64]; exact hkI⟩)
    (fun m1 m' hr hq ↦ by
      rw [hr .rsi (by decide), hrsi, E1.toNat_ofNat_lt hk64] at hq; exact hq)
    (fun p hp ↦ hp.elim) hbaby (fun _ h ↦ ModesPost.stop _ (.inl h))
    fun st2 hpc2 σ' hm' tb' hrun _ _ _ _ _ hsaved ↦ ?_
  have H := hrun rfl
  obtain ⟨hwf, hm⟩ := H.run.on.none_match 0
  have hsv : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := hsaved
  have hcov : (s.mem.gGrow (powK s0.r mode)).g.covers (powK s0.r mode) = true := by
    unfold GPow.covers
    exact decide_eq_true (growTo_covers _ _)
  -- The walk back: `k`'s stride against the strides' count, now covered.
  have hcont : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + powAt mode) →
      ModeRun c s0 L m0 o1 a2 a3 { s with σ := σ', mem := s.mem.gGrow (powK s0.r mode), hm := hm', tb := tb' } st3.data →
      reg st3.data .r11 = c.ma → reg st3.data .rsi = BitVec.ofNat 64 (s.mem.gGrow (powK s0.r mode)).g.strides.size →
      (∀ r, r ≠ .r11 → r ≠ .rsi → r ≠ .rsp → reg st3.data r = reg st2.data r) →
      Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 s.mem) st3 := by
    intro st3 hpc3 H3 h11 h6 hr3
    refine (hpow hc hpl h0 H3 hpc3 h11 ?_ ?_ ?_ ?_ h6 hkI hcov).mono fun _ hp ↦
      ModesPost.congr (derefMode_gGrow _ _ _ _ hc) hp
    · rw [hr3 .r12 (by decide) (by decide) (by decide), hsv .r12 rfl, hr12]
    · rw [hr3 .r13 (by decide) (by decide) (by decide), hsv .r13 rfl, hr13]
    · rw [hr3 .r14 (by decide) (by decide) (by decide), hsv .r14 rfl, hr14]
    · rw [hr3 .r15 (by decide) (by decide) (by decide), hsv .r15 rfl, hr15]
  cases mode with
  | cell => exact absurd rfl hc
  | pc =>
    refine walk_then hpl w6817 hwf ⟨trivial, trivial, trivial⟩ hpc2 hm
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨hc3, _⟩, _⟩ ↦ (E1.ult_dead hc3 (i := .reg .r12) ((hsv .r12 rfl).trans hr12) H.run.on.l64
        (of_decide_eq_true hcov) (Nat.lt_of_le_of_lt H.run.on.held.gp.1.2.2.2 hm'.gh.cap.isLt)).elim, trivial⟩
    · obtain ⟨hrsp, hw0, h11, h6, hregs⟩ := ret_leaves.1
      exact hcont st3 hpc3 (H.leaf hwf hm3 hrsp hw0 (by decide) (by simp) (by decide) (by decide))
        ((hm3.regs .r11 _ h11).trans (ptr2_eval _ _ _ _)) ((hm3.regs .rsi _ h6).trans H.run.on.l64) fun r h1 h2 h3 ↦
          hm3.regs r _ (hregs r h1 h2 h3)
  | fp =>
    refine walk_then hpl w6827 hwf ⟨trivial, trivial, trivial⟩ hpc2 hm
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨hc3, _⟩, _⟩ ↦ (E1.ult_dead hc3 (i := .reg .r12) ((hsv .r12 rfl).trans hr12) H.run.on.l64
        (of_decide_eq_true hcov) (Nat.lt_of_le_of_lt H.run.on.held.gp.1.2.2.2 hm'.gh.cap.isLt)).elim, trivial⟩
    · obtain ⟨hrsp, hw0, h11, h6, hregs⟩ := ret_leaves.2
      exact hcont st3 hpc3 (H.leaf hwf hm3 hrsp hw0 (by decide) (by simp) (by decide) (by decide))
        ((hm3.regs .r11 _ h11).trans (ptr2_eval _ _ _ _)) ((hm3.regs .rsi _ h6).trans H.run.on.l64) fun r h1 h2 h3 ↦
          hm3.regs r _ (hregs r h1 h2 h3)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
