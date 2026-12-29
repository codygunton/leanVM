module

public import ProverAsm.Layout.X64.Build.Back.EndOwn
public import ProverAsm.Layout.X64.Build.Back.EndRet
public import ProverAsm.Layout.X64.Build.Back.EndWalks

/-!
# The build's end (S6), 2581 to 2624 (x86-64)

- `win_step`, `gp_step`: the build's own blocks, the windows' and `g_powers`' buffer, go back.
- `end_2624`: **from the facts after the bytecode counters to the execution's move**.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Kraken.Labels] {A : Cut2} {n : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf} {t : Tgt}

omit [Kraken.Labels] in
/-- A leaf that branches to `t`'s cut. -/
theorem leaf_at (ht0 : tgtF t.e.B.i = some t) (hs0 : lf.stop = .at t.e.B.i) (hlf : LeafIs A lim false tgtF lf) :
    edgeT A lim t lf.S = true := by
  rcases hlf with ⟨_, _, _, hp, _⟩ | ⟨t', h, ht, hok⟩ | ⟨t', l, h, _⟩
  · cases hp
  · rw [← Stop.at.inj (hs0.symm.trans h), ht0] at ht
    obtain rfl := Option.some.inj ht
    exact hok
  · rcases h with h | h <;> (rw [hs0] at h; cases h)

omit [Kraken.Labels] in
/-- A leaf that calls `free` and returns to `t`'s cut. -/
theorem leaf_free (ht0 : tgtF t.e.B.i = some t) {x : Sym} (hf : isFree t.e.B.i x lf = true) (hlf : LeafIs A lim false
    tgtF lf) :
    (lf.stop = .call "free" t.e.B.i ∨ lf.stop = .callAt (.label "free") t.e.B.i) ∧ callT A lim t lf.S = true ∧
    lf.S.reg .rsp = some (.ptr 0 0) ∧
      lf.S.reg .rdi = some x := by
  unfold isFree at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨hs, h1⟩, h2⟩ := hf
  refine ⟨hs, ?_, h1, h2⟩
  rcases hlf with ⟨_, h, _, _, _⟩ | ⟨t', h, _, _⟩ | ⟨t', l, h, _, ht, _, hok⟩
  · rcases hs with hs | hs <;> (rw [hs] at h; cases h)
  · rcases hs with hs | hs <;> (rw [hs] at h; cases h)
  · have e : t.e.B.i = t'.e.B.i := by
      rcases hs with hs | hs <;> rcases h with h | h <;> rw [hs] at h <;>
        first | exact (Stop.call.inj h).2 | exact (Stop.callAt.inj h).2 | cases h
    rw [← e, ht0] at ht
    obtain rfl := Option.some.inj ht
    exact hok

omit [Kraken.Labels] in
/-- `oldTo` at a `free`. -/
theorem old_free (ho : oldTo n A tgtF lf = true) (ht0 : tgtF t.e.B.i = some t)
    (hs : lf.stop = .call "free" t.e.B.i ∨ lf.stop = .callAt (.label "free") t.e.B.i) :
    t.e.B.rs.length ≤ pB (σB t.e lf.S) (exOf t.e.res t.e.resM) A t.e.B ∧ ∀ q ∈ σB t.e lf.S, n ≤ q.1 :=
  oldTo_spec ho (.inr (hs.imp (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩)) ht0

theorem isZ_eval {E : Env} {v m : Nat} (hv : E.vars v = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) :
    (isZ v).eval E = decide (m = 0) := by
  show CmpOp.apply .eq .W64 (E.vars v) (BitVec.ofNat 64 0) = _
  rw [hv]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
    simpa using this
  · rintro rfl
    rfl

end

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {A : Cut2} {st : MachineState} {rem : List (BitVec 64 × Nat)}

/-- **The windows' `free`** (2585). -/
theorem win_step (hp : Placed code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    {t : Nat} (ht : t < 2) (hA : AtT cd m0 (c2581F t) (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 ownL) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2586 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun g ↦
        [gbOf g]) g' st') st := by
  refine AtT.walk hp hA (win_ok t ht) hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkW, Bool.and_eq_true] at hc
  obtain ⟨ho, hf⟩ := hc
  obtain ⟨hs, hok, h1, h2⟩ := leaf_free (t := { e := { B := c2586, call := some "free" } }) rfl hf hlf
  obtain ⟨o1, o2⟩ := old_free (t := { e := { B := c2586, call := some "free" } }) ho rfl hs
  refine (own_free (B := c2586) (y := (g 173, 16 * nCols)) (ys := [gbOf g]) h hSr hfree (hA.imp hA.p) rfl rfl hs hok h1
      o1 o2 hl
    (hl.1.regs _ _ h2) (by show 0 < 16 * nCols; decide)).mono fun st2 ⟨g', hA'⟩ ↦ ⟨g', hA'.imp ?_⟩
  obtain ⟨⟨fr, l, σ, x1, x2⟩, he⟩ := hA'.p
  refine ⟨fr, l, σ, x1, ?_⟩
  have : gbOf g' = gbOf g := by unfold gbOf; rw [he 22 (by decide), he 26 (by decide)]
  dsimp only
  rw [this]
  exact x2

/-- **The `Witness` and `g_powers`' buffer's `free`** (2586 to 2624). -/
theorem gp_step (hp : Placed code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    (hA : AtT cd m0 c2586 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun g ↦ [gbOf g]) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦
        [])
        g' st') st := by
  have hA1 : AtT cd m0 c2586 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ [gbOf g]) g st := hA.imp hA.p
  refine AtT.walk hp hA gp_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkG, optFree, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨ho, ⟨hf, hz⟩ | ⟨hs, -⟩⟩ := hc
  · obtain ⟨hs, hok, h1, h2⟩ := leaf_free (t := { e := { B := c2624, call := some "free" } }) rfl hf hlf
    obtain ⟨o1, o2⟩ := old_free (t := { e := { B := c2624, call := some "free" } }) ho rfl hs
    have hz := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hz)
    rw [isZ_eval (m := (g 26).toNat) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl) (g 26).isLt,
        decide_eq_false_iff_not] at hz
    exact (own_free (B := c2624) (y := gbOf g) (ys := []) h hSr hfree hA1 rfl rfl hs hok h1 o1 o2 hl (hl.1.regs _ _ h2)
      (by show 0 < 8 * _; omega)).mono fun st2 ⟨g', hA'⟩ ↦ ⟨g', hA'.imp hA'.p.1⟩
  · have hs := beq_iff_eq.1 hs
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2624, call := some "free" } }) ho (.inl hs) rfl
    exact .done _ (own_edge h (by omega) hA1 rfl (t := { e := { B := c2624, call := some "free" } }) rfl rfl hs
      (leaf_at (t := { e := { B := c2624, call := some "free" } }) rfl hs hlf) o1 o2 hl)

/-! ## The start's blocks -/

/-- **2581 to 2624**: the windows' block and `g_powers`' go back, the `Witness` is written at `1824(%rsp)`. -/
theorem end_2624 (hp : Placed code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) {t : Nat} (ht : t < 2)
    (hA : AtT cd m0 (c2581 t) (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (bcF a) (freed1 a)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦
        []) g' st') st := by
  obtain ⟨g1, h1⟩ := end_start ht hA
  exact (win_step hp h hSr hfree ht h1).bind fun _ ⟨_, h2⟩ ↦ gp_step hp h hSr hfree h2

end

end

#guard_axioms end_2624

end ProverAsm.Layout.X64.Build.Back
