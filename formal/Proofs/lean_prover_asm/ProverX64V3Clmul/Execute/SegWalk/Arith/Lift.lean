module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Assemble
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Exits
public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpRowOf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): the loop's obligation

`arith_ok`: ops `0` and `1` (`Xor`, `Mul`) meet `Loop.OpOk`, given the handler's callees'
contracts (`Callees`) under the run `ρ` on the callees' stack below the walk's frame. From the loop's `OpPre` and
`OpModel`, the handler's precondition (`OpPre.toOp`), then the handler's contract
(`arith_spec`), lifted by `op_post` with the error exits' `exits_ok`. The model: `runOpS` of the
op is `runArithS`'s (`runOpS_arith`); a step advances the pc only, records one row (`rowS`) and
drains the pending counts (`arith_ok_eq`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (opTag)
open ProverAsm.Model.Execute (Run Op Plan Fault runOpS runArithS maxSteps)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- `Xor` (`true`) or `Mul`'s op. -/
def arithOp : Bool → Nat → Nat → Nat → Op
  | true, a, b, c => .xor a b c
  | false, a, b, c => .mul a b c

end

public section

/-- **`runOpS` of `Xor`/`Mul`** is `runArithS`, the Keccak steps kept. -/
theorem runOpS_arith (plan : Plan) (ks : Array KeccakState) (r : Run) (isXor : Bool) (a b c : Nat)
    (mem : SegMem GPow) :
    runOpS plan ks r (arithOp isXor a b c) mem = match runArithS isXor r a b c mem with
      | .ok (r', m') => .ok ((r', ks), m')
      | .error f => .error f := by
  cases isXor <;>
  · show StateT.bind (σ := SegMem GPow) (m := Except Fault) (runArithS _ r a b c)
      (fun y ↦ pure (y, ks)) mem = _
    simp only [StateT.bind]
    rcases runArithS _ r a b c mem with f | ⟨r', m'⟩ <;> rfl

/-- `observe` keeps the rows. -/
theorem observe_rows (s : SegMem GPow) (c : Nat) : (s.observe c).2.seg.rows = s.seg.rows := by
  have hs := SegMem.slot_rows s c
  unfold SegMem.observe
  generalize s.slot c = p at hs ⊢
  obtain ⟨x, t⟩ := p
  dsimp only at hs ⊢
  split <;> (try split) <;> exact hs

/-- **`MUL`'s back-solve keeps the rows.** -/
theorem backRun_rows {isXor : Bool} {aa ab ac : Nat} {s s1 : SegMem GPow}
    (h : backRun isXor aa ab ac s = .ok ((), s1)) : s1.seg.rows = s.seg.rows := by
  cases isXor
  · by_cases hw : (s.observe ac).1.state = .written
    · by_cases hne : Back.hasA (s.observe ac).2 aa = Back.hasB (s.observe ac).2 aa ab
      · rw [Back.backRun_same hw hne] at h
        cases h
        simp only [Back.obsAB, observe_rows]
      · by_cases h0 : ((Back.obsAB (s.observe ac).2 aa ab).observe
            (Back.cellK (Back.hasA (s.observe ac).2 aa) aa ab)).1.word = 0
        · rw [Back.backRun_zero hw hne h0] at h
          cases h
        · rw [Back.backRun_put hw hne h0] at h
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
          rw [← h]
          simp only [SegMem.put_rows, observe_rows, Back.obsAB]
    · rw [Back.backRun_unwritten hw] at h
      cases h
      exact observe_rows s ac
  · cases h
    rfl

/-- **A step of `Xor`/`Mul`**: the pc advanced, one row recorded, the pending counts drained. -/
theorem arith_ok_eq {isXor : Bool} {r r' : Run} {a b c : Nat} {mem mem' : SegMem GPow}
    (h : runArithS (M := SegMem GPow) isXor r a b c mem = .ok (r', mem')) :
    r' = { r with pc := r.pc + 1 } ∧ (∀ t, mem'.seg.rows t ≤ mem.seg.rows t + 1) ∧
      mem'.seg.pending = #[] ∧ mem'.seg.nbump = 0 := by
  rw [arith_step] at h
  split_ifs at h
  · rw [arithRun_eq] at h
    rcases hb : backRun isXor (r.fp + a) (r.fp + b) (r.fp + c) mem with f | ⟨⟨⟩, s1⟩ <;>
      rw [hb] at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨rfl, fun t ↦ ?_, rfl, rfl⟩
      simp only [rowOut, SegMem.row, ProverAsm.Model.Segments.setAt, RowKit.bump_rows,
        SegMem.put_rows, Reads.readsOut_rows, backRun_rows hb]
      by_cases ht : t = (if isXor then 0 else 1)
      · subst ht
        simp
      · simp [ht]

/-- **The cells `Xor`/`Mul`'s emit names.** -/
theorem arith_cells {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {ks ks' : Array KeccakState}
    {r r' : Run} {isXor : Bool} {a b c : Nat} {mem mem' : SegMem GPow}
    {e : ProverAsm.Model.Trace.Emit}
    (h : ProverAsm.Model.Execute.runOpE plan prog ks r (arithOp isXor a b c) mem =
      .ok (((r', ks'), e), mem')) : e.cells = [r.fp + a, r.fp + b, r.fp + c] := by
  cases isXor <;>
  · change StateT.bind (σ := SegMem GPow) (m := Except Fault) (runArithS _ r a b c)
      (fun y ↦ pure ((y, ks), _)) mem = _ at h
    simp only [StateT.bind] at h
    rcases hx : runArithS (M := SegMem GPow) _ r a b c mem with f | ⟨r1, m1⟩ <;> rw [hx] at h
    · cases h
    · cases h; rfl

variable [Host] {ρ : RunCfg}

/-- **`Xor`/`Mul` from the loop**: at the handler's entry (directive 4510) in the loop's `OpPre`
for `arithOp isXor a b c'`, the op's state `OpModel`, the handler's callees' contracts on the
callees' stack: `OpPost`. -/
theorem arith_post (hR : ρ.Ok) (hF : ρ.Full) {k : Nat} (hpl : Placed code k) {c : Ctx} {s : LS} {isXor : Bool}
    {a b c' : Nat} {m : MachineData} (hC : Callees ρ c.rt c.hS) (hI : LoopIn ρ c s m) (hroom : Room ρ s.mem 6 64)
    (P : Loop.OpPre c s (arithOp isXor a b c') m) (M : OpModel s) :
    Eventually ρ.tr (OpPost ρ c k s (arithOp isXor a b c') m)
      ⟨m, Host.addrOf (k + 4510)⟩ := by
  have h := P.on
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hA0 : ArithAt (c.opc s m) isXor a b c' := by
    obtain ⟨htag, hat⟩ := P.opBytes
    obtain ⟨ha, hb, hc⟩ := c.LK.opAt_arith _ _ _ a b c' hat (by cases isXor <;> simp [arithOp])
    refine ⟨?_, ha.2, hb.2, hc.2⟩
    show wordOf m.dmem (opAddr c s.r.pc + 0#64) 1 = _
    rw [BitVec.add_zero, htag.2]
    cases isXor <;> rfl
  have hfr : ArithFrame (c.opc s m) :=
    ⟨h.slot (w := (176, 8, (c.sa + 48#64).toNat)) (by simp [slotWords]),
      h.slot (w := (488, 8, (c.sa + 24#64).toNat)) (by simp [slotWords]),
      h.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords])⟩
  have hrows : s.mem.seg.rows (if isXor then 0 else 1) < 2 ^ 32 :=
    lt_of_le_of_lt (M.rows _) (lt_trans M.lim (by decide))
  refine (arith_spec (r := s.r) hR hF (hI.octx hroom _ _) hpl hC (P.toOp M) (hroom.mono (Nat.le_refl _) (by decide)) hA0 hfr M.pcNext hrows M.fit
    M.cnt_lt rfl rfl).bindR
    fun st hst ↦ op_post (fw := fw (c.opc s m)) (exits := errExits) hR hI P
      (fun p hw hk ↦ frameW_free (by decide) hnw hw hk) (by decide) (exits_ok hR hpl) (by decide) ?_
  rcases hst with ⟨hpc, r', s', hrun, hN⟩ | ⟨e, he, hpc, f, hrun, hE⟩ | hs
  all_goals try change runArithS (M := SegMem GPow) isXor s.r a b c' s.mem = _ at hrun
  · obtain ⟨rfl, hrows', hpend, hnb⟩ := arith_ok_eq hrun
    exact .inl ⟨hpc, _, s', _, _, by rw [runOpS_arith, hrun], hN,
      opFields_of (by have := M.pcNext; omega) (lt_of_wordAt4 (P.toOp M).opLocals.fp32) (fun _ _ ↦ arith_cells) (fun ins hi ↦ by
        cases isXor <;> cases ins <;> first | exact ⟨rfl, rfl⟩ | exact False.elim hi)
        (by cases isXor <;> decide), ⟨rfl, rfl, rfl, rfl⟩, M.pcNext,
      hrows', hpend, hnb⟩
  · exact .inr (.inl ⟨e, he, hpc, f, _, by rw [runOpS_arith, hrun], hE⟩)
  · exact .inr (.inr hs)

/-- **`Xor` and `Mul` meet the loop's obligation** (`OpOk`, ops `0` and `1`), given the handler's
callees' contracts (`Callees`) on the callees' stack below the walk's frame and its return slot. -/
theorem arith_ok {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hR : ρ.Ok) (hF : ρ.Full) (hC : Callees ρ rt (S - (walkFrame + 8))) : OpOk ρ K LK rt S 0 ∧ OpOk ρ K LK rt S 1 := by
  have key : ∀ t, t = 0 ∨ t = 1 → OpOk ρ K LK rt S t := by
    intro t ht k hpl c s op m hIs htag P M hI hroom _
    obtain ⟨-, -, hrt, hS⟩ := hIs
    have hC' : Callees ρ c.rt c.hS := by
      subst hrt hS
      exact hC
    obtain ⟨isXor, a, b, c', rfl⟩ : ∃ isXor a b c', op = arithOp isXor a b c' := by
      cases op with
      | xor a b c' => exact ⟨true, a, b, c', rfl⟩
      | mul a b c' => exact ⟨false, a, b, c', rfl⟩
      | _ => simp only [opTag] at htag; omega
    have he : opEntry t = 4510 := by rcases ht with rfl | rfl <;> rfl
    rw [he]
    exact arith_post hR hF hpl hC' hI hroom P M
  exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Arith.arith_ok_eq
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Arith.arith_ok

end ProverX64V3Clmul.Execute.SegWalk.Arith
