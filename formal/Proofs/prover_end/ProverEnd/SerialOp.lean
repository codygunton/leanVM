module

public import ProverAsm.Model.Segments.Stale.Joined
public import ProverAsm.Model.Execute.Ops
public import LeanVM.Prover.ExecuteOp
import ProverAsm.Model.Execute.EmitArms
import ProverAsm.Model.Execute.EmitMem
import LeanVM.Parameters.Field
import ProverAsm.Heavy

/-!
# The serial memory's instructions are steps of the ISA on the last memory

`Final Y rd`: `rd` reads the words of the good memory `Y`. **`OpExec`**: an instruction that succeeds gives a good later memory, and on each last memory `Y` after it the ISA steps from the first registers to the second. An unwritten read is allowed: it gives `0` and leaves `0` written.

Here: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP` (`xor_exec`, `mul_exec`, `set_exec`, `deref_exec'`, `jump_exec`). `KECCAK` is in `SerialKeccak.lean`.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model ProverAsm.Model.Segments.Stale
open ProverAsm.Model.Execute (Mem Plan Run Op Fault GPowTable LawfulGPowTable maxCells maxIndex cellAt runOp)

@[expose] public section

/-- `rd` reads the good memory `Y`. -/
structure Final {T : Type} (Y : Mem T) (rd : K → Option E) : Prop where
  good : Good Y
  read : ∀ c, c < Y.used → rd (g ^ c) = some (Y.cells c).word

/-- What an instruction that succeeds gives. -/
structure OpExec {T : Type} (ins : LeanIsaInstruction) (m m' : Mem T) (r r' : Run) : Prop where
  good : Good m'
  grows : Grows m m'
  exec : ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y → executeWith rd ⟨g ^ r.pc, g ^ r.fp⟩ ins = some ⟨g ^ r'.pc, g ^ r'.fp⟩

end

public section

variable {T : Type} {m m' m1 Y : Mem T} {r r' : Run} {rd : K → Option E} {a b c k : Nat} {v : E}

/-- A cell written on the way is read as written. -/
theorem Final.get (hF : Final Y rd) (hG : Grows m Y) (hw : Wr m c) : rd (g ^ c) = some (m.cells c).word := by
  obtain ⟨h1, h2⟩ := hG.keeps c hw
  have hc : c < Y.used := by
    by_contra hn
    rw [hF.good.ok.1 c (Nat.le_of_not_lt hn)] at h1
    cases h1
  rw [hF.read c hc, h2]

/-- A read's word. -/
theorem Final.read_get (hF : Final Y rd) (hG : Grows (m.read c).2.2 Y) : rd (g ^ c) = some (m.read c).1 := by
  rw [hF.get hG (read_wr m c).1, (read_wr m c).2]

/-- A counted store. -/
theorem putCounted_spec [GPowTable T] (hm : Good m) {p : Nat × Mem T} (h : m.putCounted c v = .ok p) :
    Good p.2 ∧ Grows m p.2 ∧ ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows p.2 Y → rd (g ^ c) = some v := by
  unfold Mem.putCounted at h
  obtain ⟨n, hn, h⟩ := Exec.bind_ok.1 h
  cases h
  obtain ⟨h1, h2⟩ := (put_spec hm.within trivial hn).1
  refine ⟨(hm.put hn).bump c, (Grows.put hm hn).trans (.bump n c), fun Y rd hF hG ↦ ?_⟩
  rw [hF.get ((Grows.bump n c).trans hG) h1, h2]

private theorem inK_ok {x : K} (h : Execute.inK v = .ok x) : IsInK v ∧ x = v.limb 0 := by
  unfold Execute.inK at h
  split at h
  · rename_i hv
    cases h
    exact ⟨hv, rfl⟩
  · cases h

/-! ## `XOR`, `MUL`, `SET` -/

private theorem arithTail_exec [GPowTable T] (hm : Good m) {isXor : Bool} {aa ab ac : Nat} {r1 r2 : Run} (h : Execute.arithTail isXor m aa ab ac r1 = .ok (m', r2)) :
    r2 = r1 ∧ Good m' ∧ Grows m m' ∧ ∃ va vb, ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y →
      rd (g ^ aa) = some va ∧ rd (g ^ ab) = some vb ∧ rd (g ^ ac) = some (if isXor then va + vb else va * vb) := by
  unfold Execute.arithTail at h
  have h' : ((((m.read aa).2.2.read ab).2.2.putCounted ac (if isXor then (m.read aa).1 + ((m.read aa).2.2.read ab).1 else (m.read aa).1 * ((m.read aa).2.2.read ab).1)) >>=
      fun p ↦ pure (p.2, r1) : Except Fault (Mem T × Run)) = .ok (m', r2) := h
  obtain ⟨p, hp, he⟩ := Exec.bind_ok.1 h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj he)
  have g1 := hm.read aa
  have g2 := g1.read ab
  obtain ⟨g3, l3, e3⟩ := putCounted_spec g2 hp
  have l2 := (Grows.read (m.read aa).2.2 ab).trans l3
  exact ⟨rfl, g3, (Grows.read m aa).trans l2, _, _, fun Y rd hF hG ↦ ⟨hF.read_get (l2.trans hG), hF.read_get (l3.trans hG), e3 Y rd hF hG⟩⟩

private theorem backSolve_ext [GPowTable T] (hm : Good m) {aa ab ac : Nat} (h : Execute.backSolve m aa ab ac = .ok m') : Good m' ∧ Grows m m' := by
  unfold Execute.backSolve at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      all_goals
        split at h
        · cases h
        · exact ⟨hm.put h, .put hm h⟩
    · cases h; exact ⟨hm, .refl _⟩
  · cases h; exact ⟨hm, .refl _⟩

theorem xor_exec [GPowTable T] (hm : Good m) (h : Execute.runArith true m r a b c = .ok (m', r')) : OpExec (.xor (g ^ a) (g ^ b) (g ^ c)) m m' r r' := by
  rw [Execute.runArith_eq] at h
  obtain ⟨aa, ha, h⟩ := Exec.bind_ok.1 h
  obtain ⟨ab, hb, h⟩ := Exec.bind_ok.1 h
  obtain ⟨ac, hc, h⟩ := Exec.bind_ok.1 h
  obtain rfl := Execute.cellAt_ok_eq ha
  obtain rfl := Execute.cellAt_ok_eq hb
  obtain rfl := Execute.cellAt_ok_eq hc
  obtain ⟨m1, h1, h⟩ := Exec.bind_ok.1 h
  cases h1
  obtain ⟨rfl, h1, h2, va, vb, h3⟩ := arithTail_exec hm h
  refine ⟨h1, h2, fun Y rd hF hG ↦ ?_⟩
  obtain ⟨hra, hrb, hrc⟩ := h3 Y rd hF hG
  rw [ite_eq_left rfl] at hrc
  simp only [executeWith, ← pow_add, hra, hrb, hrc, guard, Option.pure_def, Option.failure_eq_none, Exec.next_gpow, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]

theorem mul_exec [GPowTable T] (hm : Good m) (h : Execute.runArith false m r a b c = .ok (m', r')) : OpExec (.mulNative (g ^ a) (g ^ b) (g ^ c)) m m' r r' := by
  rw [Execute.runArith_eq] at h
  obtain ⟨aa, ha, h⟩ := Exec.bind_ok.1 h
  obtain ⟨ab, hb, h⟩ := Exec.bind_ok.1 h
  obtain ⟨ac, hc, h⟩ := Exec.bind_ok.1 h
  obtain rfl := Execute.cellAt_ok_eq ha
  obtain rfl := Execute.cellAt_ok_eq hb
  obtain rfl := Execute.cellAt_ok_eq hc
  obtain ⟨m1, h1, h⟩ := Exec.bind_ok.1 h
  obtain ⟨g1, l1⟩ := backSolve_ext hm h1
  obtain ⟨rfl, h1, h2, va, vb, h3⟩ := arithTail_exec g1 h
  refine ⟨h1, l1.trans h2, fun Y rd hF hG ↦ ?_⟩
  obtain ⟨hra, hrb, hrc⟩ := h3 Y rd hF hG
  simp only [Bool.false_eq_true, ↓reduceIte] at hrc
  simp only [executeWith, ← pow_add, hra, hrb, hrc, guard, Option.pure_def, Option.failure_eq_none, Exec.next_gpow, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]

section Op

variable [GPowTable T] [LawfulGPowTable T] {plan : Plan} {ks ks' : Array KeccakState}

omit [LawfulGPowTable T] in
theorem set_exec (hm : Good m) (h : runOp plan ks m r (.set a v) = .ok (m', r', ks')) : OpExec (.setConstant (g ^ a) v) m m' r r' := by
  have h : (cellAt r.fp a >>= fun c ↦ m.putCounted c v >>= fun p ↦ pure (p.2, { r with pc := r.pc + 1 }, ks) : Except Fault _) = .ok (m', r', ks') := h
  obtain ⟨aa, ha, h⟩ := Exec.bind_ok.1 h
  obtain rfl := Execute.cellAt_ok_eq ha
  obtain ⟨p, hp, h⟩ := Exec.bind_ok.1 h
  cases h
  obtain ⟨h1, h2, h3⟩ := putCounted_spec hm hp
  refine ⟨h1, h2, fun Y rd hF hG ↦ ?_⟩
  simp only [executeWith, ← pow_add, h3 Y rd hF hG, guard, Option.pure_def, Option.failure_eq_none, Exec.next_gpow, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]

/-! ## The table of powers -/

/-- A logarithm that is found. -/
theorem gLogOr_ok (hI : LawfulGPowTable.Inv m.g) {x : K} {bound : Nat} (hb : bound ≤ maxIndex) {f : Fault} (h : m.gLogOr x bound f = .ok (k, m')) :
    g ^ k = x ∧ k < bound ∧ ∃ t : T, m' = { m with g := t } ∧ LawfulGPowTable.Inv t := by
  have h1 := Mem.gLogBelow_fst hI (x := x) hb
  have h2 := Mem.gLogBelow_snd m x bound
  have h3 : LawfulGPowTable.Inv (GPowTable.logBelow m.g x bound).2 := LawfulGPowTable.inv_logBelow hI hb
  unfold Mem.gLogOr at h
  rcases hq : m.gLogBelow x bound with ⟨_ | k0, m0⟩
  · rw [hq] at h; cases h
  · rw [hq] at h h1 h2
    cases h
    obtain ⟨h4, h5⟩ := Execute.dlogBelow_some h1.symm
    exact ⟨h4, h5, _, h2, h3⟩

private theorem derefA2_ok (hI : LawfulGPowTable.Inv m.g) {p : E} {x : K} {o a2 : Nat} (h : Execute.derefA2 m p x o = .ok (a2, m')) :
    g ^ a2 = x * g ^ o ∧ ∃ t : T, m' = { m with g := t } ∧ LawfulGPowTable.Inv t := by
  have hb : maxCells ≤ maxIndex := Execute.maxCells_le_maxIndex
  have h1 := Mem.gLogBelow_fst hI (x := x) hb
  have h2 := Mem.gLogBelow_snd m x maxCells
  have h3 : LawfulGPowTable.Inv (GPowTable.logBelow m.g x maxCells).2 := LawfulGPowTable.inv_logBelow hI hb
  have hlog : ∀ {m0 : Mem T} {f : Fault}, m0 = { m with g := (GPowTable.logBelow m.g x maxCells).2 } → m0.gLogOr (x * g ^ o) maxCells f = .ok (a2, m') →
      g ^ a2 = x * g ^ o ∧ ∃ t : T, m' = { m with g := t } ∧ LawfulGPowTable.Inv t := by
    rintro m0 f rfl h
    obtain ⟨h4, -, t, h5, h6⟩ := gLogOr_ok (m := { m with g := (GPowTable.logBelow m.g x maxCells).2 }) h3 hb h
    exact ⟨h4, t, h5, h6⟩
  unfold Execute.derefA2 at h
  rcases hq : m.gLogBelow x maxCells with ⟨_ | k0, m0⟩
  · rw [hq] at h h2
    exact hlog h2 h
  · rw [hq] at h h1 h2
    dsimp only at h
    split at h
    · cases h
      exact ⟨by rw [pow_add, (Execute.dlogBelow_some h1.symm).1], _, h2, h3⟩
    · exact hlog h2 h

/-! ## `DEREF` -/

/-- `DEREF`'s write: the value read through the pointer is the source's. -/
private theorem derefMode_exec (hm : Good m) (hI : LawfulGPowTable.Inv m.g) (hpc : r.pc + 2 < maxIndex) (hfp : r.fp < maxIndex) {a2 a3 : Nat} {mode : DerefMode}
    (h : Execute.derefMode m r a2 a3 mode = .ok m') :
    Good m' ∧ Grows m m' ∧ ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y → a2 < Y.used → a3 < Y.used →
      ∃ v2 v3, rd (g ^ a3) = some v3 ∧ rd (g ^ a2) = some v2 ∧ v2 = derefSource mode ⟨g ^ r.pc, g ^ r.fp⟩ v3 := by
  have hput : ∀ {k : Nat} {w : E}, k < maxIndex → (m.gNote k).put a2 (ofK ((m.gNote k).gPow k)) = .ok m' → (∀ v3, w = derefSource mode ⟨g ^ r.pc, g ^ r.fp⟩ v3) → w = ofK (g ^ k) →
      Good m' ∧ Grows m m' ∧ ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y → a2 < Y.used → a3 < Y.used →
        ∃ v2 v3, rd (g ^ a3) = some v3 ∧ rd (g ^ a2) = some v2 ∧ v2 = derefSource mode ⟨g ^ r.pc, g ^ r.fp⟩ v3 := by
    intro k w hk hp hw he
    have g0 : Good (m.gNote k) := hm.setG _
    have hv : (m.gNote k).gPow k = g ^ k := LawfulGPowTable.pow_note hI hk
    rw [hv] at hp
    obtain ⟨h1, h2⟩ := (put_spec g0.within trivial hp).1
    refine ⟨g0.put hp, (Grows.setG m _).trans (.put g0 hp), fun Y rd hF hG _ h3 ↦ ⟨w, _, hF.read a3 h3, ?_, hw _⟩⟩
    rw [hF.get hG h1, h2, he]
  cases mode with
  | cell =>
    refine ⟨hm.derefCell h, .derefCell hm h, fun Y rd hF hG h2 h3 ↦ ⟨_, _, hF.read a3 h3, hF.read a2 h2, ?_⟩⟩
    exact (hG.joined a2 a3 (derefCell_joined hm h)).word
  | pc => exact hput (w := ofK (g ^ (r.pc + 2))) hpc h (fun _ ↦ by simp only [derefSource, pow_add, mul_comm]) rfl
  | fp => exact hput (w := ofK (g ^ r.fp)) hfp h (fun _ ↦ rfl) rfl

theorem deref_exec' (hm : Good m) (hI : LawfulGPowTable.Inv m.g) (hpc : r.pc + 2 < maxIndex) (hfp : r.fp < maxIndex) {mode : DerefMode}
    (h : runOp plan ks m r (.deref a b c mode) = .ok (m', r', ks')) : OpExec (.deref (g ^ a) (g ^ b) (g ^ c) mode) m m' r r' := by
  rw [Execute.runOp_deref] at h
  obtain ⟨a1, ha, h⟩ := Exec.bind_ok.1 h
  obtain rfl := Execute.cellAt_ok_eq ha
  have g1 := hm.read (r.fp + a)
  have hI1 : LawfulGPowTable.Inv (m.read (r.fp + a)).2.2.g := by rw [Execute.read_g]; exact hI
  have hrd : ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows (m.read (r.fp + a)).2.2 Y → rd (g ^ (r.fp + a)) = some (m.read (r.fp + a)).1 := fun Y rd hF hG ↦ hF.read_get hG
  have l1 := Grows.read m (r.fp + a)
  rcases hq : m.read (r.fp + a) with ⟨p, k1, m1⟩
  rw [hq] at h g1 hI1 hrd l1
  dsimp only at h g1 hI1 hrd l1
  split at h
  swap
  · cases h
  rename_i x hx
  have hpK : IsInK p ∧ x = p.limb 0 := by
    unfold Execute.asBase at hx
    split at hx
    · rename_i hv
      cases hx
      exact ⟨hv, rfl⟩
    · cases hx
  obtain ⟨⟨a2, m2⟩, h2, h⟩ := Exec.bind_ok.1 h
  obtain ⟨e2, t, rfl, hI2⟩ := derefA2_ok hI1 h2
  obtain ⟨a3, h3, h⟩ := Exec.bind_ok.1 h
  obtain rfl := Execute.cellAt_ok_eq h3
  obtain ⟨m3, h3, h⟩ := Exec.bind_ok.1 h
  have h' : (Except.ok (((m3.bump a2).2.bump (r.fp + c)).2, { r with pc := r.pc + 1 }, ks) : Except Fault _) = .ok (m', r', ks') := h
  cases h'
  obtain ⟨g3, l3, e3⟩ := derefMode_exec (g1.setG t) hI2 hpc hfp h3
  have l4 := Grows.bump m3 a2
  have l5 := Grows.bump (m3.bump a2).2 (r.fp + c)
  refine ⟨(g3.bump a2).bump (r.fp + c), l1.trans ((Grows.setG m1 t).trans (l3.trans (l4.trans l5))), fun Y rd hF hG ↦ ?_⟩
  have u5 : max (max m3.used (a2 + 1)) (r.fp + c + 1) ≤ Y.used := by
    have := hG.used
    rwa [Execute.bump_used, Execute.Mem.used_ensure, Execute.bump_used, Execute.Mem.used_ensure] at this
  obtain ⟨v2, v3, h3, h2, hv⟩ := e3 Y rd hF (l4.trans (l5.trans hG)) (by omega) (by omega)
  exact Exec.deref_exec (hrd Y rd hF ((Grows.setG m1 t).trans (l3.trans (l4.trans (l5.trans hG))))) hpK.1 (by rw [e2, hpK.2]) h3 h2 hv

/-! ## `JUMP` -/

omit [LawfulGPowTable T] in
/-- `JUMP` in `runOp`, its reads by name. -/
private theorem runOp_jump : runOp plan ks m r (.jump a b c) =
    (cellAt r.fp a >>= fun a1 ↦ cellAt r.fp b >>= fun a2 ↦ cellAt r.fp c >>= fun a3 ↦ Execute.inK (m.read a1).1 >>= fun x ↦ Execute.inK ((m.read a1).2.2.read a2).1 >>= fun y ↦
      Execute.inK (((m.read a1).2.2.read a2).2.2.read a3).1 >>= fun z ↦
        if x ≠ 0 then (((m.read a1).2.2.read a2).2.2.read a3).2.2.gLogOr y plan.prog.size (.notAGPower y) >>= fun p ↦ p.2.gLogOr z maxCells (.notAGPower z) >>= fun q ↦
          pure (q.2, { r with pc := p.1, fp := q.1 }, ks)
        else pure ((((m.read a1).2.2.read a2).2.2.read a3).2.2, { r with pc := r.pc + 1 }, ks)) := rfl

/-- `JUMP` after its three reads. -/
private theorem jump_tail (hsz : plan.prog.size ≤ maxIndex) (hm : Good m) (hI : LawfulGPowTable.Inv m.g) {vx vy vz : E} (kx : IsInK vx) (ky : IsInK vy) (kz : IsInK vz)
    (h : (if vx.limb 0 ≠ 0 then m.gLogOr (vy.limb 0) plan.prog.size (.notAGPower (vy.limb 0)) >>= fun p ↦ p.2.gLogOr (vz.limb 0) maxCells (.notAGPower (vz.limb 0)) >>= fun q ↦
        pure (q.2, { r with pc := p.1, fp := q.1 }, ks)
      else pure (m, { r with pc := r.pc + 1 }, ks) : Except Fault (Mem T × Run × Array KeccakState)) = .ok (m', r', ks')) :
    Good m' ∧ Grows m m' ∧ ∀ rd : K → Option E, rd (g ^ (r.fp + a)) = some vx → rd (g ^ (r.fp + b)) = some vy → rd (g ^ (r.fp + c)) = some vz →
      executeWith rd ⟨g ^ r.pc, g ^ r.fp⟩ (.jump (g ^ a) (g ^ b) (g ^ c)) = some ⟨g ^ r'.pc, g ^ r'.fp⟩ := by
  split at h
  · rename_i h0
    obtain ⟨⟨pc, m4⟩, h4, h⟩ := Exec.bind_ok.1 h
    obtain ⟨⟨fp, m5⟩, h5, h⟩ := Exec.bind_ok.1 h
    cases h
    obtain ⟨e4, -, t4, rfl, hI4⟩ := gLogOr_ok hI hsz h4
    obtain ⟨e5, -, t5, rfl, -⟩ := gLogOr_ok hI4 Execute.maxCells_le_maxIndex h5
    refine ⟨(hm.setG t4).setG t5, (Grows.setG m t4).trans (Grows.setG _ t5), fun rd hra hrb hrc ↦ ?_⟩
    have hnz : vx ≠ 0 := fun h ↦ h0 (by rw [h, limb_zero])
    simp only [executeWith, ← pow_add, hra, hrb, hrc, kx, ky, kz, hnz, and_self, guard, Option.pure_def, Option.failure_eq_none, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, e4, e5]
  · rename_i h0
    cases h
    refine ⟨hm, .refl m, fun rd hra hrb hrc ↦ ?_⟩
    obtain rfl : vx = 0 := Exec.eq_zero_of_limbs (not_not.1 h0) kx
    simp only [executeWith, ← pow_add, hra, hrb, hrc, kx, ky, kz, and_self, guard, Option.pure_def, Option.failure_eq_none, Exec.next_gpow, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]

theorem jump_exec (hsz : plan.prog.size ≤ maxIndex) (hm : Good m) (hI : LawfulGPowTable.Inv m.g) (h : runOp plan ks m r (.jump a b c) = .ok (m', r', ks')) :
    OpExec (.jump (g ^ a) (g ^ b) (g ^ c)) m m' r r' := by
  rw [runOp_jump] at h
  obtain ⟨a1, h1, h⟩ := Exec.bind_ok.1 h
  obtain ⟨a2, h2, h⟩ := Exec.bind_ok.1 h
  obtain ⟨a3, h3, h⟩ := Exec.bind_ok.1 h
  obtain ⟨x, hx, h⟩ := Exec.bind_ok.1 h
  obtain ⟨y, hy, h⟩ := Exec.bind_ok.1 h
  obtain ⟨z, hz, h⟩ := Exec.bind_ok.1 h
  obtain rfl := Execute.cellAt_ok_eq h1
  obtain rfl := Execute.cellAt_ok_eq h2
  obtain rfl := Execute.cellAt_ok_eq h3
  obtain ⟨kx, rfl⟩ := inK_ok hx
  obtain ⟨ky, rfl⟩ := inK_ok hy
  obtain ⟨kz, rfl⟩ := inK_ok hz
  -- the memories after the reads, by name
  have l1 := Grows.read m (r.fp + a)
  have g1 := hm.read (r.fp + a)
  have r1 : ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows (m.read (r.fp + a)).2.2 Y → rd (g ^ (r.fp + a)) = some (m.read (r.fp + a)).1 := fun Y rd hF hG ↦ hF.read_get hG
  have i1 : LawfulGPowTable.Inv (m.read (r.fp + a)).2.2.g := by rw [Execute.read_g]; exact hI
  clear h1 h2 h3 hx hy hz
  generalize (m.read (r.fp + a)).2.2 = m1 at h ky kz l1 g1 r1 i1
  generalize (m.read (r.fp + a)).1 = vx at h kx r1
  have l2 := Grows.read m1 (r.fp + b)
  have g2 := g1.read (r.fp + b)
  have r2 : ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows (m1.read (r.fp + b)).2.2 Y → rd (g ^ (r.fp + b)) = some (m1.read (r.fp + b)).1 := fun Y rd hF hG ↦ hF.read_get hG
  have i2 : LawfulGPowTable.Inv (m1.read (r.fp + b)).2.2.g := by rw [Execute.read_g]; exact i1
  generalize (m1.read (r.fp + b)).2.2 = m2 at h kz l2 g2 r2 i2
  generalize (m1.read (r.fp + b)).1 = vy at h ky r2
  have l3 := Grows.read m2 (r.fp + c)
  have g3 := g2.read (r.fp + c)
  have r3 : ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows (m2.read (r.fp + c)).2.2 Y → rd (g ^ (r.fp + c)) = some (m2.read (r.fp + c)).1 := fun Y rd hF hG ↦ hF.read_get hG
  have i3 : LawfulGPowTable.Inv (m2.read (r.fp + c)).2.2.g := by rw [Execute.read_g]; exact i2
  generalize (m2.read (r.fp + c)).2.2 = m3 at h l3 g3 r3 i3
  generalize (m2.read (r.fp + c)).1 = vz at h kz r3
  obtain ⟨g4, l4, h4⟩ := jump_tail (a := a) (b := b) (c := c) hsz g3 i3 kx ky kz h
  exact ⟨g4, l1.trans (l2.trans (l3.trans l4)), fun Y rd hF hG ↦ h4 rd (r1 Y rd hF (l2.trans (l3.trans (l4.trans hG)))) (r2 Y rd hF (l3.trans (l4.trans hG))) (r3 Y rd hF (l4.trans hG))⟩

end Op

end

end ProverEnd

#guard_axioms ProverEnd.xor_exec
#guard_axioms ProverEnd.mul_exec
#guard_axioms ProverEnd.set_exec
#guard_axioms ProverEnd.deref_exec'
#guard_axioms ProverEnd.jump_exec
