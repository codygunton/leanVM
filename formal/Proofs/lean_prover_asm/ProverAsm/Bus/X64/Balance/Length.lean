module

public import ProverAsm.Bus.X64.Balance.CutRows
public import ProverAsm.Model.Bus.Length
import ProverAsm.Bus.X64.Balance.Bounded
import ProverAsm.Bus.X64.LayoutOf.Bounds
import ProverAsm.Heavy

/-!
# How long the proof is at the cuts of `leaf::prove_balance`

The cuts name the specification's run up to there (`busAt`, `sidesAt`, `shareAt`), so they know how many bytes it sent:

- `busAt_length`, `shareAt_length`: the exact numbers; `sidesAt_length`: at most those of the whole decomposition;
- `AtEntry.short`: with the old proof's, fewer than `2 ^ 33`.

The runs give the sizes of the draws and of the point too (`sends_share`, `AtEntry.point_length`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Model.Bus.Leaves (total)
open ProverAsm.Bus.X64.Balance.Decompose
open LeanVM LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-! ## The layout -/

theorem push_logs (L : Layout) : (sidesOf L).1.map (·.kappa) = sideLogs [0, L.logMemory, L.logBytecode] L.push := by
  simp [sidesOf, sideLogs, frameworkPush, bytecodeBlock, Block.full, tableBlock, Function.comp_def]

theorem pull_logs (L : Layout) : (sidesOf L).2.1.map (·.kappa) = sideLogs [0, L.logMemory, L.logBytecode] L.pull := by
  simp [sidesOf, sideLogs, frameworkPull, bytecodeBlock, Block.full, tableBlock, Function.comp_def]

theorem count_logs (L : Layout) : (sidesOf L).2.2.map (·.kappa) = sideLogs [] L.count := by
  simp [sidesOf, sideLogs, tableBlock, Function.comp_def]

/-- The push side's layout has the trees' depth. -/
theorem push_mu (a : BalanceArgs) : (sideLay a 0).mu = busDepth a.L := by
  show (stackOffsets ((sidesOf a.L).1.map (·.kappa))).2 = _
  rw [push_logs]
  rfl

section
variable [Kraken.Labels] {c : Call}

/-- **The trees have `2 ^ busDepth` leaves**, at any weights. -/
theorem AtEntry.leaves (hE : AtEntry c) (w : List E) (beta : E) : ∀ i, (sideLeaves c.a.L c.a.colsA w beta i).size = 2 ^ busDepth c.a.L := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := hE.call.inputs.bounded
  have e0 : (stackOffsets ((sidesOf c.a.L).1.map (·.kappa))).2 = busDepth c.a.L := push_mu c.a
  have e1 : (stackOffsets ((sidesOf c.a.L).2.1.map (·.kappa))).2 = busDepth c.a.L := h1.trans e0
  have e2 : (stackOffsets ((sidesOf c.a.L).2.2.map (·.kappa))).2 ≤ busDepth c.a.L := h2.trans e0.le
  refine size_sideLeaves _ _ _ _ ?_ ?_
  · rw [← pull_logs, ← e1]
    exact total_le _
  · rw [← count_logs]
    exact (total_le _).trans (Nat.pow_le_pow_right (by decide) e2)

/-- **The trees are not deep.** -/
theorem AtEntry.depth_le (hE : AtEntry c) : busDepth c.a.L ≤ 64 := by
  have h := (kappas_bounded hE.call.inputs.bounded _ List.mem_cons_self).2
  have e0 : (stackOffsets ((sidesOf c.a.L).1.map (·.kappa))).2 = busDepth c.a.L := push_mu c.a
  rw [← e0, stackOffsets_snd]
  refine ProverAsm.Bus.X64.LayoutOf.log2Ceil_le_of_le (Nat.le_of_lt ?_)
  rwa [total, List.map_map]

/-- The bytecode's log-size is no more. -/
theorem AtEntry.bytecode_le (_hE : AtEntry c) : c.a.L.logBytecode ≤ busDepth c.a.L := by
  have h := total_le (sideLogs [0, c.a.L.logMemory, c.a.L.logBytecode] c.a.L.push)
  have h1 : 2 ^ c.a.L.logBytecode ≤ total (sideLogs [0, c.a.L.logMemory, c.a.L.logBytecode] c.a.L.push) := by
    simp only [total, sideLogs, List.cons_append, List.map_cons, List.sum_cons]
    generalize 2 ^ c.a.L.logMemory = x
    generalize 2 ^ c.a.L.logBytecode = y
    omega
  exact (Nat.pow_le_pow_iff_right (by decide)).mp (h1.trans h)

/-- The trees are not single leaves. -/
theorem AtEntry.depth_pos (_hE : AtEntry c) : 0 < busDepth c.a.L := by
  have h := total_le (sideLogs [0, c.a.L.logMemory, c.a.L.logBytecode] c.a.L.push)
  have h1 : 2 ≤ total (sideLogs [0, c.a.L.logMemory, c.a.L.logBytecode] c.a.L.push) := by
    have := Nat.two_pow_pos c.a.L.logMemory
    simp only [total, sideLogs, List.cons_append, List.map_cons, List.sum_cons]
    generalize 2 ^ c.a.L.logMemory = x at *
    generalize 2 ^ c.a.L.logBytecode = y
    omega
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have h2 : total (sideLogs [0, c.a.L.logMemory, c.a.L.logBytecode] c.a.L.push) ≤ 2 ^ busDepth c.a.L := h
  rw [h0] at h2
  omega

/-! ## The numbers -/

variable {sp sp' : Sponge} {bytes : List UInt8}

/-- **The bus after `l` steps** has sent exactly these bytes. -/
theorem AtEntry.busAt_length (hE : AtEntry c) {l : Nat} (hl : l ≤ 3) {s : BusState} (h : transcriptRun (busAt c.a.L c.a.colsA l) sp = some (s, sp', bytes)) :
    bytes.length = 24 * busSends c.a.L l ∧ s.w.length = 2 ^ busBits ∧ (1 ≤ l → s.point.length = busDepth c.a.L) := sends_busAt hE.leaves l hl _ _ _ _ h

/-- **The share after `r` rounds**: the decomposition's scalars, the share, and two for each round. -/
theorem AtEntry.shareAt_length (hE : AtEntry c) {r : Nat} {x : BusState × Array E × Array E} (h : transcriptRun (shareAt c.a r) sp = some (x, sp', bytes)) :
    bytes.length = 24 * (busSends c.a.L 2 + (1 + 2 * r)) ∧ x.1.w.length = 2 ^ busBits ∧ x.1.point.length = busDepth c.a.L := by
  have hs : Sends (busSends c.a.L 2 + (1 + 2 * r)) (shareAt c.a r) fun x ↦ x.1.w.length = 2 ^ busBits ∧ x.1.point.length = busDepth c.a.L :=
    (sends_busAt hE.leaves 2 (by decide)).bind fun s hs ↦ (sends_sendE _).bind fun _ _ ↦ (sends_shareRounds r _).bind (m := 0) fun _ _ ↦ .ret ⟨hs.1, hs.2 (by decide)⟩
  exact hs _ _ _ _ h

/-- `p` has a run from each sponge. -/
private def Runs {α : Type} (p : Script α) : Prop := ∀ sp, (transcriptRun p sp).isSome

omit [Kraken.Labels] in
private theorem Runs.bind {α β : Type} {p : Script α} {f : α → Script β} (h : Runs p) (hf : ∀ x, Runs (f x)) : Runs (p.bind f) := fun sp ↦ by
  rw [transcriptRun_bind]
  obtain ⟨⟨x, sp1, b⟩, hx⟩ := Option.isSome_iff_exists.mp (h sp)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf x sp1)
  rw [hx, Option.bind_some, hy]
  rfl

omit [Kraken.Labels] in
private theorem runs_ret {α : Type} (x : α) : Runs (.ret x : Script α) := fun _ ↦ rfl

omit [Kraken.Labels] in
private theorem runs_jobs (cols : Array (Array K)) (zeta : List E) : ∀ (jobs : List (Nat × Nat)) (cs : List ColumnClaim), Runs (evalJobs cols zeta jobs cs)
  | [], _ => runs_ret _
  | (_, _) :: jobs, _ => Runs.bind (p := Script.sendE _) (fun _ ↦ rfl) fun _ ↦ runs_jobs cols zeta jobs _

omit [Kraken.Labels] in
/-- The sides from `l` on, after `l` of them. -/
private theorem sides_from (a : BalanceArgs) (r : List E × E × List E) (l : Nat) : ∀ m, ∃ f, (∀ x, Runs (f x)) ∧ sidesRun a r (l + m) = (sidesRun a r l).bind f
  | 0 => ⟨.ret, runs_ret, (ProverAsm.Script.bind_ret _).symm⟩
  | m + 1 => by
    obtain ⟨f, h1, h2⟩ := sides_from a r l m
    refine ⟨fun x ↦ (f x).bind fun st ↦ (sideProve a r (l + m) st.2).bind fun x ↦ .ret (st.1 ++ [x.1], x.2), fun x ↦ (h1 x).bind fun st ↦ ?_, ?_⟩
    · rw [sideProve_eq]
      exact ((runs_jobs _ _ _ _).bind fun _ ↦ runs_ret _).bind fun _ ↦ runs_ret _
    · rw [← Nat.add_assoc, sidesRun, h2, script_bind_assoc]

/-- **After `l` sides** at most the framework's five values are sent. -/
theorem AtEntry.sidesAt_length (hE : AtEntry c) {l : Nat} (hl : l ≤ 3) {x : BusState × List (Array BusForm) × List ColumnClaim} (h : transcriptRun (sidesAt c.a l) sp = some (x, sp', bytes)) :
    bytes.length ≤ 24 * busSends c.a.L 2 := by
  have e : ∃ g, (∀ x, Runs (g x)) ∧ sidesAt c.a 3 = (sidesAt c.a l).bind g := by
    choose f hf1 hf2 using fun r ↦ sides_from c.a r l (3 - l)
    refine ⟨fun y ↦ (f (y.1.w, y.1.beta, y.1.point) y.2).bind fun x ↦ .ret (y.1, x), fun y ↦ (hf1 _ _).bind fun _ ↦ runs_ret _, ?_⟩
    simp only [sidesAt, script_bind_assoc, script_ret_bind]
    refine bind_congr fun s ↦ ?_
    have h3 : sidesRun c.a (s.w, s.beta, s.point) 3 = sidesRun c.a (s.w, s.beta, s.point) (l + (3 - l)) := by rw [Nat.add_sub_cancel' hl]
    rw [h3, hf2, script_bind_assoc]
  obtain ⟨g, h1, h2⟩ := e
  obtain ⟨⟨y, sp2, b2⟩, hy⟩ := Option.isSome_iff_exists.mp (h1 x sp')
  have h3 : transcriptRun (sidesAt c.a 3) sp = some (y, sp2, bytes ++ b2) := by rw [h2, transcriptRun_bind, h, Option.bind_some, hy]; rfl
  rw [sidesAt_three] at h3
  obtain ⟨s, h4, -⟩ := run_ret h3
  have := (hE.busAt_length (by decide) h4).1
  rw [List.length_append] at this
  omega

/-- **The proof is short at every cut**: the old proof's bytes, fewer than `2 ^ 32`, and those that the bus sent. -/
theorem AtEntry.short (hE : AtEntry c) (h : bytes.length ≤ 24 * busSends c.a.L 3) : (c.a.ps.proof ++ bytes).length < 2 ^ 60 := by
  have h1 := hE.call.proof
  have h2 := hE.depth_le
  have h3 := walkSends_le (busDepth c.a.L) (busDepth c.a.L)
  have h4 : 4 * (busDepth c.a.L + 3) * busDepth c.a.L ≤ 4 * (64 + 3) * 64 := Nat.mul_le_mul (by omega) h2
  have h5 : busSends c.a.L 3 = 2 + walkSends (busDepth c.a.L) (busDepth c.a.L) + 5 + (1 + 2 * busBits + 1) := rfl
  have h6 : busBits = 4 := rfl
  rw [List.length_append]
  omega

/-- The same in the share, for its four rounds. -/
theorem AtEntry.short_share (hE : AtEntry c) {r : Nat} (hr : r ≤ 4) {x : BusState × Array E × Array E} (h : transcriptRun (shareAt c.a r) sp = some (x, sp', bytes)) :
    (c.a.ps.proof ++ bytes).length < 2 ^ 60 := hE.short (by
  have h5 : busSends c.a.L 3 = busSends c.a.L 2 + (1 + 2 * busBits + 1) := rfl
  have h6 : busBits = 4 := rfl
  rw [(hE.shareAt_length h).1]
  omega)

#guard_axioms AtEntry.busAt_length
#guard_axioms AtEntry.sidesAt_length
#guard_axioms AtEntry.short_share

end

end

end ProverAsm.Bus.X64.Balance.CutState
