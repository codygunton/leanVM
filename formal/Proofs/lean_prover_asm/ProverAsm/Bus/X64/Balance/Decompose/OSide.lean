module

public import ProverAsm.Bus.X64.Balance.Decompose.OBlock
public import ProverAsm.Bus.X64.Balance.Decompose.KNew
public import ProverAsm.Bus.X64.Balance.Decompose.KGrow
public import ProverAsm.Bus.X64.Balance.Decompose.KMatch
public import ProverAsm.Bus.X64.Balance.Decompose.KPoint
public import ProverAsm.Bus.X64.Balance.Decompose.KJobs
import ProverAsm.Bus.X64.Balance.LayoutsPre

/-!
# `decompose_prove`'s blocks loop, all of it

`blocks_walk`: from the sides loop's head at side `s` (`cO s`) over all the side's blocks, to the side's end when they leave no job (`cEnd s`), or to the first job (`cJb s`), or to a refused allocation: that of a
selector's bits' buffer, or a stop of a callee that grows (`grow_one` of the jobs, `accumulate_form`). `jobs_scan`, `claims_scan`, `claims0_scan` and `coord_step` are a framework block's coordinate, `frame_walk`
such a block, `own_walk` an owned one. The loops end as their indices are words.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverX64V3Clmul.Mle (EqEval.EqEvalPre EqEval.EqEvalPost)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)
open ProverAsm.Contract.Bus.BalanceCallees (pairGrowOneLabel)

@[expose] public section

/-- **`grow_one` of the jobs for the calls of a run from `s0`**, its stops `Stp`. -/
def PairGrowTo [Host] (s0 : MachineState) (Stp : MachineState → Prop) (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ σ h', CallTo s0 Stp (Kraken.label! pairGrowOneLabel) (fun m => GrowOnePreFor 16 rt Sr σ h' m ∧ ProverX64V3Clmul.Runtime.GrowFits 16 h') (GrowOnePostFor 16 8 rt Sr σ h')

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData} {s : Nat} {W : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
  {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData}

/-- An index below the claims' count is a word. -/
theorem claim_word (hP : PSide rt S σ0 m0 a o s W Q g d) {q : Nat} (hq : ∀ r cs L, Q r cs L g d → q < cs.length) : q < 2 ^ 64 := by
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, -, -, fs, cs, -, -, L, -, -, -, -, hc, -, -, h⟩ := hP
  have h1 := hq _ _ _ h
  have h2 := (g 36).isLt
  have h3 := hc.1
  omega

/-- What the cut's own facts give of no scalar. -/
theorem PSide.out (hP : PSide rt S σ0 m0 a o s W Q g d) {p : Prop} (hq : ∀ r cs L, Q r cs L g d → p) : p := by
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, -, -, fs, cs, -, -, L, -, -, -, -, -, -, -, h⟩ := hP
  exact hq _ _ _ h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData} {s0 : MachineState} {Stp : MachineState → Prop}

/-- At a cut with facts. -/
abbrev AtC (k : Nat) (S : Nat) (σ0 : RtState) (a : BalanceArgs) (m0 : MachineData) (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st (rtRel (widen a σ0).own)

/-- **The jobs' scan** from job `j`. -/
theorem jobs_scan (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgo : PairGrowTo s0 Stp rt Sr) {s b i : Nat} (hs : s < 3) :
    ∀ (e j : Nat), 2 ^ 64 - j < e → ∀ {st : MachineState}, Reaches s0 st → AtC k S σ0 a m0 (cJh s) (PJh rt S σ0 m0 a o s b i j) st →
      Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cKs s) (PKs rt S σ0 m0 a o s b i) st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  intro e
  induction e with
  | zero => intro j he; omega
  | succ e ih =>
    intro j he st hr ⟨g, hA⟩
    refine Eventually.bind (eventually_reaches (cJh_walk hp h hSr hgo hs hr hA)) fun st2 ⟨hx, hr2⟩ => ?_
    rcases hx with ⟨g2, hB⟩ | ⟨g2, hB⟩ | hx
    · exact (cN_walk hp h hS hs hB).mono fun _ h => .inl h
    · have hj : j < 2 ^ 64 := PSide.out hB.p fun r cs L hq => by
        have h1 := hq.2.2.1
        have h2 := (g2 83).isLt
        have h3 : (g2 83).toNat = (kJobs a r s cs b i).length := hq.1.1.1.2.2.2.2.2.2.2.2.1.1
        omega
      refine Eventually.bind (eventually_reaches (cJ_walk hp h hS hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx
      · exact ih (j + 1) (by omega) ((hr.trans hr2).trans hr3) hx
      · exact .done _ (.inl hx)
    · exact .done _ (.inr hx)

/-- **A claim's point compared** from its coordinate `t`. -/
theorem point_scan (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3) :
    ∀ (e t : Nat), (blkOf a s b).kappa - t < e → ∀ {st : MachineState}, AtC k S σ0 a m0 (cPt s) (PPt rt S σ0 m0 a o s b i q t) st →
      Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cQh s) (PQh rt S σ0 m0 a o s b i q) st ∨ AtC k S σ0 a m0 (cKs s) (PKs rt S σ0 m0 a o s b i) st) st := by
  intro e
  induction e with
  | zero => intro t he; omega
  | succ e ih =>
    intro t he st ⟨g, hA⟩
    have ht : t < (blkOf a s b).kappa := PSide.out hA.p fun r cs L hq => by
      obtain ⟨-, hq, -, -, -, -, -, -, ht, -⟩ := hq
      exact ht
    refine Eventually.bind (cPt_walk hp h hS hs hA) fun st2 hx => ?_
    rcases hx with hx | hx | hx
    · exact .done _ (.inl hx)
    · exact ih (t + 1) (by omega) hx
    · exact .done _ (.inr hx)

/-- **The claims' scan at `κ > 0`** from claim `q`. -/
theorem claims_scan (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgo : PairGrowTo s0 Stp rt Sr) {s b i : Nat} (hs : s < 3) :
    ∀ (e q : Nat), 2 ^ 64 - q < e → ∀ {st : MachineState}, Reaches s0 st → AtC k S σ0 a m0 (cQ s) (PQ rt S σ0 m0 a o s b i q) st →
      Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cKs s) (PKs rt S σ0 m0 a o s b i) st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  intro e
  induction e with
  | zero => intro j he; omega
  | succ e ih =>
    intro q he st hr ⟨g, hA⟩
    have hq : q < 2 ^ 64 := claim_word hA.p fun _ _ _ hq => hq.2.2.1
    have hQh : ∀ {st2 : MachineState}, Reaches s0 st2 → AtC k S σ0 a m0 (cQh s) (PQh rt S σ0 m0 a o s b i q) st2 →
        Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cKs s) (PKs rt S σ0 m0 a o s b i) st ∨ Stp st) st2 := fun hr2 ⟨g2, hB⟩ => by
      refine Eventually.bind (eventually_reaches (cQh_walk hp h hS hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx
      · exact jobs_scan hp h hSr hgo hs _ 0 (Nat.lt_succ_self _) (hr2.trans hr3) hx
      · exact ih (q + 1) (by omega) (hr2.trans hr3) hx
    refine Eventually.bind (eventually_reaches (cQ_walk hp h hS hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
    rcases hx with hx | hx
    · exact hQh (hr.trans hr2) hx
    · refine Eventually.bind (eventually_reaches (point_scan hp h hS hs _ 0 (Nat.lt_succ_self _) hx)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx
      · exact hQh ((hr.trans hr2).trans hr3) hx
      · exact .done _ (.inl hx)

/-- **The claims' scan at `κ = 0`** from claim `q`. -/
theorem claims0_scan (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgo : PairGrowTo s0 Stp rt Sr) {s b i : Nat} (hs : s < 3) :
    ∀ (e q : Nat), 2 ^ 64 - q < e → ∀ {st : MachineState}, Reaches s0 st → AtC k S σ0 a m0 (cQ0 s) (PQ0 rt S σ0 m0 a o s b i q) st →
      Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cKs s) (PKs rt S σ0 m0 a o s b i) st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  intro e
  induction e with
  | zero => intro j he; omega
  | succ e ih =>
    intro q he st hr ⟨g, hA⟩
    have hq : q < 2 ^ 64 := claim_word hA.p fun _ _ _ hq => hq.2.2.1
    refine Eventually.bind (eventually_reaches (cQ0_walk hp h hS hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
    rcases hx with ⟨g2, hB⟩ | hx
    · refine Eventually.bind (eventually_reaches (cQ0h_walk hp h hS hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx
      · exact jobs_scan hp h hSr hgo hs _ 0 (Nat.lt_succ_self _) ((hr.trans hr2).trans hr3) hx
      · exact ih (q + 1) (by omega) ((hr.trans hr2).trans hr3) hx
    · exact .done _ (.inl hx)

/-- **A framework block's coordinate.** -/
theorem coord_step (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgo : PairGrowTo s0 Stp rt Sr) {s b i : Nat} (hs : s < 3) {st : MachineState} (hr : Reaches s0 st)
    (hA : AtC k S σ0 a m0 (cK s) (PK rt S σ0 m0 a o s b i) st) : Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cKs s) (PKs rt S σ0 m0 a o s b i) st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine Eventually.bind (eventually_reaches (cK_walk hp h hS hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
  rcases hx with hx | ⟨g2, hB⟩
  · exact .done _ (.inl hx)
  refine Eventually.bind (eventually_reaches (cKv_walk hp h hS hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
  rcases hx with hx | hx | hx
  · exact jobs_scan hp h hSr hgo hs _ 0 (Nat.lt_succ_self _) ((hr.trans hr2).trans hr3) hx
  · exact claims_scan hp h hSr hgo hs _ 0 (Nat.lt_succ_self _) ((hr.trans hr2).trans hr3) hx
  · exact claims0_scan hp h hSr hgo hs _ 0 (Nat.lt_succ_self _) ((hr.trans hr2).trans hr3) hx

/-- **A framework block**, from its coordinate `i`. -/
theorem frame_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgo : PairGrowTo s0 Stp rt Sr) {s b : Nat} (hs : s < 3) :
    ∀ (e i : Nat), (blkOf a s b).coords.length - i < e → ∀ {st : MachineState}, Reaches s0 st → AtC k S σ0 a m0 (cK s) (PK rt S σ0 m0 a o s b i) st →
      Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cH s) (PH rt S σ0 m0 a o s b) st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  intro e
  induction e with
  | zero => intro j he; omega
  | succ e ih =>
    intro i he st hr hA
    have hi : i < (blkOf a s b).coords.length := by
      obtain ⟨g, hA⟩ := hA
      exact PSide.out hA.p fun _ _ _ hq => hq.2.2.1
    refine Eventually.bind (eventually_reaches (coord_step hp h hSr hgo hs hr hA)) fun st2 ⟨hx, hr2⟩ => ?_
    rcases hx with ⟨g2, hB⟩ | hx
    · refine Eventually.bind (eventually_reaches (cKs_walk hp h hS hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx
      · exact .done _ (.inl hx)
      · exact ih (i + 1) (by omega) ((hr.trans hr2).trans hr3) hx
    · exact .done _ (.inr hx)

/-- **The blocks loop** from block `b`. -/
theorem blocks_loop (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hSa : Sa + 80 + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) (hj : JumpOk S σ0 a m0) (hac : AccTo s0 Stp rt Sa) (hgo : PairGrowTo s0 Stp rt Sr) {s : Nat} (hs : s < 3) :
    ∀ (e b : Nat), (sideBlks a s).length - b < e → ∀ {st : MachineState}, Reaches s0 st → AtC k S σ0 a m0 (cBk s) (PBk rt S σ0 m0 a o s b) st →
      Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) st ∨ AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s 0) st ∨ AllocRef k 4916 s0 st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  intro e
  induction e with
  | zero => intro j he; omega
  | succ e ih =>
    intro b he st hr ⟨g, hA⟩
    have hb : b < (sideBlks a s).length := PSide.out hA.p fun _ _ _ hq => hq.1
    have hH : ∀ {st2 : MachineState}, Reaches s0 st2 → AtC k S σ0 a m0 (cH s) (PH rt S σ0 m0 a o s b) st2 → Eventually (step1 Host.exe)
        (fun st => AtC k S σ0 a m0 (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) st ∨ AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s 0) st ∨ AllocRef k 4916 s0 st ∨ Stp st) st2 := fun hr2 ⟨g2, hB⟩ => by
      refine Eventually.bind (eventually_reaches (cH_walk hp h hSr hfree hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx | hx
      · exact .done _ (.inl hx)
      · exact ih (b + 1) (by omega) (hr2.trans hr3) hx
      · exact .done _ (.inr (.inl hx))
    refine Eventually.bind (eventually_reaches (cBk_walk hp h hS hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
    rcases hx with hx | hx | ⟨g2, hB⟩
    · exact hH (hr.trans hr2) hx
    · refine Eventually.bind (eventually_reaches (frame_walk hp h hSr hgo hs _ 0 (Nat.lt_succ_self _) (hr.trans hr2) hx)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with hx | hx
      · exact hH ((hr.trans hr2).trans hr3) hx
      · exact .done _ (.inr (.inr (.inr hx)))
    · refine Eventually.bind (eventually_reaches (cOw_walk hp h hS hs hB)) fun st3 ⟨⟨g3, hC⟩, hr3⟩ => ?_
      refine Eventually.bind (eventually_reaches (own_walk hp h hSr hSa hral hfree heq hj hac hs ((hr.trans hr2).trans hr3) hC)) fun st4 ⟨hx, hr4⟩ => ?_
      rcases hx with hx | hx | hx
      · exact hH (((hr.trans hr2).trans hr3).trans hr4) hx
      · exact .done _ (.inr (.inr (.inl hx)))
      · exact .done _ (.inr (.inr (.inr hx)))

/-- **A side's blocks**, from the sides loop's head. -/
theorem blocks_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hSa : Sa + 80 + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) (hj : JumpOk S σ0 a m0) (hac : AccTo s0 Stp rt Sa) (hgo : PairGrowTo s0 Stp rt Sr) {s : Nat} (hs : s < 3)
    {st : MachineState} (hr : Reaches s0 st) (hA : AtC k S σ0 a m0 (cO s) (PDec rt S σ0 m0 a o s) st) :
    Eventually (step1 Host.exe) (fun st => AtC k S σ0 a m0 (cEnd s) (PDec rt S σ0 m0 a o (s + 1)) st ∨ AtC k S σ0 a m0 (cJb s) (PJb rt S σ0 m0 a o s 0) st ∨ AllocRef k 4916 s0 st ∨ Stp st) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨g, hA⟩ := hA
  refine Eventually.bind (eventually_reaches (cO_walk hp h hS hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
  rcases hx with hx | hx
  · exact .done _ (.inl hx)
  · exact blocks_loop hp h hSr hSa hral hfree heq hj hac hgo hs _ 0 (Nat.lt_succ_self _) (hr.trans hr2) hx

end

end

#guard_axioms blocks_walk

end ProverAsm.Bus.X64.Balance.Decompose
