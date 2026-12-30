module

public import ProverAsm.Bus.X64.Balance.SamplesCall
public import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Heavy

/-!
# `leaf::prove_balance`: the samples (437 to 776)

`samples_step`: from `c437`, after `w`'s `malloc`, the run is at `cB` after seventeen draws (`w`'s sixteen and `β`), or
at a stop. Each draw is a call of `duplex` (458, 478, ..., 758, 775). Its premises: `duplex`'s contract, the entry
(`BalanceEntry`) and the state at 437 (`P437`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Bus.Balance
open ProverAsm.Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)
open ProverAsm.Transcript.X64Tier (LimbsAt sampledN_ground sampledN_duplex getD_sampledN_succ getD_sampledN_last
  sampled_none limbsAt_of)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

local notation "rcAddr" => ProverAsm.Statement.TranscriptTier.rcAddr

set_option Elab.async false

@[expose] public section

/-- A block's test: RAX (ghost `j`) and itself, zero or not. -/
theorem nz_cond [Kraken.Labels] {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = false) : env.vars j ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, BitVec.and_self] at h
  simpa using h

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **After `malloc`** (437): `w`'s block null, or the samples' facts before any draw. -/
def P437 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)
    (Q : (Nat → BitVec 64) → Prop) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 79 = 0 ∨ PSm rt σ0 m0 a Q n 0 g d

/-- **The first sample** (437 to 459): `w`'s block null panics, else the first call of `duplex`, `w`'s region born. -/
theorem step437 (hp : Placed code k) (hD : DuplexSpec) (h : BalanceEntry rt S σ0 a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g st
    (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS 1) (PSm rt σ0 m0 a Q n 1) g' st' (rtRel σ0.own)) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) w437 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm w437_rsp (by decide) hpc).mono fun _ h => .inl h,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have h79 : g 79 ≠ 0 := nz_cond hc.1
  exact (sample_call hD h hS hDS hQ (o := 280) (.inl rfl) (A := c437) (B := cS 1) (rest := []) (List.append_nil
      rsS).symm
    (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl hA (hA.p.resolve_left h79) (by decide) hm hpc e437.1 e437.2.1 e437.2.2.1
    e437.2.2.2).mono fun _ h => .inr h

/-- **Sample `kk`'s step** (`1 ≤ kk ≤ 16`): from `cS kk`, the walk to the next call of `duplex`, then `B`. -/
theorem stepS (hp : Placed code k) (hD : DuplexSpec) (h : BalanceEntry rt S σ0 a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n kk o : Nat} (hk : 1 ≤ kk ∧ kk ≤ 16)
    (ho : o = 280 ∨ o = 1224) {B : Cut2} (hrsB : B.rs = rsW) (hbnB : B.born = [7, 8])
    (halB : B.aliases = [(.var 30, 7, 0), (.var 79, 8, 0)]) (hbdB : B.bounds = alignS) (hret : (cS kk).ret = B.i)
    {cs : List (SBool × Bool)} {Sy : SState}
    (hw : run code jumpTargets cuts (cS kk).i (cS kk).S =
      some [⟨cs, Sy, .call ProverAsm.Statement.TranscriptTier.duplexSym B.i⟩])
    (hok : callOk2 [] [] (resD o kk) (cS kk) B 9 Sy (limS kk) (climD o) [] = true)
    (hcov : ((cS kk).dirty ++ limS kk ++ climD o).all (covered [] (exOf [] (resD o kk)) (cS kk) B) = true)
    (hwr : writesWithin Sy (limS kk) = true) (hleaf : drawOk o Sy = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS kk) (PSm rt σ0 m0 a Q n kk) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PSm rt σ0 m0 a Q n (kk + 1)) g' st' (rtRel σ0.own)) st
          := by
  have hlim : ∀ q ∈ limS kk, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384) := fun q hq => by
    simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl, by dsimp only; omega⟩)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) hw ⟨?_, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ =>
    sample_call hD h hS hDS hQ ho (A := cS kk) (B := B) (rest := [(79, 384)]) rfl (.inl ⟨rfl, rfl⟩) rfl hrsB hbnB
      halB hbdB hA hA.p hlim hm hpc hok hcov hwr hleaf, trivial⟩
  show (Host.addrOf (k + (cS kk).ret)).toBitVec = (Host.addrOf (k + B.i)).toBitVec
  rw [hret]

/-- **Sample `kk`'s step** (`1 ≤ kk ≤ 15`): from `cS kk` to `cS (kk + 1)`. -/
theorem stepMid (hp : Placed code k) (hD : DuplexSpec) (h : BalanceEntry rt S σ0 a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n kk : Nat} (hk : 1 ≤ kk ∧ kk ≤ 15)
    {cs : List (SBool × Bool)} {Sy : SState}
    (hw : run code jumpTargets cuts (cS kk).i (cS kk).S =
      some [⟨cs, Sy, .call ProverAsm.Statement.TranscriptTier.duplexSym (cS (kk + 1)).i⟩])
    (he : callOk2 [] [] (resD 280 kk) (cS kk) (cS (kk + 1)) 9 Sy (limS kk) (climD 280) [] = true ∧
      ((cS kk).dirty ++ limS kk ++ climD 280).all (covered [] (exOf [] (resD 280 kk)) (cS kk) (cS (kk + 1))) = true ∧
      writesWithin Sy (limS kk) = true ∧ drawOk 280 Sy = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS kk) (PSm rt σ0 m0 a Q n kk) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS (kk + 1)) (PSm rt σ0 m0 a Q n (kk + 1)) g' st'
          (rtRel σ0.own)) st :=
  (stepS hp hD h hS hDS hQ ⟨hk.1, by omega⟩ (.inl rfl) rfl rfl rfl rfl
    (by show (if kk < 16 then 459 + 20 * kk else 776) = 439 + 20 * (kk + 1)
        simp only [show kk < 16 by omega, ↓reduceIte]; omega)
    hw he.1 he.2.1 he.2.2.1 he.2.2.2 hA).mono fun _ h => .inr h

/-- **The samples** (437 to 776): from `c437`, at `cB` after seventeen draws (`w`'s sixteen and `β`), or a stop. -/
theorem samples_step (hp : Placed code k) (hD : DuplexSpec) (h : BalanceEntry rt S σ0 a m0)
    (hS : fsz ≤ S) (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c437 (P437 rt σ0 m0 a Q n) g st
    (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g' st' (rtRel σ0.own)) st := by
  have step := fun {kk : Nat} (hk : 1 ≤ kk ∧ kk ≤ 15) {cs : List (SBool × Bool)} {Sy : SState} hw he
    {g : Nat → BitVec 64} {st : MachineState} hA =>
    stepMid (T := T) (pool := pool) (wp := wp) (sc := sc) hp hD h hS hDS hQ (n := n) (kk := kk) (cs := cs) (Sy := Sy)
        hk hw he (g := g) (st := st) hA
  refine Eventually.bind (step437 hp hD h hS hDS hQ hA)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨le_refl _, by decide⟩ wS1 eS1 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS2 eS2 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS3 eS3 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS4 eS4 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS5 eS5 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS6 eS6 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS7 eS7 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS8 eS8 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS9 eS9 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS10 eS10 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS11 eS11 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS12 eS12 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS13 eS13 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS14 eS14 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  refine Eventually.bind (step ⟨by decide, by decide⟩ wS15 eS15 hB)
    fun _ r => r.elim (fun hs => .done _ (.inl hs)) fun ⟨_, hB⟩ => ?_
  exact (stepS hp hD h hS hDS hQ ⟨by decide, le_refl _⟩ (.inr rfl) rfl rfl rfl rfl rfl wS16 eS16.1 eS16.2.1
    eS16.2.2.1 eS16.2.2.2 hB).mono fun _ r => .inr r

end

#guard_axioms samples_step

end

end ProverAsm.Bus.X64.Balance
