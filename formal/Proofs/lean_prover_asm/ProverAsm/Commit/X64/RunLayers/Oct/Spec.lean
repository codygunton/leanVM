module

public import ProverAsm.Commit.X64.RunLayers.Oct.Calls
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage1
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage2
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage3
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage4
public import ProverAsm.Commit.X64.RunLayers.Oct.Loads
public import ProverAsm.Commit.X64.RunLayers.Oct.Stores
public import ProverAsm.Commit.X64.RunLayers.Oct.TailHead
public import ProverAsm.Commit.X64.RunLayers.Oct.TailStages
public import ProverAsm.Commit.X64.RunLayers.Oct.TailStores

/-!
# The radix-8 closure's contract

`oct_spec`: the closure `s0` of `run_layers` (`ProverX64V3Clmul.Ntt.RunLayersClosure2.code`) meets `OctSpec`, given
`twiddle`'s and `memcpy`'s contracts. `oct_run` is the same for any step relation that has the steps within the
closure's bytes. From the entry, `entry_step` to `c182_step` reach the loop's head `c302` or the return's block `c2940`
(`setup_run`); from `c302` the loop's cuts form a table (`Cfg.spec2R`) whose steps go down in the measure `μO` or end
the closure.

The table's cuts are `ON`'s, numbered by `ON.num` (`ON.ofNum` back): the group's head, the inner loop's cuts, the tail's
head `c367`, the group's end `c287`, and the tail's (`cWh s`, `cL s k`, the schedule's `cT s q`, `cO s big`, `cS s k`).
The measure: group `i`'s weight less the cut's position (`Oct/LoopKit`), the tail's positions `16n + 16` (`cWh`),
`16n + 17 + k` (`cL s k`), `16n + 33 + q` (`cT s q`), `16n + 44` (`cO`), `16n + 45 + k` (`cS s k`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- The table's cuts; `s`: the block has a source. -/
inductive ON where
  | g302
  | n492 (s : Bool)
  | n540 (s : Bool)
  | n569 (s : Bool)
  | n630 (s : Bool)
  | n695 (s : Bool)
  | n770 (s : Bool)
  | n776 (s : Bool)
  | n855 (s : Bool)
  | n900 (s : Bool)
  | n940 (s : Bool)
  | n977 (s : Bool)
  | n458 (s : Bool)
  | t367 (s : Bool)
  | e287 (s : Bool)
  | tWh (s : Bool)
  | tL (s : Bool) (k : Nat)
  | tT (s : Bool) (q : Nat)
  | tO (s big : Bool)
  | tS (s : Bool) (k : Nat)

namespace ON

/-- A cut from its tag, its source flag and its number. -/
def ofParts : Nat → Bool → Nat → ON
  | 1, s, _ => n492 s | 2, s, _ => n540 s | 3, s, _ => n569 s | 4, s, _ => n630 s | 5, s, _ => n695 s
  | 6, s, _ => n770 s | 7, s, _ => n776 s | 8, s, _ => n855 s | 9, s, _ => n900 s | 10, s, _ => n940 s
  | 11, s, _ => n977 s | 12, s, _ => n458 s | 13, s, _ => t367 s | 14, s, _ => e287 s | 15, s, _ => tWh s
  | 16, s, k => tL s k | 17, s, q => tT s q | 18, s, k => tO s (k == 1) | 19, s, k => tS s k | _, _, _ => g302

/-- A cut's number in the table: its tag, `32` times its source flag, `64` times its number. -/
def num : ON → Nat
  | g302 => 0 | n492 s => 1 + 32 * s.toNat | n540 s => 2 + 32 * s.toNat | n569 s => 3 + 32 * s.toNat
  | n630 s => 4 + 32 * s.toNat | n695 s => 5 + 32 * s.toNat | n770 s => 6 + 32 * s.toNat
  | n776 s => 7 + 32 * s.toNat | n855 s => 8 + 32 * s.toNat | n900 s => 9 + 32 * s.toNat
  | n940 s => 10 + 32 * s.toNat | n977 s => 11 + 32 * s.toNat | n458 s => 12 + 32 * s.toNat
  | t367 s => 13 + 32 * s.toNat | e287 s => 14 + 32 * s.toNat | tWh s => 15 + 32 * s.toNat
  | tL s k => 16 + 32 * s.toNat + 64 * k | tT s q => 17 + 32 * s.toNat + 64 * q
  | tO s big => 18 + 32 * s.toNat + 64 * big.toNat | tS s k => 19 + 32 * s.toNat + 64 * k

/-- The cut numbered `n`. -/
def ofNum (n : Nat) : ON := ofParts (n % 32) (n / 32 % 2 == 1) (n / 64)

theorem ofNum_parts {t : Nat} (ht : t < 32) (s : Bool) (k : Nat) :
    ofNum (t + 32 * s.toNat + 64 * k) = ofParts t s k := by
  have hs : s.toNat < 2 := by cases s <;> decide
  have h1 : (t + 32 * s.toNat + 64 * k) % 32 = t := by omega
  have h2 : ((t + 32 * s.toNat + 64 * k) / 32 % 2 == 1) = s := by
    rw [show (t + 32 * s.toNat + 64 * k) / 32 % 2 = s.toNat by omega]
    cases s <;> rfl
  have h3 : (t + 32 * s.toNat + 64 * k) / 64 = k := by omega
  unfold ofNum
  rw [h1, h2, h3]

theorem ofNum_num (X : ON) : ofNum (num X) = X := by
  cases X with
  | g302 => rfl
  | tL s k => exact ofNum_parts (t := 16) (by decide) s k
  | tT s q => exact ofNum_parts (t := 17) (by decide) s q
  | tO s big =>
    rw [num, ofNum_parts (t := 18) (by decide)]
    cases big <;> rfl
  | tS s k => exact ofNum_parts (t := 19) (by decide) s k
  | n492 s => exact ofNum_parts (t := 1) (by decide) s 0
  | n540 s => exact ofNum_parts (t := 2) (by decide) s 0
  | n569 s => exact ofNum_parts (t := 3) (by decide) s 0
  | n630 s => exact ofNum_parts (t := 4) (by decide) s 0
  | n695 s => exact ofNum_parts (t := 5) (by decide) s 0
  | n770 s => exact ofNum_parts (t := 6) (by decide) s 0
  | n776 s => exact ofNum_parts (t := 7) (by decide) s 0
  | n855 s => exact ofNum_parts (t := 8) (by decide) s 0
  | n900 s => exact ofNum_parts (t := 9) (by decide) s 0
  | n940 s => exact ofNum_parts (t := 10) (by decide) s 0
  | n977 s => exact ofNum_parts (t := 11) (by decide) s 0
  | n458 s => exact ofNum_parts (t := 12) (by decide) s 0
  | t367 s => exact ofNum_parts (t := 13) (by decide) s 0
  | e287 s => exact ofNum_parts (t := 14) (by decide) s 0
  | tWh s => exact ofNum_parts (t := 15) (by decide) s 0

end ON

open ON

/-- The table's cuts. -/
def nodeO : ON → Cut2
  | g302 => c302 | n492 s => c492 s | n540 s => if s then c515 else c540 | n569 s => c569 s | n630 s => c630 s
  | n695 s => c695 s | n770 s => c770 s | n776 s => c776 s | n855 s => c855 s | n900 s => c900 s
  | n940 s => c940 s | n977 s => c977 s | n458 s => c458 s | t367 s => c367 s | e287 s => c287 s | tWh s => cWh s
  | tL s k => cL s k | tT s q => cT s q | tO s big => cO s big | tS s k => cS s k

/-- The table's measure. -/
def μO (a : OctArgs) : ON → (Nat → BitVec 64) → Nat
  | g302, g => μ a g 0 | n492 _, g => μLane 1 a g | n540 _, g => μLane 2 a g | n569 _, g => μLane 3 a g
  | n630 _, g => μLane 4 a g | n695 _, g => μLane 5 a g | n770 _, g => μLane 5 a g | n776 _, g => μLane 6 a g
  | n855 _, g => μLane 7 a g | n900 _, g => μLane 8 a g | n940 _, g => μLane 9 a g | n977 _, g => μLane 10 a g
  | n458 _, g => μLane 11 a g | t367 _, g => μLane 15 a g | e287 _, g => μ a g (Wo a - 2) | tWh _, g => μT 16 a g
  | tL _ k, g => μT (17 + k) a g | tT _ q, g => μT (33 + q) a g | tO _ _, g => μT 44 a g
  | tS _ k, g => μT (45 + k) a g

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The table's facts; the tail's numbered cuts only up to their last. -/
def factO (S : Nat) (a : OctArgs) (m0 : MachineData) : ON → (Nat → BitVec 64) → MachineData → Prop
  | g302 => P302 S a m0 | n492 s => P492 S a m0 s | n540 s => P540 S a m0 s | n569 s => PSt y569 f569 [] S a m0 s
  | n630 s => PSt y630 f630 [] S a m0 s | n695 s => PSt y695 f695 [] S a m0 s
  | n770 s => PSt y770 f770 [1] S a m0 s | n776 s => PSt y776 f776 [] S a m0 s
  | n855 s => PSt y855 f855 [] S a m0 s | n900 s => PSt y900 f900 [] S a m0 s
  | n940 s => PSt y940 f940 [] S a m0 s | n977 s => PSt y977 f977 [] S a m0 s
  | n458 s => PSt y458 f458 [] S a m0 s | t367 s => P367 S a m0 s | e287 s => P287 S a m0 s | tWh s => PWh S a m0 s
  | tL s k => fun g d => k < 16 ∧ PL S a m0 s k g d | tT s q => fun g d => q < 11 ∧ PT q S a m0 s g d
  | tO s big => PO S a m0 s big | tS s k => fun g d => k < 16 ∧ POut S a m0 s k g d

/-- A cut's facts replaced by others that hold. -/
theorem At2.withP {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz Out H B P g st) (hP : P' g st.data) :
    At2 k m0 fsz Out H B P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP⟩

/-- What a step of the table reaches: the closure's end, or a cut of smaller measure. -/
def Next (k S : Nat) (a : OctArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ ∃ X g', At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g' st ∧
    μO a X g' < M

/-- On to a cut of smaller measure. -/
theorem Next.go {M : Nat} {st : MachineState} (X : ON) {g' : Nat → BitVec 64}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g' st) (hlt : μO a X g' < M) :
    Next k S a m0 M st :=
  .inr ⟨X, g', hA, hlt⟩

omit [Host] in
/-- The next `memcpy` cut's number: on, at most `16`. -/
theorem nxtL_le {kk : Nat} (hk : kk < 16) : nxtL kk ≤ 16 ∧ kk < nxtL kk := by
  unfold nxtL
  split <;> omega

/-- The stores' ends: the next `memcpy`, or the group's end. -/
theorem AfterS.next {s : Bool} {k' p : Nat} {g : Nat → BitVec 64} {st : MachineState} (hk : k' ≤ 16)
    (hp : p < 45 + k') (h' : AfterS k S a m0 s k' g st) : Next k S a m0 (μT p a g) st :=
  match h' with
  | .inl ⟨hk16, _, hA', e57⟩ => Next.go (tS s k') (At2.withP hA' ⟨hk16, hA'.p⟩) (μT_same e57 hp (by omega))
  | .inr ⟨_, hA', e57⟩ => Next.go (e287 s) hA' (μ_same e57 (by unfold Wo; omega) (by unfold Wo; omega))

/-- The loads' ends: the next `memcpy`, or the schedule. -/
theorem AfterL.next {s : Bool} {k' p : Nat} {g : Nat → BitVec 64} {st : MachineState} (hk : k' ≤ 16)
    (hp : p < 17 + k') (hp33 : p < 33) (h' : AfterL k S a m0 s k' g st) : Next k S a m0 (μT p a g) st :=
  match h' with
  | .inl ⟨hk16, _, hA', e57⟩ => Next.go (tL s k') (At2.withP hA' ⟨hk16, hA'.p⟩) (μT_same e57 hp (by omega))
  | .inr ⟨q, hq, _, hA', e57⟩ =>
    Next.go (tT s q) (At2.withP hA' ⟨hq, hA'.p⟩) (μT_same e57 (by omega) (by omega))

/-- **A step of the table**: from cut `X`, the closure's end or a cut of smaller measure. -/
theorem table_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm)
    (hSm : Sm + 1600 ≤ S) (h : OctPre S a m0) (X : ON) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g st) :
    Eventually tr (Next k S a m0 (μO a X g)) st := by
  have hS : 1600 ≤ S := by omega
  match X, hA with
  | g302, hA =>
    exact (c302_step C hp h hS hA).monoR fun _ h' => match h' with
      | .inl hf => .inl hf
      | .inr (.inl ⟨s, _, hA', hlt⟩) => Next.go (n492 s) hA' hlt
      | .inr (.inr ⟨s, _, hA', hlt⟩) => Next.go (t367 s) hA' hlt
  | n492 s, hA =>
    exact (c492_step C hp h hS hA).monoR fun _ h' => match h' with
      | .inl hf => .inl hf
      | .inr (.inl ⟨_, hA', hlt⟩) => Next.go (n540 false) hA' hlt
      | .inr (.inr ⟨_, hA', hlt⟩) => Next.go (n540 true) hA' hlt
  | n540 true, hA => exact (c515_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n569 true) hA' hlt
  | n540 false, hA => exact (c540_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n569 false) hA' hlt
  | n569 s, hA =>
    exact (c569_step C hp h hS hA).monoR fun _ h' => match h' with
      | .inl (.inl ⟨_, hA', hlt⟩) => Next.go (n695 s) hA' hlt
      | .inl (.inr ⟨_, hA', hlt⟩) => Next.go (n770 s) hA' hlt
      | .inr ⟨_, hA', hlt⟩ => Next.go (n630 s) hA' hlt
  | n630 s, hA =>
    exact (c630_step C hp h hS hA).monoR fun _ h' => match h' with
      | .inl ⟨_, hA', hlt⟩ => Next.go (n695 s) hA' hlt
      | .inr ⟨_, hA', hlt⟩ => Next.go (n770 s) hA' hlt
  | n695 s, hA => exact (c695_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n776 s) hA' hlt
  | n770 s, hA => exact (c770_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n776 s) hA' hlt
  | n776 s, hA => exact (c776_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n855 s) hA' hlt
  | n855 s, hA => exact (c855_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n900 s) hA' hlt
  | n900 s, hA => exact (c900_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n940 s) hA' hlt
  | n940 s, hA => exact (c940_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n977 s) hA' hlt
  | n977 s, hA => exact (c977_step C hp h hS hA).monoR fun _ ⟨_, hA', hlt⟩ => Next.go (n458 s) hA' hlt
  | n458 s, hA =>
    exact (c458_step C hp h hS hA).monoR fun _ h' => match h' with
      | .inl ⟨_, hA', hlt⟩ => Next.go (n492 s) hA' hlt
      | .inr ⟨_, hA', hlt⟩ => Next.go (t367 s) hA' hlt
  | t367 s, hA =>
    exact (c367_step C hp hmc hSm h hS hA).monoR fun _ h' => match h' with
      | .inl ⟨_, hA', hlt⟩ => Next.go (e287 s) hA' hlt
      | .inr (.inl ⟨_, hA', hlt⟩) => Next.go (tWh s) hA' hlt
      | .inr (.inr ⟨_, hA', hlt⟩) => Next.go (tL s 0) (At2.withP hA' ⟨by decide, hA'.p⟩) hlt
  | e287 s, hA =>
    exact (c287_step C hp h hS hA).bindR fun _ h' => match h' with
      | .inl ⟨_, hA', hlt⟩ => .done _ (Next.go g302 hA' hlt)
      | .inr ⟨_, hA'⟩ => (c2940_step C h hS hp hA').monoR fun _ hf => .inl hf
  | tWh s, hA =>
    exact (cWh_walk C hp hmc hSm h hS hA).monoR fun _ h' => h'.next (by decide) (by decide) (by decide)
  | tL s kk, hA =>
    obtain ⟨hk16, hn⟩ := nxtL_le hA.p.1
    exact (cL_walk C hp hmc hSm h hS hA.p.1 (At2.withP hA hA.p.2)).monoR fun _ h' =>
      h'.next hk16 (by omega) (by have := hA.p.1; omega)
  | tT s q, hA =>
    have hq := hA.p.1
    by_cases h10 : q = 10
    · subst h10
      exact (cT10_step C hp h hS (At2.withP hA hA.p.2)).monoR fun _ ⟨big, _, hA', e57⟩ =>
        Next.go (tO s big) hA' (μT_same e57 (by decide) (by decide))
    · exact (cT_step C hp h hS (by omega) (At2.withP hA hA.p.2)).monoR fun _ ⟨q', hq', _, hA', e57⟩ =>
        Next.go (tT s q') (At2.withP hA' ⟨hq'.2, hA'.p⟩) (μT_same e57 (by omega) (by omega))
  | tO s big, hA =>
    exact (cO_walk C hp hmc hSm h hS hA).monoR fun _ h' =>
      h'.next (by cases big <;> decide) (by cases big <;> decide)
  | tS s kk, hA =>
    obtain ⟨hk16, hn⟩ := nxtL_le hA.p.1
    exact (cS_walk C hp hmc hSm h hS hA.p.1 (At2.withP hA hA.p.2)).monoR fun _ h' => h'.next hk16 (by omega)

/-- **The closure up to its loop**: from the entry to the loop's head, the return's block or a stop entry. -/
theorem setup_run (C : OConf tr Rd Wr S a m0) (hev : ∀ q, InRange (evP a m0) (8 * (nttEvals a.N).length) q → Rd q)
    (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k) (htw : TwR tr S m0 a.blk (8 * a.be) a.self a.N)
    (h : OctPre S a m0) (hS : 1600 ≤ S) : Eventually tr (AfterSu k S a m0) ⟨m0, Host.addrOf k⟩ := by
  have from182 : ∀ {st : MachineState}, (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c182 (PS S a m0) g st) →
      Eventually tr (AfterSu k S a m0) st := fun ⟨_, hA⟩ =>
    (c182_step C hp h hS hA).monoR fun _ h' => to_loop h hS h'
  have from136 : ∀ {st : MachineState}, After136 k S a m0 st → Eventually tr (AfterSu k S a m0) st := fun h' =>
    match h' with
    | .inl hs => .done _ (.inl (.inr hs))
    | .inr (.inl ⟨_, hA⟩) => (c162_step C hp h hS hA).bindR fun _ ⟨_, hA'⟩ =>
      (c163_step C hp h hS hA').bindR fun _ h' => from182 h'
    | .inr (.inr ⟨_, hA⟩) => (c181_step C hp h hS hA).bindR fun _ h' => from182 h'
  refine (entry_step C hp h hS).bindR fun _ ⟨_, h10⟩ => (c10_step C hp h hS h10).bindR
    fun _ ⟨_, h11⟩ => (c11_step C hp htw h hS h11).bindR fun _ h' => ?_
  rcases h' with ⟨_, h66⟩ | hs
  · refine (c66_step C hp htw h hS h66).bindR fun _ ⟨_, h71⟩ => (c71_step C hp htw h hS h71).bindR
      fun _ ⟨_, h78⟩ => (c78_step C hp h hS h78).bindR fun _ h' => ?_
    rcases h' with ⟨_, h98⟩ | hs
    · refine (c98_step C hev hp h hS h98).bindR fun _ h' => ?_
      rcases h' with hs | ⟨_, h135⟩ | ⟨_, h167⟩
      · exact .done _ (.inl (.inr hs))
      · exact (c135_step C hp h hS h135).bindR fun _ ⟨_, h136⟩ =>
          (c136_step C hp h hS h136).bindR fun _ h' => from136 h'
      · exact (c167_step C hp h hS h167).bindR fun _ ⟨_, h168⟩ =>
          (c168_step C hp h hS h168).bindR fun _ h' => from136 h'
    · exact .done _ (.inl (.inr hs))
  · exact .done _ (.inl (.inr hs))

end

/-- **The radix-8 closure from its first label**, under any step relation `tr` that has the steps within the bytes that
the closure uses (`Conf`, and the table of `standard(N)`'s evaluations), given `twiddle`'s and `memcpy`'s contracts for
`tr` and 1600 bytes of stack more than `memcpy` needs: it returns with `OctPost`, or it is at a stop entry. -/
theorem oct_run [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {k S Sm : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k) {oct : Label}
    (hl : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[0]? = some (.label oct)) {a : OctArgs} {m0 : MachineData}
    (C : OConf tr Rd Wr S a m0) (hev : ∀ q, InRange (evP a m0) (8 * (nttEvals a.N).length) q → Rd q)
    (htw : TwR tr S m0 a.blk (8 * a.be) a.self a.N) (hmc : McR tr Rd Wr Sm)
    (hSm : Sm + 1600 ≤ S) (h : OctPre S a m0) :
    Eventually tr (Fin S a m0) ⟨m0, Kraken.Labels.label! oct⟩ := by
  have hS : 1600 ≤ S := by omega
  rw [hp.label hl, Nat.add_zero]
  refine (setup_run C hev hp htw h hS).bindR fun _ hsu => ?_
  rcases hsu with hf | ⟨g, h302⟩ | ⟨g, h2940⟩
  · exact .done _ hf
  · refine Cfg.spec2R (fun n => nodeO (ofNum n)) (fun _ => HB a) (fun n => factO S a m0 (ofNum n))
      (fun n g _ => μO a (ofNum n) g) (Q := Fin S a m0) (fun j g st hA => ?_) (j := 0) h302
    refine (table_step C hp hmc hSm h (ofNum j) g st hA).monoR fun st' h' => ?_
    rcases h' with hf | ⟨X, g', hA', hlt⟩
    · exact .inl hf
    · refine .inr ⟨num X, g', ?_, ?_⟩
      · simpa only [ofNum_num] using hA'
      · simpa only [ofNum_num] using hlt
  · exact (c2940_step C h hS hp h2940).monoR fun _ hf => hf

/-- **The radix-8 closure's contract**, at the code's first label, given `twiddle`'s and `memcpy`'s contracts and 1600
bytes of stack more than `memcpy` needs. -/
theorem oct_spec [Host] {k S Sm : Nat} (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k)
    {oct : Label}
    (hl : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[0]? = some (.label oct)) (htw : TwiddleSpecT)
    (hmc : MemcpySpecDf Sm) (hSm : Sm + 1600 ≤ S) : OctSpec oct S :=
  fun _ _ h => oct_run hp hl .all (fun _ _ => trivial) (twR_all htw) (mcR_all hmc) hSm h

#guard_axioms oct_run
#guard_axioms oct_spec

end

end ProverAsm.Commit.X64.RunLayers.Oct
