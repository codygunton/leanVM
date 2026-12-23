module

public import ProverAsm.Bus.X64.Fams.Msg.BlockEnd
public import ProverAsm.Bus.X64.Fams.Msg.Search
public import ProverAsm.Bus.X64.Fams.Loop
public import ProverAsm.Bus.X64.Fams.F

/-!
# `fold_and_message_scalar`'s task: the message part's loops

As `round_message_scalar`'s (`Rms.Spec`), each loop by a measure (`NativeRustcX64.Sym.loop`), the
pairs' scalars `famsV`:

- `pairs_loop`: a block's pairs, by the pairs left in the block;
- `runs_loop`: the runs' head and the peeked run, by the runs left (a run's head before its peek);
- `blocks_loop`: the blocks' head, by the task's pairs left; a block (`block_step`) moves past the
  block, or through the runs' loop to a later block, or to the final store.

`msg_part`: from the second search (`ms`, its loop `search2`) through the runs' and the blocks' loops
to the final store with the message `rmsWindow 16 pairs identityPairs eq famsV index`, or a panic.
`to_store`: the task from its entry, through the first search (by its size) and the fold
(`fold_step`), to the final store.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The pairs' loop of the block from `p0`, the run's end `G`, at `n` pairs left. -/
def PairsI4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (p0 : Nat) (G : BitVec 64) (n : Nat) (st : MachineState) : Prop :=
  ∃ g p, AtM pairs rows identity values r identityPairs eq dst index S k m0 h994
      (QH4 pairs identityPairs eq (famsV values r identity pairs rows index) index m0 p0 p) g st ∧ g 42 = G ∧
    n = eq.blockEnd G.toNat p0 - p

/-- **A block's pairs**: from the pairs' loop's head, the block's end (or a panic). -/
theorem pairs_loop (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {p0 : Nat} {G : BitVec 64} :
    ∀ {n : Nat} {st : MachineState}, PairsI4 pairs rows identity values r identityPairs eq dst index S k m0 p0 G n st →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 e1034
          (QE4 pairs identityPairs eq (famsV values r identity pairs rows index) index m0 p0) g st ∧ g 42 = G) st := by
  refine loop _ ?_
  rintro _ _ ⟨g, p, hA, h42, hn⟩
  have hK := hA.p.2.2.2.1
  have hlt : p < eq.blockEnd G.toNat p0 := by
    have := hK.lt
    rwa [hK.w.bend, h42] at this
  refine (h994_step hp hpre hS _ hA).bind fun _ h1 => ?_
  rcases h1 with hs | ⟨g1, hA1, e1⟩
  · exact .done _ (.inl (.inl hs))
  refine (k1004_step hp hpre hS hA1).bind fun st2 ⟨g2, h2, e2⟩ => ?_
  have hb : Eventually (step1 Host.exe) (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index
      S k m0 c759 (QB4 pairs rows identity values r identityPairs eq index m0 p0 p none Fc759) g' st' ∧
      g' 42 = g2 42) st2 := by
    rcases h2 with h | h
    · exact body_s hp hpre hS h
    · exact body_o hp hpre hS h
  refine hb.bind fun _ ⟨g3, hA3, e3⟩ => ?_
  refine (c759_step hp hpre hS hA3).mono fun _ ⟨g4, h4⟩ => ?_
  rcases h4 with ⟨hA4, e4⟩ | ⟨hA4, e4, -⟩
  · exact .inr ⟨_, by omega, g4, p + 1, hA4, by rw [e4, e3, e2, e1, h42], rfl⟩
  · exact .inl (.inr ⟨g4, hA4, by rw [e4, e3, e2, e1, h42]⟩)

/-- **A block**: from the blocks' head, past the block (or a panic). -/
theorem block_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq (famsV values r identity pairs rows index) index m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ BNext4 pairs rows identity values r identityPairs eq dst
      index S k m0 (famsV values r identity pairs rows index) (g 54).toNat g st') st := by
  refine (k459_step hp hpre hS _ hA).bind fun _ ⟨g1, hA1, e1⟩ => ?_
  refine (pairs_loop hp hpre hS ⟨g1, _, hA1, rfl, rfl⟩).bind fun _ h2 => ?_
  rcases h2 with hs | ⟨g2, hA2, e2⟩
  · exact .done _ (.inl hs)
  refine (e1034_step hp hpre hS _ hA2).bind fun _ h3 => ?_
  rcases h3 with hs | ⟨g3, j', T, Sr, hA3, e3⟩
  · exact .done _ (.inl hs)
  refine (x1121_step hp hpre hS hA3).bind fun _ ⟨g4, hA4, e4⟩ => ?_
  refine (c1153_step hp hpre hS hA4).bind fun _ ⟨g5, hA5, e5⟩ => ?_
  refine (c1194_step hp hpre hS hA5).mono fun _ ⟨g6, h6⟩ => .inr ⟨g6, ?_⟩
  rcases h6 with ⟨hA6, hlt, e6⟩ | h | h
  · exact .inl ⟨hA6, hlt, by rw [e6, e5, e4, e3, e2, e1]⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Where the runs' loop from the position `pos0` goes: a block's head at or past it, or the final
store. -/
def RunsOut4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (V : Array E) (pos0 : Nat) (st : MachineState) : Prop :=
  ∃ g, (AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq V index m0) g st ∧ pos0 ≤ (g 54).toNat) ∨
    AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
      (QE (rmsWindow 16 pairs identityPairs eq V index) m0) g st

/-- The runs' loop past `pos0` at run `j`: its head, or the peeked run after it (`n`). -/
def RunsI4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (V : Array E) (pos0 n : Nat) (st : MachineState) : Prop :=
  ∃ g j,
    (AtM pairs rows identity values r identityPairs eq dst index S k m0 r427
        (fun g d => QR4 pairs identityPairs eq V index m0 j g d) g st ∧ pos0 ≤ (g 102).toNat ∧
      n = 2 * (identityPairs.length - j) + 2) ∨
    (AtM pairs rows identity values r identityPairs eq dst index S k m0 q440
        (Q440 pairs identityPairs eq V index m0 j) g st ∧ pos0 ≤ (g 102).toNat ∧
      n = 2 * (identityPairs.length - j) + 1)

/-- **The runs' loop**: the runs' head and the peeked run, to a block's head or the final store. -/
theorem runs_loop (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {V : Array E} {pos0 : Nat} :
    ∀ {n : Nat} {st : MachineState}, RunsI4 pairs rows identity values r identityPairs eq dst index S k m0 V pos0 n st →
      Eventually (step1 Host.exe)
        (RunsOut4 pairs rows identity values r identityPairs eq dst index S k m0 V pos0) st := by
  refine loop _ ?_
  rintro _ _ ⟨_, j, h⟩
  rcases h with ⟨hA, hp0, hn⟩ | ⟨hA, hp0, hn⟩
  · refine (r427_step hp hpre hS V hA).mono fun _ ⟨g', h'⟩ => ?_
    rcases h' with ⟨hA', e'⟩ | ⟨hA', e'⟩
    · exact .inl ⟨g', .inl ⟨hA', by omega⟩⟩
    · exact .inr ⟨_, by omega, g', j, .inr ⟨hA', by omega, rfl⟩⟩
  · obtain ⟨-, -, -, -, -, -, T, hj, -⟩ := hA.p
    refine (q440_step hp hpre hS V hA).mono fun _ ⟨g', h'⟩ => ?_
    rcases h' with hF | ⟨hA', hle⟩ | ⟨hA', e'⟩
    · exact .inl ⟨g', .inr hF⟩
    · exact .inr ⟨_, by omega, g', j + 1, .inl ⟨hA', by omega, rfl⟩⟩
    · exact .inl ⟨g', .inl ⟨hA', by omega⟩⟩

/-- The blocks' head with `n` of the task's pairs left. -/
def BlocksI4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (n : Nat) (st : MachineState) : Prop :=
  ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq (famsV values r identity pairs rows index) index m0) g st ∧
    n = min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs - (g 54).toNat

/-- **The blocks' loop**: from a block's head, the final store (or a panic). -/
theorem blocks_loop (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) :
    ∀ {n : Nat} {st : MachineState}, BlocksI4 pairs rows identity values r identityPairs eq dst index S k m0 n st →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
          (QE (rmsWindow 16 pairs identityPairs eq (famsV values r identity pairs rows index) index) m0) g st) st := by
  refine loop _ ?_
  rintro _ _ ⟨g, hA, hn⟩
  have hlt : (g 54).toNat < min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs := by
    have := hA.p.2.2.2.pe; have := hA.p.2.2.2.eW; have := hA.p.2.1.1; omega
  refine (block_step hp hpre hS hA).bind fun _ h1 => ?_
  rcases h1 with hs | ⟨g1, ⟨hA1, hl1, -⟩ | ⟨j, hA1, hl1⟩ | hF⟩
  · exact .done _ (.inl (.inl hs))
  · exact .done _ (.inr ⟨_, by omega, g1, hA1, rfl⟩)
  · refine (runs_loop hp hpre hS ⟨g1, j, .inl ⟨hA1, le_rfl, rfl⟩⟩).mono fun _ ⟨g2, h2⟩ => ?_
    rcases h2 with ⟨hA2, hle⟩ | hF
    · exact .inr ⟨_, by omega, g2, hA2, rfl⟩
    · exact .inl (.inr ⟨g2, hF⟩)
  · exact .done _ (.inl (.inr ⟨g1, hF⟩))

/-- **The message part**: from `ms` through the second search, the runs' and the blocks' loops, to the
final store with the message `rmsWindow 16 pairs identityPairs eq famsV index` (or a panic). -/
theorem msg_part (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) ms
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ MQ values r identity index g d) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
        (QE (rmsWindow 16 pairs identityPairs eq (famsV values r identity pairs rows index) index) m0) g st) st := by
  refine (search2 hp hpre hS hA).bind fun _ ⟨g1, hA1⟩ => ?_
  refine (e2_step hp hpre hS (famsV values r identity pairs rows index) hA1).bind fun st2 ⟨g2, h2⟩ => ?_
  rcases h2 with hF | ⟨j, hA2⟩
  · exact .done _ (.inr ⟨g2, hF⟩)
  refine (runs_loop hp hpre hS (pos0 := 0) ⟨g2, j, .inl ⟨hA2, Nat.zero_le _, rfl⟩⟩).bind fun st3 ⟨g3, h3⟩ => ?_
  rcases h3 with ⟨hA3, -⟩ | hF
  · exact blocks_loop hp hpre hS ⟨g3, hA3, rfl⟩
  · exact .done _ (.inr ⟨g3, hF⟩)

/-- **The task to its final store**: from the entry through the first search, the fold and the message
part (or a panic). -/
theorem to_store (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
        (QE (rmsWindow 16 pairs identityPairs eq (famsV values r identity pairs rows index) index) m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  let P1 := fun (n : Nat) (st : MachineState) => ∃ g, At2 k m0 48 (Out S m0)
    (Hw pairs rows identity values r identityPairs eq dst index m0) p1
    (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
      TQ pairs rows index m0 g ∧ SQ identity (runsP m0) g ∧ Q70 identity (32 * index) (runsP m0) g) g st ∧
    n = (g 37).toNat
  have search : ∀ {n : Nat} {st : MachineState}, P1 n st →
      Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out S m0)
        (Hw pairs rows identity values r identityPairs eq dst index m0) f1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity (runsP m0) g ∧ Q78 identity (32 * index) (runsP m0) g) g st) st := by
    refine loop P1 ?_
    rintro _ _ ⟨g, hA, rfl⟩
    refine (p1_step hp hpre hS hA).mono fun _ ⟨g', h⟩ => ?_
    rcases h with ⟨hA', hlt⟩ | hA'
    · exact .inr ⟨_, hlt, g', hA', rfl⟩
    · exact .inl ⟨g', hA'⟩
  have fold : ∀ {st : MachineState} {g : Nat → BitVec 64}, At2 k m0 48 (Out S m0)
      (Hw pairs rows identity values r identityPairs eq dst index m0) e1
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ SQ identity (runsP m0) g ∧ Q80 identity (32 * index) g) g st →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
          (QE (rmsWindow 16 pairs identityPairs eq (famsV values r identity pairs rows index) index) m0) g st) st :=
    fun hA => (fold_step hp hpre hS hA).bind fun _ h => by
      unfold FoldDone at h
      rcases h with hs | ⟨_, hM⟩
      · exact .done _ (.inl hs)
      · exact msg_part hp hpre hS hM
  refine (entry_step hp hpre hS).bind fun _ ⟨_, hA1⟩ => (f_step hp hpre hS hA1).bind fun _ ⟨g2, h2⟩ => ?_
  rcases h2 with hE | hF | hP
  · exact fold hE
  · exact (f1_step hp hpre hS hF).bind fun _ ⟨_, hE⟩ => fold hE
  · exact (search ⟨g2, hP, rfl⟩).bind fun _ ⟨_, hF⟩ => (f1_step hp hpre hS hF).bind fun _ ⟨_, hE⟩ => fold hE

end

end ProverAsm.Bus.X64.Fams
