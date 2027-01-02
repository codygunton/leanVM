import ProverX64V3Clmul.Runtime.Witness.Joint.States.Table
import ProverAsm.Contract.Bus.Callees

/-!
# `table_sumcheck::message_small` with two threads

**`message_small_two`**: on `ColdLib.host2` with the model library `States.holeLib`, the placed code, the library's contracts and the precondition `MessageSmallPre` hold together at one state, in which the pool is ready with two
threads and the second one has not started. `message_small_two_runs` applies the contract `MessageSmallSpec` there.

The summand has one linear term and one group with one term, so its state has three vectors. The coefficients, the state's 24 scalars, the four weights, `half ≤ 4` and `at_one` are any (`In`). The `Vec`s' buffers, the state and the
weights are in live blocks that the model library gave out (`Heap.lean`); the `Form`, the result and the two argument words are not.

**What it does not show**: that a run comes to this state. The host is the model of `States/Table.lean`.
-/

namespace ProverAsm.Witness.MessageSmallTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Witness.BusEntry (hdr vecAt_of holdsAt_append length_w length_hdr HdrOk)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.FieldLanes
open ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

/-! ## The call's data -/

/-- The values: the constant, the two coefficients, the state, the weights, `half` and `at_one`. -/
structure In where
  const : E
  a : E
  b : E
  st : Nat → Nat → E
  q : Fin 4 → E
  half : Nat
  one : Bool
  le : half ≤ 4

/-- `constant + a · v₀ + v₁ · (b · v₀)`, on two columns. -/
def In.summand (I : In) : ProverAsm.Model.Table.Summand := ⟨I.const, [(0, I.a)], [(1, [(0, I.b)])], [0, 1]⟩

/-- The blocks of the linear terms, the groups, the group's terms, the columns in use, the state and the weights. -/
abbrev linA : BitVec 64 := 0x10000520#64
abbrev grpA : BitVec 64 := 0x10000550#64
abbrev ritA : BitVec 64 := 0x10000580#64
abbrev useA : BitVec 64 := 0x100005B0#64
abbrev stA : BitVec 64 := 0x10000600#64
abbrev eqA : BitVec 64 := 0x10000850#64

def sizesM : List Nat := [32, 32, 32, 64, 576, 96]

/-- **The call's heap blocks.** -/
def blocksM : List (BitVec 64 × Nat) := [(linA, 32), (grpA, 32), (ritA, 32), (useA, 64), (stA, 576), (eqA, 96)]

/-- Half a vector of the state: four lanes of the column `c` from the lane `o` on. -/
def In.lanes (I : In) (c o : Nat) : List UInt8 := regBytes (F192x4.load fun p ↦ I.st c (o + p.val)).regs

/-- What the call reads: the `Form`, its buffers, the state, the weights. -/
def In.ents (I : In) : List Ent := [
  (0x20002000#64, 96, hdr 1 linA 1 ++ hdr 1 grpA 1 ++ hdr 8 useA 2 ++ I.const.toBytes),
  (linA, 32, Commit.w 0 ++ I.a.toBytes), (grpA, 32, Commit.w 1 ++ hdr 1 ritA 1), (ritA, 32, Commit.w 0 ++ I.b.toBytes), (useA, 16, Commit.w 0 ++ Commit.w 1),
  (0x10000600#64, 96, I.lanes 0 0), (0x10000660#64, 96, I.lanes 0 4), (0x100006C0#64, 96, I.lanes 1 0), (0x10000720#64, 96, I.lanes 1 4),
  (0x10000780#64, 96, I.lanes 2 0), (0x100007E0#64, 96, I.lanes 2 4), (eqA, 96, (List.ofFn I.q).flatMap E.toBytes)]

/-- The two argument words. -/
def In.args (I : In) : List Ent := [(0x20200010#64, 8, Commit.w I.half), (0x20200018#64, 8, Commit.w (if I.one then 1 else 0))]

/-- The regions of what the call reads. -/
def rsM : List (BitVec 64 × Nat) := [(0x20002000#64, 96), (linA, 32), (grpA, 32), (ritA, 32), (useA, 16), (0x10000600#64, 96), (0x10000660#64, 96), (0x100006C0#64, 96),
  (0x10000720#64, 96), (0x10000780#64, 96), (0x100007E0#64, 96), (eqA, 96)]

/-- The regions of the result and of the argument words. -/
def outM : List (BitVec 64 × Nat) := [(0x20001000#64, 48), (0x20200010#64, 16)]

/-- **The entry.** -/
def mM (d : DataMem) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x20001000, rsi := 0x20002000, rdx := 0x10000600, rcx := 3, r8 := 0x10000850, r9 := 4 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The bytes that the call reads: its data, and the read-only data of its code. -/
def inM [Host] : BitVec 64 → Prop := InRegions (rsM ++ messageSmallRo)

theorem blocks_eq : blocksAt bump0 sizesM = blocksM := by decide +kernel

theorem regs_eq (I : In) : (I.ents.map fun e ↦ (e.1, e.2.1)) = rsM := rfl

theorem ents_len (I : In) : ∀ e ∈ I.ents ++ I.args, e.2.2.length = e.2.1 := by
  simp [In.ents, In.args, In.lanes, regBytes_length, length_hdr, length_w, NativeProver.Transcript.length_toBytes]
  decide

theorem ents_lay (I : In) : Commit.LayOk ((I.ents ++ I.args).map fun e ↦ (e.1, e.2.1)) := by
  show Commit.LayOk (rsM ++ [(0x20200010#64, 8), (0x20200018#64, 8)])
  decide +kernel

theorem place_all : ∀ r ∈ rsM ++ [(0x20200010#64, 8), (0x20200018#64, 8)], (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksM, Within r b := by
  unfold Within
  decide +kernel

theorem ents_place (I : In) : ∀ e ∈ I.ents ++ I.args, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨ ∃ b ∈ blocksM, Within (e.1, e.2.1) b := fun e he ↦
  place_all (e.1, e.2.1) (show _ ∈ (I.ents ++ I.args).map fun e ↦ (e.1, e.2.1) from List.mem_map.mpr ⟨e, he, rfl⟩)

theorem in_place : ∀ r ∈ rsM, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksM, Within r b) ∧ (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide +kernel

theorem out_place : ∀ r ∈ outM, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksM, Within r b) ∧ (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide +kernel

theorem in_apart : rsM.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

theorem out_apart : outM.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

/-- No region that the call reads has a byte of the result. -/
theorem in_out : ∀ r ∈ rsM, r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x20001000 ∨ 0x20001030 ≤ r.1.toNat) := by decide +kernel

theorem tables_mem : ∀ t ∈ messageSmallTables, t ∈ proveImageAll.tables := fun t ht ↦ TableTwo.tableTables_mem t (by
  obtain rfl := List.mem_singleton.mp ht
  decide +kernel)

theorem slots_mem : ∀ v ∈ messageSmallVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := fun v hv ↦ TableTwo.tableSlots v (List.mem_append_left _ (List.mem_of_mem_drop hv))

theorem stack_m {S : Nat} {d : DataMem} (hS : S ≤ 0x100008) : StackAt (mM d) S 0x20100000 0x20200008 := ⟨rfl, by omega, by decide, by decide⟩

theorem usize {d : DataMem} {a : BitVec 64} {n : Nat} (h : HoldsAt d a (Commit.w n)) (hn : n < 2 ^ 64) : UsizeAt d a n := ⟨hn, h⟩

theorem zero_off {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) : HoldsAt d (a + 0#64) bs := by rwa [BitVec.add_zero]

/-- **The `Form`, the state and the weights**, in every memory that holds the entries. -/
theorem data_at (I : In) {d d' : DataMem} (hd : ∀ e ∈ I.ents, HoldsAt d' e.1 e.2.2) :
    SummandAt d' (reg (mM d) .rsi) I.summand ∧ (∀ c < I.summand.width, X8At d' (off (reg (mM d) .rdx) (192 * c)) (I.st c)) ∧ EsAt d' (reg (mM d) .r8) (List.ofFn I.q) := by
  have g : ∀ (i : Nat) (h : i < I.ents.length), HoldsAt d' I.ents[i].1 I.ents[i].2.2 := fun i h ↦ hd _ (List.getElem_mem h)
  have g0 := g 0 (by simp [In.ents]); have g1 := g 1 (by simp [In.ents]); have g2 := g 2 (by simp [In.ents]); have g3 := g 3 (by simp [In.ents])
  have g4 := g 4 (by simp [In.ents]); have g5 := g 5 (by simp [In.ents]); have g6 := g 6 (by simp [In.ents]); have g7 := g 7 (by simp [In.ents])
  have g8 := g 8 (by simp [In.ents]); have g9 := g 9 (by simp [In.ents]); have g10 := g 10 (by simp [In.ents]); have g11 := g 11 (by simp [In.ents])
  simp only [In.ents, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  obtain ⟨f123, f4⟩ := holdsAt_append g0
  obtain ⟨f12, f3⟩ := holdsAt_append f123
  obtain ⟨f1, f2⟩ := holdsAt_append f12
  obtain ⟨l1, l2⟩ := holdsAt_append g1
  obtain ⟨p1, p2⟩ := holdsAt_append g2
  obtain ⟨r1, r2⟩ := holdsAt_append g3
  obtain ⟨u1, u2⟩ := holdsAt_append g4
  simp only [List.length_append, length_hdr, length_w, Nat.reduceAdd] at f2 f3 f4 l2 p2 r2 u2
  have lane0 : ∀ {c : Nat} {a : BitVec 64}, HoldsAt d' a (I.lanes c 0) → X4At d' a fun p ↦ I.st c p.val := fun h ↦ by
    have := x4At_load h
    simpa only [Nat.zero_add] using this
  have col : ∀ {c : Nat} {a a' : BitVec 64}, a + 96#64 = a' → HoldsAt d' a (I.lanes c 0) → HoldsAt d' a' (I.lanes c 4) → X8At d' a (I.st c) := fun e h h' ↦ ⟨lane0 h, by
    subst e
    exact x4At_load h'⟩
  refine ⟨⟨⟨linA, (vecAt_of f1 (by unfold HdrOk; decide)).1, fun i hi ↦ ?_⟩, ⟨grpA, (vecAt_of f2 (by unfold HdrOk; decide)).1, fun i hi ↦ ?_⟩,
    ⟨useA, (vecAt_of f3 (by unfold HdrOk; decide)).1, fun i hi ↦ ?_⟩, f4⟩, fun c hc ↦ ?_, (show (0x10000850#64).toNat + 24 * 4 ≤ 2 ^ 64 by decide), g11⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨usize (zero_off l1) (show 0 < 2 ^ 64 by decide), l2⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    refine ⟨usize (zero_off p1) (show 1 < 2 ^ 64 by decide), ritA, (vecAt_of p2 (by unfold HdrOk; decide)).1, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact ⟨usize (zero_off r1) (show 0 < 2 ^ 64 by decide), r2⟩
  · have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact usize (zero_off u1) (show 0 < 2 ^ 64 by decide)
    · exact usize u2 (show 1 < 2 ^ 64 by decide)
  · have hc : c < 3 := hc
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact col (a := 0x10000600#64) (by decide) g5 g6
    · exact col (a := 0x100006C0#64) (by decide) g7 g8
    · exact col (a := 0x10000780#64) (by decide) g9 g10

section
variable [Host] {G C : Label → Nat} {S : Nat} {σ : RtState} {d : DataMem} [End]

/-- **`message_small`'s precondition holds at `mM`**, with `S` bytes of stack, for each runtime whose invariant holds there. -/
theorem message_pre_two (I : In) {rt : Runtime} (H : Grown G C σ d blocksM) (hd : ∀ e ∈ I.ents ++ I.args, HoldsAt d e.1 e.2.2) (hi : rt.Inv σ d) (hF : HostFacts G C) (hS : S ≤ 0x100008) :
    MessageSmallPre rt S σ I.summand I.st (List.ofFn I.q) I.half I.one inM (mM d) := by
  have hm : (mM d).dmem = d := rfl
  have hs : StackAt (mM d) S 0x20100000 0x20200008 := stack_m hS
  have hr : HeapRegs σ rsM 0x20100000 0x20200008 := H.regs hF in_place in_apart
  have hro : ∀ r ∈ messageSmallRo, Read r := fun r h ↦ (List.mem_append.mp h).elim (read_tables hF tables_mem r) (read_vtables hF slots_mem r)
  have arg : ∀ {a : BitVec 64} {v : Nat}, (a, 8, Commit.w v) ∈ I.args → v < 2 ^ 64 → wordOf d a 8 = v := fun h hv ↦ by
    have := (ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat _) (hd _ (List.mem_append_right _ h))).2
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this
  have low : ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 0x40001000 → Mapped d a n := fun a n h i hi ↦ H.some _ (by
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := a) hi)
    omega)
  refine ⟨⟨show (0x20200008#64).toNat % 16 = 8 by decide, rfl⟩, H.rtPre hF hi hm hs, low 0x20001000#64 48 (by decide), data_at I fun e he ↦ hd e (List.mem_append_left _ he), fun d' h' ↦ data_at I fun e he i hi ↦ ?_,
    rfl, show (0x10000600#64).toNat + 192 * 3 ≤ 2 ^ 64 by decide, show (0x20002000#64).toNat + 96 ≤ 2 ^ 64 by decide, by rw [List.length_ofFn]; rfl, arg (List.mem_of_getElem? (i := 0) rfl) (by have := I.le; omega), I.le, by rw [List.length_ofFn]; exact I.le, ?_, low 0x20200010#64 16 (by decide),
    fun t ht ↦ (H.file hF).table t (tables_mem t ht), fun v hv ↦ H.slot hF (v := (v.1, vtableCall, v.2)) (slots_mem v hv),
    (H.regionsRo hF (H.regs hF out_place out_apart) (ts := []) (fun _ h ↦ absurd h List.not_mem_nil) hs).1, fun p ⟨r, h, hp⟩ ↦ ⟨r, List.mem_append_right _ h, hp⟩, fun p ⟨r, h, hp⟩ ↦ ?_⟩
  · rw [← hd e (List.mem_append_left _ he) i hi]
    refine h' _ ⟨(e.1, e.2.1), List.mem_append_left _ (show _ ∈ I.ents.map fun e ↦ (e.1, e.2.1) from List.mem_map.mpr ⟨e, he, rfl⟩), ProverAsm.Runtime.inRange_add ?_⟩
    rwa [ents_len I e (List.mem_append_left _ he)] at hi
  · have h1 : stackArg (mM d) 2 = if I.one then 1 else 0 := arg (List.mem_of_getElem? (i := 1) rfl) (by split <;> decide)
    rw [h1]
    split <;> rfl
  · have out : ∀ q : BitVec 64, InRange (0x20001000#64) 48 q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20001030 := fun q h ↦ (NativeRustcX64.Sym.inRange_iff (by decide)).mp h
    rcases List.mem_append.mp h with h | h
    · have h1 := in_out r h
      have h2 := (NativeRustcX64.Sym.inRange_iff h1.1).mp hp
      have h3 := (hr.place r h).2.2
      refine ⟨(hr.calm r h p hp).2.1, fun hq ↦ ?_, fun hq ↦ ?_⟩
      · have := hs.inside hq
        omega
      · have := out p hq
        omega
    · have h1 := (hro r h).2.1
      have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hp
      refine ⟨fun ho ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_⟩
      · have := (own_at (H.own (by omega) ho)).1
        omega
      · have := hs.inside hq
        omega
      · have := out p hq
        omega

end

/-! ## With the library -/

section
open ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.States
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of `message_small`'s contract hold together**, for any values `I`: the placed code, the library's contracts, and the state at the entry. There the pool is ready with two threads, and the library's states have no
data in the hole. -/
theorem message_small_two (I : In) : ∃ (_ : End) (k : Nat) (σ : RtState) (d : DataMem), HoleOff holeLib ∧ BusCalls holeLib holeLib.budget workerStack tbP cellW TableTwo.scT.off ∧
    Placed ProverX64V3Clmul.Bus.TableSumcheckMessageSmall.code k ∧ PoolReady σ 2 pE wE cellW TableTwo.scT d ∧
    MessageSmallPre holeLib 0x20000 σ I.summand I.st (List.ofFn I.q) I.half I.one inM (mM d) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hC := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := placed2 (f := Place.Bus5.fTableSumcheckMessageSmall) (Place.Lists.in_Bus5 (by simp [Place.Bus5.fns]))
  obtain ⟨σ, d, H, hi, hd⟩ := grown (ns := sizesM) hostFacts2 (by decide) (by decide +kernel) (ents_len I) (ents_lay I) (by rw [blocks_eq]; exact ents_place I)
  rw [blocks_eq] at H
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have H' := H.addOwn hU
  exact ⟨inferInstance, k, σ.addOwn InHole, d, holeOff_lib, hC, hk, H'.ready hostFacts2 ColdFill.threads2, message_pre_two I H' hd hinv hostFacts2 (by decide)⟩

/-- **So the contract says something there**: from this state the run returns with the model's message, or an allocation was refused. -/
theorem message_small_two_runs (I : In) (h : MessageSmallSpec holeLib 0x20000) : ∃ (_ : End) (σ : RtState) (d : DataMem), PoolReady σ 2 pE wE cellW TableTwo.scT d ∧ Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf (mM d) ∧ rspOf st.data = rspOf (mM d) + 8#64 ∧ MessageSmallPost holeLib 0x20000 σ I.summand I.st (List.ofFn I.q) I.half I.one (mM d) st.data) ∨ AtAllocFailure st)
    ⟨mM d, Kraken.label! messageSmallLabel⟩ := by
  obtain ⟨_, k, σ, d, -, -, -, hp, hP⟩ := message_small_two I
  exact ⟨inferInstance, σ, d, hp, h σ _ _ _ _ _ _ _ hP⟩

end

#guard_axioms message_pre_two
#guard_axioms message_small_two
#guard_axioms message_small_two_runs

end ProverAsm.Witness.MessageSmallTwo
