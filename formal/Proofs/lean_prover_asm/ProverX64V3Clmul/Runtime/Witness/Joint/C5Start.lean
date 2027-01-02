import ProverX64V3Clmul.Runtime.Witness.Joint.C5Rows
import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Commit.X64.Ood.Entry.PreCommitTarget
import ProverAsm.Layout.X64.Tables.CallocPad
import ProverAsm.Heavy

/-!
# C5.01 on the joint host: the premises hold together

`c501_premises`: the premises of `PreCommitPacket` at the state `mL`, on `hostS`, with the runtime `wrt 64`, two threads and 65536 bytes of stack.

`mL` is the commitment's start `mC` with 53 more words in the frame (`wordsL`): an empty `Trace` at 536, an empty `Layout` at 1896 (its `mu` and
`nLanes` are words that `mC` has), and the public input's address at 472. The IV and the public input are zero words of the message. So the trace owns no
block, the layout has no bytes in the heap, and `TABLES` is not built. `mL` is built: no run is shown to reach it.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN' GotSlots.frame)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.WarmProve (cellW scW ThreadFacts ready_dispatch)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent zs storeAll LayOk holdsAt_storeAll)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Contract.Transcript (ivAddr piBytes)
open ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Layout.X64.Committed (sizeConsts)

/-! ## The state -/

/-- The address of the frame's offset `k`. -/
def fr (k : Nat) : BitVec 64 := 0x20100000#64 + BitVec.ofNat 64 k

/-- The words written: the public input's address, the trace's 28 words, and the layout's but its shape's two. -/
def wordsL : List (Nat × Nat) :=
  (472, 0x20003000) :: ((List.range 28).map fun i ↦ (536 + 8 * i, if i % 4 = 1 then 8 else 0)) ++
    ((List.range 12).map fun i ↦ (1896 + 8 * i, if i % 3 = 1 then 8 else 0)) ++ (List.range 12).map fun i ↦ (2008 + 8 * i, 0)

def esL : List Ent := wordsL.map fun p ↦ (fr p.1, 8, Commit.w p.2)

/-- The frame's slots that they are in. -/
def slotsL : List (Nat × Nat) := wordsL.map fun p ↦ (p.1, 8)

theorem words_ok : (∀ p ∈ wordsL, 472 ≤ p.1 ∧ p.1 ≤ 2096 ∧ p.2 < 2 ^ 64) ∧ SlotsOk slotsL ∧
    LayOk (wordsL.map fun p ↦ (fr p.1, 8)) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

theorem fr_add (k n : Nat) : Commit.off (fr k) n = fr (k + n) := by
  unfold Commit.off fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fr_nat {k : Nat} (h : k ≤ 4096) : (fr k).toNat = 0x20100000 + k := nat_add (A := 0x20100000) (by omega)

/-- The state's layout: no block, `mu` 16, one lane. -/
def layoutL : ProverAsm.Model.Layout.LayoutRs :=
  ⟨[], [], [], [], ⟨16, 1⟩, Vector.replicate 6 0, Vector.replicate 6 0⟩

section
variable [Host] [End] {G C : Label → Nat}

/-- **The state at 2656**: `184(%rbp)` is the message's address. -/
def mL (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100000, rbp := 0x20002F48 }
  dmem := storeAll (dT G C esC) esL
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

omit [Host] [End] in
theorem esL_len : ∀ e ∈ esL, e.2.2.length = e.2.1 := fun e he => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  exact NativeRustc.length_wordBytes _

omit [Host] [End] in
theorem esL_lay : LayOk (esL.map fun e ↦ (e.1, e.2.1)) := by
  rw [show esL.map (fun e ↦ (e.1, e.2.1)) = wordsL.map fun p ↦ (fr p.1, 8) by unfold esL; rw [List.map_map]; rfl]
  exact words_ok.2.2

/-- A byte of one of the words. -/
def InL (q : BitVec 64) : Prop := ∃ p ∈ wordsL, InRange (fr p.1) 8 q

omit [Host] [End] in
theorem inL_at {q : BitVec 64} (h : InL q) : 0x201001D8 ≤ q.toNat ∧ q.toNat < 0x20100838 := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨h1, h2, -⟩ := words_ok.1 p hp
  have := (NativeRustcX64.Sym.inRange_iff (by rw [fr_nat (by omega)]; omega)).mp h
  rw [fr_nat (by omega)] at this
  omega

/-- **Off the words the memory is `mC`'s.** -/
theorem offL {q : BitVec 64} (h : ¬ InL q) : (mL G C).dmem.get? q = (mC G C).dmem.get? q :=
  storeAll_off fun e he => by
    refine ⟨esL_len e he, ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, -⟩ := words_ok.1 p hp
    dsimp only
    rw [fr_nat (by omega)]
    refine ⟨by omega, ?_⟩
    by_contra hc
    exact h ⟨p, hp, (NativeRustcX64.Sym.inRange_iff (by rw [fr_nat (by omega)]; omega)).mpr (by rw [fr_nat (by omega)]; omega)⟩

theorem lowL {q : BitVec 64} (h : q.toNat < 0x201001D8 ∨ 0x20100838 ≤ q.toNat) : (mL G C).dmem.get? q = (mC G C).dmem.get? q :=
  offL fun hq => by have := inL_at hq; omega

theorem keptL : Kept (mC G C).dmem (mL G C).dmem := storeAll_kept _ _ fun e he => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  exact (NativeRustc.length_wordBytes _).le.trans (by decide)

theorem someL {q : BitVec 64} (h : q.toNat < 0x40001000) : ((mL G C).dmem.get? q).isSome := keptL q (dT_some data_commit h)

/-- A word that was written. -/
theorem wordL {k v : Nat} (h : (k, v) ∈ wordsL) : UsizeAt (mL G C).dmem (fr k) v :=
  ⟨(words_ok.1 _ h).2.2, holdsAt_storeAll esL _ esL_len esL_lay _ (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

theorem rtL (hF : HostFacts G C) : RtAt (wrt 64) sT (mL G C).dmem := by
  obtain ⟨hi, ⟨l1, l2, l3⟩, hg⟩ := rtAt hF data_commit
  refine ⟨(wrt 64).inv_frame _ _ _ hi fun p hp => lowL (.inl (by have := (own_at hp).1; omega)),
    ⟨l1, l2, fun b hb => ⟨fun i hi => keptL _ ((l3 b hb).1 i hi), (l3 b hb).2⟩⟩, GotSlots.frame hg fun l hl i hi => lowL (.inl ?_)⟩
  obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

/-- **The words are a quiet change of the commitment's start.** -/
theorem quietL (hF : HostFacts G C) (S : Nat) : ProverAsm.Commit.X64.Ood.Entry.Quiet (wrt 64) S sT slotsL noVec (mC G C) sT (mL G C) where
  rsp := rfl
  inv := (rtL hF).1
  liveApart := (rtL hF).2.1
  got := (rtL hF).2.2
  threads := ⟨rfl, rfl⟩
  live _ h := h
  newLive _ h := .inl h
  blkLive b h := absurd (show b ∈ ([] : List (BitVec 64 × Nat)) from h) List.not_mem_nil
  own _ h := .inl h
  block b h := absurd (show b ∈ ([] : List (BitVec 64 × Nat)) from h) List.not_mem_nil
  kept q _ h := keptL q h
  hole p hp h := by
    have h62 : 2 ^ 62 ≤ p.toNat := hp.1
    rw [lowL (.inr (by omega))]
    exact h
  same q h := offL fun ⟨p, hp, hq⟩ => h (.inr (.inr (.inr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩, hq⟩)))

/-! ## The commitment's facts -/

variable {S : Nat}

/-- `OodStart` at the commitment's start. -/
theorem oodStartC (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    OodStart S sT 2 pE wE cellW (scW C) (zs 1024) (mC G C) := by
  have e := ood_entry_two hF hT hS
  have hfa : (frameAt (mC G C) 8).toNat = 0x20100008 := (fr_nat (k := 8) (by decide))
  refine ⟨e.tables, e.vtables, e.worker, e.safe, e.frame, e.regs, e.scratch, e.inTask, fun r hr => ?_, fun q hq => ?_, fun q hq ho => ?_⟩
  · obtain ⟨A, h1, h2⟩ := region_at hF (List.mem_append_left _ (lateRo_fixed (List.mem_append_left _ hr)))
    refine .inl ?_
    rw [hfa, h1, nat_ofNat (by omega)]
    omega
  · have h : ProverAsm.Commit.X64.Keep.RunOff S sT 2 (scW C) (mC G C) claimOnceSlot := (run_off hF hT hS (slot_fixed claim_mem) :)
    have h1 := h.stack q hq
    refine ⟨(h.heap q hq).1, fun hs => ?_, h1.2⟩
    have hk : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
    have h2 := hk.inside hs
    have h3 := (WarmProve.fixed_off hF (slot_fixed claim_mem :) hq).1
    omega
  · obtain ⟨e1, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_offset hq
    have h3 := (ProverAsm.Witness.TwoState.own_at ho).1
    rw [e1, nat_add (by omega)] at h3
    omega

theorem preL (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h8 : 8 ≤ S) :
    CommitPre (wrt 64) S sT 2 pE wE cellW (scW C) startLoc (zs 1024) (mL G C) ∧ OodStart S sT 2 pE wE cellW (scW C) (zs 1024) (mL G C) := by
  have h := commit_pre_two hF hT hS
  have h0 : CommitPre (wrt 64) S sT 2 pE wE cellW (scW C) startLoc (zs 1024) (mC G C) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.2, h.2.2.2.2.2.2⟩
  have e := oodStartC hF hT hS
  have a := quietL (G := G) (C := C) hF S
  exact ⟨commitPre_quiet a words_ok.2.1 h8 h0 e rfl (frameLive_quiet a words_ok.2.1 h0.2.2.2.1.1 h8 e.frame h0.2.2.2.2.2.1),
    oodStart_quiet a words_ok.2.1 h8 h0 e⟩

theorem stackL (hS : S ≤ 65536) : StackAt (mL G C) S 0x200F0000 0x20100000 where
  rsp := rfl
  room := by omega
  low := by decide
  top := by decide

/-! ## The trace -/

theorem vecL {k : Nat} (h0 : (k, 0) ∈ wordsL) (h1 : (k + 8, 8) ∈ wordsL) (h2 : (k + 16, 0) ∈ wordsL) : VecAt (mL G C).dmem (fr k) 8#64 0 :=
  ⟨0, wordL h0, by rw [fr_add]; exact wordL h1, by rw [fr_add]; exact wordL h2, Nat.le_refl _, by decide, by decide, by decide⟩

theorem rowsL {α : Type} {size : Nat} {R : DataMem → BitVec 64 → α → Prop} {k : Nat} (hk : k ≤ 4000) (h0 : (k, 0) ∈ wordsL)
    (h1 : (k + 8, 8) ∈ wordsL) (h2 : (k + 16, 0) ∈ wordsL) (h3 : (k + 24, 0) ∈ wordsL) : RowsAt size R (mL G C).dmem (fr k) #[] :=
  ⟨by unfold NoWrap; rw [fr_nat (by omega)]; omega, by rw [fr_add]; exact wordL h3, 8#64, 0, vecL h0 h1 h2, fun i h => absurd h (Nat.not_lt_zero i)⟩

theorem traceL : TraceAt (mL G C).dmem (fr 536) ⟨#[], #[], #[], #[], #[], #[]⟩ #[] 0 := by
  unfold TraceAt
  simp only [fr_add]
  refine ⟨rowsL (by decide) ?_ ?_ ?_ ?_, rowsL (by decide) ?_ ?_ ?_ ?_, rowsL (by decide) ?_ ?_ ?_ ?_, rowsL (by decide) ?_ ?_ ?_ ?_,
    rowsL (by decide) ?_ ?_ ?_ ?_, rowsL (by decide) ?_ ?_ ?_ ?_, ⟨8#64, ⟨0, wordL ?_, by rw [fr_add]; exact wordL (by decide),
      by rw [fr_add]; exact wordL (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩, wordL ?_⟩ <;>
    decide

theorem noBlock {k e : Nat} (h0 : (k, 0) ∈ wordsL) : ownedBlock (mL G C).dmem (fr k) e = [] :=
  ite_eq_left (ProverAsm.Bus.X64.wordAt_of_usizeAt (wordL h0)).2

theorem noRows {k e : Nat} (h0 : (k, 0) ∈ wordsL) (h2 : (k + 16, 0) ∈ wordsL) : rowsBlocks (mL G C).dmem (fr k) e = [] := by
  unfold rowsBlocks
  dsimp only
  rw [noBlock h0, fr_add, fr_add, (ProverAsm.Bus.X64.wordAt_of_usizeAt (wordL h2)).2]
  rfl

/-- The trace owns no block. -/
theorem traceBlocksL : traceBlocks (mL G C).dmem (frameAt (mL G C) 536) = [] := by
  rw [show frameAt (mL G C) 536 = fr 536 from rfl]
  unfold traceBlocks
  simp only [fr_add]
  rw [noRows (by decide) (by decide), noRows (by decide) (by decide), noRows (by decide) (by decide), noRows (by decide) (by decide),
    noRows (by decide) (by decide), noRows (by decide) (by decide), noBlock (by decide)]
  rfl

/-! ## The layout -/

/-- The layout's words. -/
def layoutWords : List (Nat × Nat) :=
  ((List.range 12).map fun i ↦ (1896 + 8 * i, if i % 3 = 1 then 8 else 0)) ++ (1992, 16) :: (2000, 1) ::
    (List.range 12).map fun i ↦ (2008 + 8 * i, 0)

omit [Host] [End] in
theorem layout_words : ∀ p ∈ layoutWords, p ∈ wordsL ∨ p = (1992, 16) ∨ p = (2000, 1) := by decide +kernel

omit [Host] [End] in
theorem shape_off : ∀ p ∈ wordsL, ∀ k ∈ [1992, 2000], p.1 + 8 ≤ k ∨ k + 8 ≤ p.1 := by decide +kernel

theorem shapeL {k v i : Nat} (hv : v < 2 ^ 64) (he : esC[i]? = some (fr k, 8, Commit.w v)) (hk : k ∈ [1992, 2000]) :
    UsizeAt (mL G C).dmem (fr k) v := by
  refine ⟨hv, fun j hj => ?_⟩
  have h := dT_holds (G := G) (C := C) data_commit _ (List.mem_of_getElem? he)
  have hj8 : j < 8 := by rwa [NativeRustc.length_wordBytes] at hj
  have hk' : k ≤ 2000 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  refine (offL fun ⟨p, hp, hq⟩ => ?_).trans (h j hj)
  have h1 := words_ok.1 p hp
  have h2 := shape_off p hp k hk
  have h3 := (NativeRustcX64.Sym.inRange_iff (by rw [fr_nat (by omega)]; omega)).mp hq
  rw [show fr k + BitVec.ofNat 64 j = fr (k + j) from fr_add k j, fr_nat (by omega), fr_nat (by omega)] at h3
  omega

/-- **The layout from its 208 bytes**: it has no bytes in the heap. -/
theorem layoutL_at {d : DataMem} (h : ∀ i < 208, d.get? (fr (1896 + i)) = (mL G C).dmem.get? (fr (1896 + i))) : ProverAsm.Contract.Bus.Callees.LayoutAt d (fr 1896) layoutL := by
  have hw : ∀ {k v : Nat}, (k, v) ∈ layoutWords → UsizeAt d (fr k) v := fun {k v} hm => by
    have h0 : UsizeAt (mL G C).dmem (fr k) v := by
      rcases layout_words _ hm with h | h | h
      · exact wordL h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact shapeL (i := 5) (by decide) rfl (by decide)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact shapeL (i := 6) (by decide) rfl (by decide)
    have hk : 1896 ≤ k ∧ k + 8 ≤ 2104 := (by decide +kernel : ∀ p ∈ layoutWords, 1896 ≤ p.1 ∧ p.1 + 8 ≤ 2104) _ hm
    refine ProverAsm.Bus.X64.usizeAt_of_wordAt ((ProverAsm.Bus.X64.wordAt_of_usizeAt h0).of_agree fun i hi => ?_) h0.1
    rw [show fr k + BitVec.ofNat 64 i = fr (1896 + (k - 1896 + i)) from (fr_add k i).trans (congrArg fr (by omega))]
    exact h _ (by omega)
  have hv : ∀ {k : Nat}, (k, 0) ∈ layoutWords → (k + 8, 8) ∈ layoutWords → (k + 16, 0) ∈ layoutWords → VecAt d (fr k) 8#64 0 := fun h0 h1 h2 =>
    ⟨0, hw h0, by rw [fr_add]; exact hw h1, by rw [fr_add]; exact hw h2, Nat.le_refl _, by decide, by decide, by decide⟩
  have h6 : ∀ {k : Nat}, (∀ i < 6, (k + 8 * i, 0) ∈ layoutWords) → Words6At d (fr k) (Vector.replicate 6 0) := fun hm i hi => by
    rw [fr_add, Vector.getElem_replicate]
    exact hw (hm i hi)
  unfold ProverAsm.Contract.Bus.Callees.LayoutAt layoutL
  simp only [fr_add]
  exact ⟨⟨8#64, hv (by decide) (by decide) (by decide), fun i h => absurd h (Nat.not_lt_zero i)⟩,
    ⟨8#64, hv (by decide) (by decide) (by decide), fun i h => absurd h (Nat.not_lt_zero i)⟩,
    ⟨8#64, hv (by decide) (by decide) (by decide), fun i h => absurd h (Nat.not_lt_zero i)⟩,
    ⟨8#64, hv (by decide) (by decide) (by decide), fun i h => absurd h (Nat.not_lt_zero i)⟩,
    hw (by decide), hw (by decide), h6 (by decide), h6 (by decide)⟩

/-! ## The IV, the public input and the constants -/

theorem zeros_at {n : Nat} (hn : n ≤ 48) : BytesAt (mL G C).dmem 0x20003000#64 (List.replicate n 0) := fun i hi => by
  have hi : i < n := by simpa using hi
  have h := dT_holds (G := G) (C := C) data_commit (0x20003000#64, 8192, (zs 1024).flatMap K.toBytes) List.mem_cons_self
  unfold zs at h
  rw [ProverAsm.Layout.X64.Tables.flatMap_zero] at h
  have e : (0x20003000#64 + BitVec.ofNat 64 i).toNat = 0x20003000 + i := nat_add (A := 0x20003000) (by omega)
  refine (lowL (.inl (by rw [e]; omega))).trans ((h i (by rw [List.length_replicate]; omega)).trans ?_)
  rw [List.getElem_replicate, List.getElem_replicate]

theorem lateL (hF : HostFacts G C) (hS : S ≤ 65536) :
    LateIn S sT [] #v[0, 0, 0, 0] #v[0, 0, 0, 0] 8#64 0 0x20003000#64 (mL G C) := by
  have hs : StackAt (mL G C) S 0x200F0000 0x20100000 := stackL hS
  have hiv : ivAddr (mL G C) = 0x20003000#64 := (show _ = 0x20002F48#64 + 184#64 from rfl).trans (by decide)
  have hr : rspOf (mL G C) = 0x20100000#64 := rfl
  have hr' : (rspOf (mL G C)).toNat = 0x20100000 := by rw [hr]; decide
  have w : ∀ {k v}, (k, v) ∈ wordsL → ProverAsm.Runtime.WordAt (mL G C).dmem (fr k) 8 v := fun h =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (wordL h)
  have hs0 : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  have hT : TablesAt (mC G C) S sizeConsts := hs0.tables hF data_commit (show (mC G C).dmem = dT G C esC from rfl) sizeConsts_mem
  have hlow : ∀ c ∈ sizeConsts, (addrOf c.1).toNat + c.2.length ≤ 0x5000000 := fun c hc => by
    obtain ⟨A, h1, h2⟩ := region_at hF (List.mem_append_left _ (table_fixed (sizeConsts_mem c hc)))
    have h1 : addrOf c.1 = BitVec.ofNat 64 A := h1
    have h2 : A + c.2.length ≤ 0x5000000 := h2
    rw [h1, nat_ofNat (by omega)]
    exact h2
  have hw : NoWrap 0x20003000#64 48 := by unfold NoWrap; decide
  have hap : Apart 0x20003000#64 48 (rspOf (mL G C) - BitVec.ofNat 64 S) (S + 2888) := .inl (by
    rw [hs.sub, show (0x20003000#64).toNat = 0x20003000 by decide]
    omega)
  refine ⟨⟨?_, fun i hi => someL ?_, w (by decide), w (by decide), w (by decide), ?_, fun i hi => absurd hi (Nat.not_lt_zero i), .inl ?_,
    fun c hc => ⟨fun i hi => ?_, (hT c hc).2.2.1, .inl ?_⟩, align_at (loaded hF) sizeConst_align⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NoWrap
    rw [hr']
    decide
  · rw [hr, nat_add (A := 0x20100000) (by omega)]
    omega
  · unfold NoWrap
    decide
  · rw [hr']
    decide
  · have h1 := hlow c hc
    refine (lowL (.inl ?_)).trans ((hT c hc).1.1 i hi)
    have h2 := Nat.mod_le ((addrOf c.1).toNat + i) (2 ^ 64)
    show (addrOf c.1 + BitVec.ofNat 64 i).toNat < _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have := hlow c hc
    rw [hr']
    show (addrOf c.1).toNat + _ ≤ _
    omega
  · rw [hiv, show LeanVM.Protocol.KeccakHash.digestBytes #v[0, 0, 0, 0] = List.replicate 32 0 by decide]
    exact zeros_at (by decide)
  · rw [show piBytes #v[0, 0, 0, 0] = List.replicate 48 0 by decide]
    exact zeros_at (by decide)
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [hiv]
      unfold NoWrap
      decide
    · exact hw
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [hiv]
      refine .inl ?_
      rw [hs.sub, show (0x20003000#64).toNat = 0x20003000 by decide, show ProverAsm.Statement.Transcript.digestSize = 32 from rfl]
      omega
    · exact hap
  · rintro q ⟨r, h, hq⟩
    have hq' : q.toNat < 0x5000000 ∨ (0x20003000 ≤ q.toNat ∧ q.toNat < 0x20003030) := by
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hq (Nat.not_lt_zero _)
      rcases List.mem_cons.mp h with rfl | h
      · rw [hiv] at hq
        have := rgN (A := 0x20003000) (n := 32) hq (by decide)
        omega
      rcases List.mem_cons.mp h with rfl | h
      · have := rgN (A := 0x20003000) (n := 48) hq (by decide)
        omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        have h1 := hlow c hc
        have := (NativeRustcX64.Sym.inRange_iff (Nat.le_trans h1 (by decide))).mp hq
        exact .inl (by
          have h2 : q.toNat < (addrOf c.1).toNat + c.2.length := this.2
          omega)
    refine ⟨fun ho => ?_, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun hx => ?_⟩
    · have := (own_at ho).1
      omega
    · have := hs.inside hx
      omega

/-! ## `TABLES` -/

omit [End] in
theorem tables_low (hF : HostFacts G C) : (addrOf gPowTablesLabel).toNat + 0x4000 ≤ 0x5000000 := by
  obtain ⟨e, -, h, -⟩ := WarmProve.static_at hF (ready_dispatch (gPowTablesLabel, 56) (by simp)).1
  have e : addrOf gPowTablesLabel = BitVec.ofNat 64 (idxAddr proveLabels gPowTablesLabel) := e
  have h : idxAddr proveLabels gPowTablesLabel + 0x4000 ≤ 0x5000000 := h
  rw [e, nat_ofNat (by omega)]
  exact h

theorem tables_get (hF : HostFacts G C) {i : Nat} (hi : i < 56) :
    (mL G C).dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (WarmProve.dW G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have h := tables_low hF
  have e : (addrOf gPowTablesLabel + BitVec.ofNat 64 i).toNat < 0x5000000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact (lowL (.inl (by omega))).trans (dT_off data_commit (by unfold Area; omega) (by omega) (by omega))

/-- `TABLES` is not built. -/
theorem tables_new (hF : HostFacts G C) : ProverAsm.Runtime.WordAt (mL G C).dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 3 := by
  obtain ⟨g1, g2, g3⟩ := ready_dispatch (gPowTablesLabel, 56) (by simp)
  refine (WarmProve.low_word hF g1 g2 g3 (o := 48) (n := 4) (by decide) (tables_word (loaded hF) proveImageAll_statics)).of_agree fun i hi => ?_
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact tables_get hF (by omega)

theorem tablesL (hF : HostFacts G C) : GPowTablesAt sT (mL G C).dmem := by
  have h := tables_low hF
  have e : ∀ i < 56, (addrOf gPowTablesLabel + BitVec.ofNat 64 i).toNat < 0x5000000 := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine gPowTables_new (fun i hi ho => ?_) (fun i hi => someL (by have := e i hi; omega)) (by unfold NoWrap; omega)
    (align_at (loaded hF) proveImageAll_statics.align) (tables_new hF)
  have := (own_at ho).1
  have := e i hi
  omega

theorem no_buffersL (hF : HostFacts G C) : gPowBlocks (mL G C).dmem = [] := gPowBlocks_none fun h => by
  have := (tables_new (G := G) (C := C) hF).2.symm.trans h
  exact absurd this (by decide)

/-! ## All of it -/

/-- **The state at 2656.** -/
theorem at2656L (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h8 : 8 ≤ S) :
    At2656 (wrt 64) S sT 2 pE wE cellW (scW C) (zs 1024) #v[0, 0, 0, 0] #v[0, 0, 0, 0] 8#64 0 0x20003000#64 (mL G C) := by
  obtain ⟨h, e⟩ := preL (G := G) (C := C) hF hT hS h8
  have hw := (quietL (G := G) (C := C) hF S).words words_ok.2.1 (commit_pre_two hF hT hS).2.2.2.1.1 h8 (oodStartC (G := G) hF hT hS).frame
  have hno : ∀ q, ¬ InRegions [] q := fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil
  refine ⟨h, e, ⟨_, _, _, traceL⟩, ?_, ?_, ?_, ?_, commitSizes_two.of_words fun o ho => hw o ?_⟩
  · rw [traceBlocksL]
    exact (area_regs (lo := 0x200F0000) (R := 0x20100000) (rs := [(fr 536, 224)]) (by decide) (List.pairwise_singleton _ _)).regions hF (stackL hS)
  · rw [traceBlocksL]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun q h => absurd h (hno q), fun q h => absurd h (hno q), fun _ q h => absurd h (hno q),
      fun q h => absurd h (hno q), fun q h => absurd h (hno q)⟩
  · rw [traceBlocksL]
    exact lateL hF hS
  · rw [show proveCommitLoc.msg (mL G C) = proveCommitLoc.msg (mC G C) from congrArg (BitVec.ofNat 64) (hw 1832 (by decide)), msg_commit]
    decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide

theorem tablesApartL (hF : HostFacts G C) : TablesApart S 2 wE (scW C) (traceBlocks (mL G C).dmem (frameAt (mL G C) 536)) (mL G C) := by
  have h : ∀ b ∈ gPowBlocks (mL G C).dmem, False := fun b hb => by
    rw [no_buffersL hF] at hb
    exact absurd hb List.not_mem_nil
  exact ⟨fun b hb => (h b hb).elim, fun b hb => (h b hb).elim, fun b hb => (h b hb).elim, fun _ ⟨b, hb, _⟩ => (h b hb).elim⟩

theorem tables_apartL (hF : HostFacts G C) : RegionsApart [(addrOf gPowTablesLabel, 56)]
    ((rspOf (mL G C), 2888) :: traceBlocks (mL G C).dmem (frameAt (mL G C) 536)) := by
  rintro q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩
  obtain rfl := List.mem_singleton.mp hr
  rw [traceBlocksL] at hr'
  obtain rfl := List.mem_singleton.mp hr'
  have h := tables_low hF
  have h1 := (NativeRustcX64.Sym.inRange_iff (Nat.le_trans (Nat.add_le_add_left (by decide : 56 ≤ 0x4000) _) (Nat.le_trans h (by decide)))).mp hq
  have h2 := rgN (A := 0x20100000) (n := 2888) hq' (by decide)
  omega

end

end ProverAsm.Witness.TwoState

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Statement.Build.X64 (gPowTablesLabel GPowTablesAt)
open ProverAsm.Contract.Layout (DropTraceSpecNoStop TablesApart traceBlocks)
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Witness.TwoState

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The drop of the trace is placed. -/
theorem placed_dropTrace : ∃ k, Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k :=
  placedS (f := Place.Execute6.fTraceTraceTrace) (Place.Lists.in_Execute6 (List.mem_of_getElem?
    (show Place.Execute6.fns[16]? = some Place.Execute6.fTraceTraceTrace from rfl))) (by decide +kernel)

/-- Its contract. -/
theorem dropTrace_joint : DropTraceSpecNoStop (wrt 64) 112 := by
  obtain ⟨_, hk⟩ := placed_dropTrace
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩, -⟩ := contracts_joint 64
  exact ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop hk hfree (by decide)

/-- **The premises of `PreCommitPacket` hold together.** -/
theorem c501_premises : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    ProverAsm.Commit.X64.Absorb.CodePlaced ProverAsm.Commit.X64.Keep.commitCode ∧
    RuntimeContracts (wrt 64) 64 64 (scJ.tbs 0) WarmProve.cellW scJ.off ∧ DropTraceSpecNoStop (wrt 64) 112 ∧ 112 + 8 ≤ 65536 ∧
    ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ 65536 ∧ 64 + 96 ≤ 65536 ∧
    At2656 (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) #v[0, 0, 0, 0] #v[0, 0, 0, 0] 8#64 0 0x20003000#64 m ∧
    GPowTablesAt sT m.dmem ∧ TablesApart 65536 2 Two.wE scJ (traceBlocks m.dmem (frameAt m 536)) m ∧
    OffStack m 65536 (addrOf gPowTablesLabel) 56 ∧
    RegionsApart [(addrOf gPowTablesLabel, 56)] ((rspOf m, 2888) :: traceBlocks m.dmem (frameAt m 536)) ∧
    LayoutAt m.dmem (frameAt m 1896) layoutL ∧
    ∀ (σ' : RtState) (m' : MachineData), Still 65536 sT m (traceBlocks m.dmem (frameAt m 536)) σ' m' →
      (∀ i < 208, m'.dmem.get? (frameAt m (1896 + i)) = m.dmem.get? (frameAt m (1896 + i))) → LayoutAt m'.dmem (frameAt m 1896) layoutL := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨_⟩ := WarmProve.end_exists
  exact ⟨k, mL slotOf (startOf cellsAt), hk, commit_placedS, contracts_joint _, dropTrace_joint, by decide, by decide, by decide,
    at2656L factsS threadsS (Nat.le_refl _) (by decide), tablesL factsS, tablesApartL factsS,
    (stackL (Nat.le_refl _)).low_off (Nat.le_trans (Nat.add_le_add_left (by decide) _) (tables_low factsS)), tables_apartL factsS,
    layoutL_at fun _ _ => rfl, fun _ _ _ h => layoutL_at h⟩

/-- So `PreCommitPacket` speaks of a run on this host. -/
example : ∃ k m, Eventually (step1 Host.exe) (fun s => AtStop s ∨ s.pc = Host.addrOf (k + 3267)) ⟨m, Host.addrOf (k + 2656)⟩ := by
  obtain ⟨k, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := c501_premises
  exact ⟨k, m, (Deployment.C5.Target.PreCommitPacket_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14).mono fun _ h => h.imp AllocStop.atStop And.left⟩

#guard_axioms c501_premises

end ProverX64V3Clmul.Runtime.Witness.Joint
