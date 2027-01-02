module

public import ProverAsm.Witness.CommitHost
public import ProverAsm.Commit.X64.Keep.End
public import ProverAsm.Contract.Prove.CommitSizes
public import ProverAsm.Runtime.LibcWitness.HeapAlloc
import ProverAsm.Heavy

/-!
# A state after the commitment, with two threads

`commit_post_two`: `CommitPost` holds between the state `mC` of `CommitTwo.lean`, at `commit_keeping`'s start, and the
state `mPost`, for each stack of at most 65536 bytes. So `ood_entry`'s premises on the start and on the end of the
commitment hold together.

`mPost` is built: `mC`'s memory, four allocations of the library's `malloc` (`grantStep`: the evaluations and the
tables of `standard(11)`, the nodes of the tree, and the codeword's rows), their bytes, and the result's words in the frame. The codeword is
in the second arm of `CodewordAt` (tag `1`), with its rows before the deep layers, as the plan for two threads has it: its deep layers start at `1`. `commit_end_two` is the stronger end `CommitEnd` between the two states, and `commitSizes_two` the sizes at the start.

The bytes are the specification's: no code runs
here, and `mPost` is not shown to be the state in which a run of the commitment ends.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent zs storeAll LayOk holdsAt_storeAll)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (CommitPostAt CommitEnd Made BlocksApart dataBlocks codewordBlock)

@[expose] public section

/-! ## An allocation as two words -/

/-- What `malloc` writes for `n` bytes at the bump value `h`: the bump word and the block's header. -/
def grantEnts (h n : Nat) : List Ent :=
  [(0x10000000#64, 8, Commit.w (bumpNext h n)), (BitVec.ofNat 64 (h + 8), 8, Commit.w n)]

/-- The runtime's facts at the bump value `h`. -/
def HeapAt [Host] (σ : RtState) (d : DataMem) (h : Nat) : Prop :=
  HeapInv σ d h ∧ LiveApart σ d ∧ GotSlots σ d

/-! ## The state -/

/-- The committed word. -/
def wordC := committedWord 16 1 (zs 1024)

theorem wordC_eq : committedWord 16 1 (zs 1024) = wordC := rfl

attribute [irreducible] wordC

/-- The three blocks' bytes. -/
def evalBytes : List UInt8 := (nttEvals 11).flatMap K.toBytes
def tabBytes : List UInt8 := (nttTables 11).flatMap K.toBytes
def nodeBytes : List UInt8 := (cutNodes 11 0 wordC).flatMap LeanVM.Protocol.KeccakHash.digestBytes
/-- The codeword's words before the deep layers. -/
def codeRows : List K := List.ofFn (n := 2 ^ 11 * 8) fun i ↦ beforeDeepAt 11 1 1 (laneMsg (zs 1024) 1 8 (2 ^ 10)) (i.val / 8) (i.val % 8)
def rowBytes : List UInt8 := codeRows.flatMap K.toBytes

theorem rowBytes_eq : rowBytes = codeRows.flatMap K.toBytes := rfl
theorem codeRows_length : codeRows.length = 16384 := List.length_ofFn
theorem codeRows_at {r l : Nat} (hr : r < 2 ^ 11) (hl : l < 8) : codeRows.getD ((r * 8 + l) % 16384) 0 = beforeDeepAt 11 1 1 (laneMsg (zs 1024) 1 8 (2 ^ 10)) r l := by
  have h : r * 8 + l < 2 ^ 11 * 8 := by omega
  unfold codeRows
  rw [Nat.mod_eq_of_lt (show r * 8 + l < 16384 by omega), List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h, Option.getD_some]
  simp only [show (r * 8 + l) / 8 = r by omega, show (r * 8 + l) % 8 = l by omega]

theorem evalBytes_eq : evalBytes = (nttEvals 11).flatMap K.toBytes := rfl
theorem tabBytes_eq : tabBytes = (nttTables 11).flatMap K.toBytes := rfl
theorem nodeBytes_eq : nodeBytes = (cutNodes 11 0 wordC).flatMap LeanVM.Protocol.KeccakHash.digestBytes := rfl

attribute [irreducible] evalBytes tabBytes nodeBytes codeRows rowBytes

/-- The runtime's state after the four allocations. -/
def σP : RtState :=
  grant (grant (grant (grant sT (BitVec.ofNat 64 (0x10000510 + 16)) 528) (BitVec.ofNat 64 (0x10000730 + 16)) 67584)
    (BitVec.ofNat 64 (0x10010F40 + 16)) 131040) (BitVec.ofNat 64 (0x10030F30 + 16)) 131072

/-- What the allocations write. -/
def allocEnts : List Ent :=
  grantEnts 0x10000510 528 ++ (grantEnts 0x10000730 67584 ++ (grantEnts 0x10010F40 131040 ++ grantEnts 0x10030F30 131072))

/-- The blocks' bytes, the two slots that stay live, and the result: the root, the codeword, the NTT, the tree and the
row's words. -/
def resEnts : List Ent := [
  (0x10000520#64, 528, evalBytes), (0x10000740#64, 67584, tabBytes), (0x10010F50#64, 131040, nodeBytes),
  (0x20100078#64, 8, Commit.w 16), (0x201000A0#64, 8, Commit.w 0x20003000),
  (0x20100A80#64, 32, LeanVM.Protocol.KeccakHash.digestBytes (treeRoot 11 wordC)),
  (0x20100AA0#64, 8, Commit.w 1), (0x20100AA8#64, 8, Commit.w 11), (0x20100AB0#64, 8, Commit.w 8), (0x20100AB8#64, 8, Commit.w 1),
  (0x20100AC0#64, 8, Commit.w 1), (0x20100AC8#64, 8, Commit.w 14), (0x20100AD0#64, 8, Commit.w 16384),
  (0x20100AE8#64, 8, Commit.w 66), (0x20100AF0#64, 8, Commit.w 0x10000520), (0x20100AF8#64, 8, Commit.w 66),
  (0x20100B00#64, 8, Commit.w 11), (0x20100B08#64, 8, Commit.w 0x10000740), (0x20100B10#64, 8, Commit.w 11),
  (0x20100B18#64, 8, Commit.w 4095), (0x20100B20#64, 8, Commit.w 0x10010F50), (0x20100B28#64, 8, Commit.w 4095),
  (0x20100B30#64, 8, Commit.w 0), (0x20100B38#64, 8, Commit.w 2048), (0x20100B40#64, 8, Commit.w 8),
  (0x10030F40#64, 131072, rowBytes), (0x20100AD8#64, 8, Commit.w 0x10030F40), (0x20100AE0#64, 8, Commit.w 16384)]

/-- Their places. -/
def resLay : List (BitVec 64 × Nat) := [
  (0x10000520#64, 528), (0x10000740#64, 67584), (0x10010F50#64, 131040), (0x20100078#64, 8), (0x201000A0#64, 8),
  (0x20100A80#64, 32), (0x20100AA0#64, 8), (0x20100AA8#64, 8), (0x20100AB0#64, 8), (0x20100AB8#64, 8), (0x20100AC0#64, 8),
  (0x20100AC8#64, 8), (0x20100AD0#64, 8), (0x20100AE8#64, 8), (0x20100AF0#64, 8), (0x20100AF8#64, 8), (0x20100B00#64, 8),
  (0x20100B08#64, 8), (0x20100B10#64, 8), (0x20100B18#64, 8), (0x20100B20#64, 8), (0x20100B28#64, 8), (0x20100B30#64, 8),
  (0x20100B38#64, 8), (0x20100B40#64, 8), (0x10030F40#64, 131072), (0x20100AD8#64, 8), (0x20100AE0#64, 8)]

/-- Where the new memory can differ from the old one: the bump word, the heap's new part, two slots, the result. -/
def Written (q : BitVec 64) : Prop :=
  (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008) ∨ (0x10000510 ≤ q.toNat ∧ q.toNat < 0x10050F40) ∨
    (0x20100078 ≤ q.toNat ∧ q.toNat < 0x20100080) ∨ (0x201000A0 ≤ q.toNat ∧ q.toNat < 0x201000A8) ∨
    (0x20100A80 ≤ q.toNat ∧ q.toNat < 0x20100B48)

section
variable [Host] [End]

/-- The memory after the allocations. -/
def dA (G C : Label → Nat) : DataMem := storeAll (dT G C esC) allocEnts

/-- The memory after the commitment. -/
def dP3 (G C : Label → Nat) : DataMem := storeAll (dA G C) resEnts

/-- **The state after the commitment** (3673): the live registers hold their values. -/
def mPost (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100000, rbp := UInt64.ofBitVec (BitVec.ofNat 64 (frameWord (mC G C) 1696)),
            r13 := UInt64.ofBitVec (BitVec.ofNat 64 (frameWord (mC G C) 136)),
            r14 := UInt64.ofBitVec (BitVec.ofNat 64 (frameWord (mC G C) 1840)) }
  dmem := dP3 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

end

public section

/-! ## The bytes' lengths -/

theorem nodes_length : (cutNodes 11 0 wordC).length = 4095 := by
  simp only [cutNodes, List.length_flatMap, List.length_map, List.length_range]
  decide +kernel

theorem evals_length : (nttEvals 11).length = 66 := by
  simp only [nttEvals, evalRow, List.length_flatMap, List.length_map, List.length_range]
  decide +kernel

theorem length_digests (hs : List LeanVM.Protocol.Digest256) :
    (hs.flatMap LeanVM.Protocol.KeccakHash.digestBytes).length = 32 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.flatMap_cons, List.length_append, ih, ProverAsm.Commit.X64.Finish.length_digestBytes, List.length_cons]
    omega

theorem res_len : ∀ e ∈ resEnts, e.2.2.length = e.2.1 := by
  have h1 : evalBytes.length = 528 := by
    rw [evalBytes_eq, ProverAsm.Contract.Commit.length_flatMap_toBytes, evals_length]
  have h2 : tabBytes.length = 67584 := by
    rw [tabBytes_eq, ProverAsm.Contract.Commit.length_flatMap_toBytes, ProverAsm.Contract.Commit.length_nttTables]
  have h3 : nodeBytes.length = 131040 := by rw [nodeBytes_eq, length_digests, nodes_length]
  have h4 : rowBytes.length = 131072 := by
    rw [rowBytes_eq, ProverAsm.Contract.Commit.length_flatMap_toBytes, codeRows_length]
  simp only [resEnts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes, h1, h2, h3, h4,
    ProverAsm.Commit.X64.Finish.length_digestBytes, and_self]

theorem res_lay : LayOk (resEnts.map fun e ↦ (e.1, e.2.1)) := by
  rw [show resEnts.map (fun e ↦ (e.1, e.2.1)) = resLay from rfl]
  decide +kernel

/-- Each region is in one of `Written`'s parts, and off the headers. -/
theorem res_place : ∀ r ∈ resLay, (0x10000510 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10050F40) ∨
    (r.1.toNat = 0x20100078 ∧ r.2 = 8) ∨ (r.1.toNat = 0x201000A0 ∧ r.2 = 8) ∨
    (0x20100A80 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20100B48) := by decide +kernel

theorem alloc_place : ∀ e ∈ allocEnts, e.2.2.length = e.2.1 ∧ ((e.1.toNat = 0x10000000 ∧ e.2.1 = 8) ∨
    (0x10000510 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10050F40)) := by
  simp only [allocEnts, grantEnts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, NativeRustc.length_wordBytes]
  decide

theorem storeAll_append (d : DataMem) (a b : List Ent) : storeAll d (a ++ b) = storeAll (storeAll d a) b := by
  induction a generalizing d with
  | nil => rfl
  | cons e a ih => exact ih _

section
variable [Host] {G C : Label → Nat}

/-- **An allocation**, from the two words that `malloc` writes. -/
theorem HeapAt.step {σ : RtState} {d : DataMem} {h n h' : Nat} (H : HeapAt σ d h) (h0 : 0 < n) (hn : h + n ≤ 0x1fffffe0)
    (hb : bumpNext h n = h') : HeapAt (grant σ (BitVec.ofNat 64 (h + 16)) n) (storeAll d (grantEnts h n)) h' := by
  subst hb
  have hlo : 0x10000010 ≤ h := H.1.lo
  have hnext : bumpNext h n < 2 ^ 64 := by unfold bumpNext; omega
  have e8 : (BitVec.ofNat 64 (h + 8)).toNat = h + 8 := nat_ofNat (by omega)
  have hlen : ∀ e ∈ grantEnts h n, e.2.2.length = e.2.1 := by
    simp [grantEnts, NativeRustc.length_wordBytes]
  have hlay : LayOk ((grantEnts h n).map fun e ↦ (e.1, e.2.1)) := by
    unfold grantEnts
    simp only [List.map_cons, List.map_nil]
    refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · decide
      · dsimp only
        omega
    · obtain rfl := List.mem_singleton.mp hr
      refine .inl ?_
      dsimp only
      rw [e8, show (0x10000000#64).toNat = 0x10000000 by decide]
      omega
  have hh := holdsAt_storeAll (grantEnts h n) d hlen hlay
  have word : ∀ {a : BitVec 64} {v : Nat}, v < 2 ^ 64 → (a, 8, Commit.w v) ∈ grantEnts h n →
      ProverAsm.Runtime.WordAt (storeAll d (grantEnts h n)) a 8 v := fun {a v} hv hm => by
    have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat v) (hh _ hm)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this
  have A := HeapInv.alloc (m := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := {}, dmem := d }) (d := storeAll d (grantEnts h n)) H.1 H.2.1 H.2.2 h0 hn
    (word hnext List.mem_cons_self) (word (by omega) (List.mem_cons_of_mem _ List.mem_cons_self)) (fun p h1 h2 => ?_)
    (storeAll_kept _ _ fun e he => by
      rw [hlen e he]
      simp only [grantEnts, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact (show 8 ≤ 2 ^ 64 by decide))
  · exact ⟨A.2, A.1.apart, A.1.got⟩
  · refine storeAll_off fun e he => ⟨hlen e he, ?_⟩
    simp only [grantEnts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨show (0x10000000#64).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩
      dsimp only
      rw [show (0x10000000#64).toNat = 0x10000000 by decide]
      omega
    · dsimp only
      rw [e8]
      omega

variable [End]

/-! ## The memory -/

theorem heap_start (hF : HostFacts G C) : HeapAt sT (dT G C esC) 0x10000510 := by
  obtain ⟨⟨h, hi⟩, h2, h3⟩ := rtAt (es := esC) hF data_commit
  have hb : ProverAsm.Runtime.WordAt (dT G C esC) bumpW 8 0x10000510 := (alloc_ok hF).2.bump.of_agree fun i hi =>
    dT_heap data_commit fun ha => by
      have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := nat_add (A := 0x10000000) (by omega)
      unfold Area at ha
      omega
  have e : h = 0x10000510 := hi.bump.2.symm.trans hb.2
  subst e
  exact ⟨hi, h2, h3⟩

theorem heap_alloc (hF : HostFacts G C) : HeapAt σP (dA G C) 0x10050F40 := by
  have h := ((((heap_start hF).step (n := 528) (h' := 0x10000730) (by decide) (by decide) (by decide)).step (n := 67584) (h' := 0x10010F40)
    (by decide) (by decide) (by decide)).step (n := 131040) (h' := 0x10030F30) (by decide) (by decide) (by decide)).step (n := 131072)
    (h' := 0x10050F40) (by decide) (by decide) (by decide)
  unfold dA allocEnts
  rw [storeAll_append, storeAll_append, storeAll_append]
  exact h

theorem res_holds {e : Ent} (h : e ∈ resEnts) : HoldsAt (dP3 G C) e.1 e.2.2 :=
  holdsAt_storeAll resEnts _ res_len res_lay e h

theorem res_word {i : Nat} {a a' : BitVec 64} {v : Nat} (h : resEnts[i]? = some (a, 8, Commit.w v)) (hv : v < 2 ^ 64) (ha : a' = a) :
    UsizeAt (dP3 G C) a' v := ha ▸ ⟨hv, res_holds (List.mem_of_getElem? h)⟩

theorem res_nat {i : Nat} {a : BitVec 64} {v : Nat} (h : resEnts[i]? = some (a, 8, Commit.w v)) (hv : v < 2 ^ 64) :
    ProverAsm.Runtime.WordAt (dP3 G C) a 8 v := by
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat v) (res_holds (G := G) (C := C) (List.mem_of_getElem? h))
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this

omit [Host] [End] in
theorem res_at {e : Ent} (he : e ∈ resEnts) : (e.1, e.2.1) ∈ resLay :=
  show _ ∈ resEnts.map (fun e ↦ (e.1, e.2.1)) from List.mem_map.mpr ⟨e, he, rfl⟩

/-- **Off `Written` the memory is as before.** -/
theorem post_off {q : BitVec 64} (h : ¬ Written q) : (dP3 G C).get? q = (dT G C esC).get? q := by
  unfold Written at h
  refine (storeAll_off fun e he => ⟨res_len e he, ?_⟩).trans (storeAll_off fun e he => ?_)
  · have := res_place _ (res_at he)
    dsimp only at this
    omega
  · obtain ⟨h1, h2⟩ := alloc_place e he
    exact ⟨h1, by omega, by omega⟩

theorem post_kept : Kept (dT G C esC) (dP3 G C) := fun q hq =>
  storeAll_kept _ _ (fun e he => by
    rw [res_len e he]
    have := res_place _ (res_at he)
    dsimp only at this
    omega) q (storeAll_kept _ _ (fun e he => by
      obtain ⟨h1, h2⟩ := alloc_place e he
      omega) q hq)

theorem post_some {q : BitVec 64} (h : q.toNat < 0x40001000) : ((dP3 G C).get? q).isSome :=
  post_kept q (dT_some data_commit h)

/-! ## The runtime -/

omit [Host] [End] in
/-- What the runtime owns after the allocations it owned before, off the four blocks. -/
theorem own_post {q : BitVec 64} (h : σP.own q) : sT.own q ∧ ¬ (0x10000520 ≤ q.toNat ∧ q.toNat < 0x10000730) ∧
    ¬ (0x10000740 ≤ q.toNat ∧ q.toNat < 0x10010F40) ∧ ¬ (0x10010F50 ≤ q.toNat ∧ q.toNat < 0x10030F30) ∧
    ¬ (0x10030F40 ≤ q.toNat ∧ q.toNat < 0x10050F40) :=
  ⟨h.1.1.1.1, fun hq => h.1.1.1.2.1 (rgN' (A := 0x10000510 + 16) (n := 528) hq (by decide)),
    fun hq => h.1.1.2.1 (rgN' (A := 0x10000730 + 16) (n := 67584) hq (by decide)),
    fun hq => h.1.2.1 (rgN' (A := 0x10010F40 + 16) (n := 131040) hq (by decide)),
    fun hq => h.2.1 (rgN' (A := 0x10030F30 + 16) (n := 131072) hq (by decide))⟩

/-- The heap after the commitment. -/
theorem heap_post (hF : HostFacts G C) : HeapAt σP (dP3 G C) 0x10050F40 := by
  obtain ⟨hi, ⟨l1, l2, l3⟩, hg⟩ := heap_alloc (G := G) (C := C) hF
  have hoff : ∀ q, (∀ r ∈ resLay, q.toNat < r.1.toNat ∨ r.1.toNat + r.2 ≤ q.toNat) → (dP3 G C).get? q = (dA G C).get? q := fun q h =>
    storeAll_off fun e he => by
      have h1 := res_place _ (res_at he)
      have h2 := h _ (res_at he)
      dsimp only at h1 h2
      exact ⟨res_len e he, by omega, h2⟩
  have hblk : ∀ r ∈ resLay, (r.1.toNat = 0x10000520 ∧ r.2 = 528) ∨ (r.1.toNat = 0x10000740 ∧ r.2 = 67584) ∨
      (r.1.toNat = 0x10010F50 ∧ r.2 = 131040) ∨ (r.1.toNat = 0x10030F40 ∧ r.2 = 131072) ∨ 0x20000000 ≤ r.1.toNat := by decide +kernel
  refine ⟨hi.frame fun p hp => hoff p fun r hr => ?_, ⟨l1, l2, fun b hb =>
    ⟨fun i hi => storeAll_kept _ _ (fun e he => by
      rw [res_len e he]
      have := res_place _ (res_at he)
      dsimp only at this
      omega) _ ((l3 b hb).1 i hi), (l3 b hb).2⟩⟩, GotSlots.frame hg fun l hl i hi => hoff _ fun r hr => .inl ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := own_post hp
    have := (own_at h1).1
    have := hblk r hr
    omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have := hblk r hr
    rw [e, nat_add (by omega)]
    omega

/-- The runtime after the commitment. -/
theorem rt_post (hF : HostFacts G C) : RtAt (wrt 64) σP (dP3 G C) := ⟨⟨_, (heap_post hF).1⟩, (heap_post hF).2⟩

/-- The runtime after the commitment, with room for `r` more bytes. -/
theorem rt_post_room (hF : HostFacts G C) {r : Nat} (hr : 0x10050F40 + r ≤ 0x1fffffe0) : RtAt (wrtR 64 r) σP (dP3 G C) :=
  ⟨⟨_, (heap_post hF).1, hr⟩, (heap_post hF).2⟩

/-- The runtime at the start, with room for `r` more bytes. -/
theorem inv_start (hF : HostFacts G C) {r : Nat} (hr : 0x10000510 + r ≤ 0x1fffffe0) : (wrtR 64 r).Inv sT (mC G C).dmem :=
  ⟨_, (heap_start hF).1, hr⟩

omit [Host] [End] in
theorem live_post : σP.live = (0x10030F40#64, 131072) :: (0x10010F50#64, 131040) :: (0x10000740#64, 67584) :: (0x10000520#64, 528) :: sT.live := rfl

omit [End] in
theorem busy_off (hF : HostFacts G C) {q : BitVec 64} (h : Busy q) : ¬ Written q := by
  unfold Written
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := win_low hF h
    omega

theorem reads_kept (hF : HostFacts G C) (hT : ThreadFacts C) {q : BitVec 64}
    (h : PoolReads pE wE 2 cellW (scW C).tbs (scW C).off (dT G C esC) q) : (dP3 G C).get? q = (dT G C esC).get? q := by
  refine post_off (busy_off hF ?_)
  rcases h with h | ⟨i, hi, h⟩
  · exact reads_busy hF hT data_commit h
  · exact scratch_busy hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩

theorem pool_post (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σP 2 pE wE cellW (scW C) (dP3 G C) := by
  have byte : ∀ i < 2, ∀ q, TlsByte (scW C) i q →
      (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun i hi q h => by
    rcases h with h | h
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
      rw [cell_eq hT] at h
      exact local_block hT hi scratch_mem h
    · obtain ⟨l, hl, -, h⟩ := word_local h
      exact local_block hT hi hl h
  refine ProverAsm.Runtime.PoolReady.of_agree_lines (pool_readyT hF hT data_commit) ⟨rfl, rfl⟩ (rt_post hF).2.1
    (fun i hi q hq => post_some ?_) (fun q hq _ => reads_kept hF hT hq) (fun _ _ h => absurd h (Nat.lt_irrefl 0))
    (fun b hb _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))))
    (fun _ _ h => .inl (own_post h).1) (fun b hb => ?_) fun q ⟨i, _, hi, hx⟩ => post_off (by
      have := byte i hi q (.inr (.inl hx))
      unfold Written
      omega)
  · have := byte i hi q (.inr hq)
    omega
  · rw [live_post] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      have h2 := rgN (A := 0x10030F40) (n := 131072) h (by decide)
      omega
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      have h2 := rgN (A := 0x10010F50) (n := 131040) h (by decide)
      omega
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      have h2 := rgN (A := 0x10000740) (n := 67584) h (by decide)
      omega
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      have h2 := rgN (A := 0x10000520) (n := 528) h (by decide)
      omega
    · exact .inl hb

/-- The heap's new part was the runtime's. -/
theorem own_new (hF : HostFacts G C) {q : BitVec 64} (h : 0x10000510 ≤ q.toNat ∧ q.toNat < 0x10050F40) : sT.own q :=
  ((heap_start (G := G) (C := C) hF).1.free q h.1 (by
    show q.toNat < 0x20000000
    omega)).1

theorem dispatch_post {rt : Runtime} (hrt : RtAt rt σP (dP3 G C)) (hF : HostFacts G C) (hT : ThreadFacts C) :
    DispatchRt rt sT σP pE wE cellW 2 (scW C) [] (scW C).lines (mC G C) (mPost G C) := by
  refine ⟨hrt, fun b hb _ _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))), pool_post hF hT,
    fun q hq => .inl ((ProverX64V3Clmul.Runtime.poolMem_congr (fun a ha => reads_kept hF hT
      (.inl (.inl ⟨Nat.le_refl 2, .inr (.inl ha)⟩))) q).mp hq), fun i _ p h => absurd h (WarmProve.no_line (i := i)), fun b hb hn p hp => ?_, fun p hp => .inl (own_post hp).1, rfl, rfl⟩
  refine .inl (.inl (own_new hF ?_))
  rw [live_post] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · have := rgN (A := 0x10030F40) (n := 131072) hp (by decide)
    omega
  rcases List.mem_cons.mp hb with rfl | hb
  · have := rgN (A := 0x10010F50) (n := 131040) hp (by decide)
    omega
  rcases List.mem_cons.mp hb with rfl | hb
  · have := rgN (A := 0x10000740) (n := 67584) hp (by decide)
    omega
  rcases List.mem_cons.mp hb with rfl | hb
  · have := rgN (A := 0x10000520) (n := 528) hp (by decide)
    omega
  · exact absurd hb hn

/-! ## The commitment's result -/

variable {S : Nat}

/-- One of the four blocks, handed out. -/
theorem block_post (hF : HostFacts G C) (hS : S ≤ 65536) {A n : Nat} (hb : (BitVec.ofNat 64 A, n) ∈ σP.live) (h1 : 0x10000520 ≤ A)
    (h2 : A + n ≤ 0x10050F40) (h0 : 0 < n) (hown : ∀ q : BitVec 64, A ≤ q.toNat → q.toNat < A + n → ¬ σP.own q) :
    Fresh S sT σP (mC G C) (mPost G C) (BitVec.ofNat 64 A) n := by
  have hs : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  have ha : ∀ i < n, (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := fun i hi => nat_add (by omega)
  refine ⟨⟨fun i hi => post_some (by rw [ha i hi]; omega), by unfold NoWrap; rw [nat_ofNat (by omega)]; omega, fun i hi =>
    ⟨.inl (own_new (G := G) (C := C) hF (by rw [ha i hi]; omega)), hown _ (by rw [ha i hi]; omega) (by rw [ha i hi]; omega), fun h => ?_⟩⟩, hb, fun h => ?_⟩
  · have := hs.inside h
    rw [ha i hi] at this
    omega
  · have := live_at h (q := BitVec.ofNat 64 A) (rgN' ⟨Nat.le_of_eq (nat_ofNat (by omega)).symm, by rw [nat_ofNat (by omega)]; omega⟩ (by omega))
    rw [nat_ofNat (by omega)] at this
    omega

/-- The `AdditiveNttF64` of `standard(11)` in the frame. -/
theorem ntt_post : NttAt (dP3 G C) 0x20100AE8#64 0x10000520#64 0x10000740#64 11 := by
  have h1 : HoldsAt (dP3 G C) 0x10000520#64 evalBytes := res_holds (e := (0x10000520#64, 528, evalBytes)) (List.mem_of_getElem? (i := 0) rfl)
  have h2 : HoldsAt (dP3 G C) 0x10000740#64 tabBytes := res_holds (e := (0x10000740#64, 67584, tabBytes)) (List.mem_of_getElem? (i := 1) rfl)
  rw [evalBytes_eq] at h1
  rw [tabBytes_eq] at h2
  refine ⟨⟨?_, ⟨?_, h1⟩⟩, ?_, ?_, h2⟩
  · rw [evals_length]
    exact ⟨66, res_word (i := 13) (a := 0x20100AE8#64) rfl (by decide) rfl, res_word (i := 14) (a := 0x20100AF0#64) (v := 0x10000520) rfl (by decide) (by decide),
      res_word (i := 15) (a := 0x20100AF8#64) rfl (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩
  · rw [evals_length]
    unfold NoWrap
    decide
  · exact ⟨11, res_word (i := 16) (a := 0x20100B00#64) rfl (by decide) (by decide), res_word (i := 17) (a := 0x20100B08#64) (v := 0x10000740) rfl (by decide) (by decide),
      res_word (i := 18) (a := 0x20100B10#64) rfl (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩
  · rw [ProverAsm.Contract.Commit.length_nttTables]
    unfold NoWrap
    decide

/-- The codeword in the frame: its rows before the deep layers, one lane, rows of eight words. -/
theorem code_post : CodewordAt (dP3 G C) 0x20100AA0#64 11 1 8 (laneMsg (zs 1024) 1 8 (2 ^ 10)) (zs 1024) :=
  ⟨res_word (i := 7) (a := 0x20100AA8#64) rfl (by decide) (by decide), res_word (i := 8) (a := 0x20100AB0#64) rfl (by decide) (by decide),
    res_word (i := 9) (a := 0x20100AB8#64) rfl (by decide) (by decide), 1, 14, res_word (i := 10) (a := 0x20100AC0#64) rfl (by decide) (by decide),
    res_word (i := 11) (a := 0x20100AC8#64) rfl (by decide) (by decide), Nat.le_refl _, by decide,
    .inr (.inl ⟨res_word (i := 6) (a := 0x20100AA0#64) rfl (by decide) rfl, 0x10030F40#64, codeRows,
      ⟨by
        rw [codeRows_length]
        exact ⟨16384, res_word (i := 12) (a := 0x20100AD0#64) rfl (by decide) (by decide), res_word (i := 26) (a := 0x20100AD8#64) (v := 0x10030F40) rfl (by decide) (by decide),
          res_word (i := 27) (a := 0x20100AE0#64) rfl (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩,
      by rw [codeRows_length]; unfold NoWrap; decide,
      rowBytes_eq ▸ res_holds (e := (0x10030F40#64, 131072, rowBytes)) (List.mem_of_getElem? (i := 25) rfl)⟩,
      by rw [codeRows_length]; decide, ⟨11, by decide, by rw [codeRows_length]⟩,
      fun r hr l hl => by rw [codeRows_length]; exact codeRows_at hr hl⟩)⟩

/-- The plan of the commitment for two threads: the deep layers start at `1`, and the codeword has all its rows. -/
theorem backing_post : Deployment.C4.Target.DataBacking (dP3 G C) 0x20100AA0#64 2 16 1 (zs 1024) := by
  have hlen : (zs 1024).length = 1024 := List.length_replicate
  have h1 : planDeepStart 2 11 8 1 = 1 := by decide
  have h2 : planFit (2 ^ 17) 8 = 14 := by decide
  unfold Deployment.C4.Target.DataBacking Deployment.C4.Target.L0RowsBacking
  rw [hlen, show 16 - 6 + 1 = 11 from rfl, show rowWordsOf (1024 / 2 ^ (16 - 6)) = 8 by decide, h1, h2]
  exact ⟨res_word (i := 10) (a := 0x20100AC0#64) rfl (by decide) (by decide), res_word (i := 11) (a := 0x20100AC8#64) rfl (by decide) (by decide),
    .inr (.inl ⟨res_word (i := 6) (a := 0x20100AA0#64) rfl (by decide) rfl, res_word (i := 27) (a := 0x20100AE0#64) rfl (by decide) (by decide)⟩)⟩

/-- The tree in the frame. -/
theorem tree_post : CutTreeAt (dP3 G C) 0x20100B18#64 0x10010F50#64 11 0 wordC := by
  have hn : HoldsAt (dP3 G C) 0x10010F50#64 nodeBytes := res_holds (e := (0x10010F50#64, 131040, nodeBytes)) (List.mem_of_getElem? (i := 2) rfl)
  rw [nodeBytes_eq] at hn
  refine ⟨?_, ⟨?_, hn⟩,
    res_word (i := 22) (a := 0x20100B30#64) rfl (by decide) (by decide), res_word (i := 23) (a := 0x20100B38#64) (v := 2048) rfl (by decide) (by decide)⟩
  · rw [nodes_length]
    exact ⟨4095, res_word (i := 19) (a := 0x20100B18#64) rfl (by decide) rfl, res_word (i := 20) (a := 0x20100B20#64) (v := 0x10010F50) rfl (by decide) (by decide),
      res_word (i := 21) (a := 0x20100B28#64) rfl (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩
  · rw [nodes_length]
    unfold NoWrap
    decide

theorem root_post : DigestsAt (dP3 G C) 0x20100A80#64 [treeRoot 11 wordC] := by
  refine ⟨show NoWrap 0x20100A80#64 32 by unfold NoWrap; decide, ?_⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact res_holds (e := (0x20100A80#64, 32, _)) (List.mem_of_getElem? (i := 5) rfl)

/-- What the commitment may change holds `Written`. -/
theorem written_ok (hF : HostFacts G C) {q : BitVec 64} (hw : Written q) : DispatchMem S sT pE wE 2 (scW C) (mC G C) q ∨
    InRegions [(0x20100A80#64, 32), (0x20100AE8#64, 48), (0x20100AA0#64, 72), (0x20100B40#64, 8), (0x20100B18#64, 40)] q ∨
    ((0x20100078 ≤ q.toNat ∧ q.toNat < 0x20100080) ∨ (0x201000A0 ≤ q.toNat ∧ q.toNat < 0x201000A8)) := by
  have reg : ∀ {A n : Nat}, A ≤ q.toNat ∧ q.toNat < A + n → A + n < 2 ^ 64 → InRange (BitVec.ofNat 64 A) n q := fun h h' => rgN' h h'
  rcases hw with hw | hw | hw | hw | hw
  · refine .inl (.inr (.inl ?_))
    have := (heap_start (G := G) (C := C) hF).1.ownBump (q.toNat - 0x10000000) (by omega)
    rwa [show bumpW + BitVec.ofNat 64 (q.toNat - 0x10000000) = q from BitVec.eq_of_toNat_eq (by
      rw [show bumpW = BitVec.ofNat 64 0x10000000 from rfl, nat_add (by omega)]
      omega)] at this
  · exact .inl (.inr (.inl (own_new (G := G) (C := C) hF hw)))
  · exact .inr (.inr (.inl hw))
  · exact .inr (.inr (.inr hw))
  · refine .inr (.inl ?_)
    have h : (0x20100A80 ≤ q.toNat ∧ q.toNat < 0x20100A80 + 32) ∨ (0x20100AE8 ≤ q.toNat ∧ q.toNat < 0x20100AE8 + 48) ∨
        (0x20100AA0 ≤ q.toNat ∧ q.toNat < 0x20100AA0 + 72) ∨ (0x20100B40 ≤ q.toNat ∧ q.toNat < 0x20100B40 + 8) ∨
        (0x20100B18 ≤ q.toNat ∧ q.toNat < 0x20100B18 + 40) := by omega
    rcases h with h | h | h | h | h
    · exact ⟨_, List.mem_cons_self, reg h (by decide)⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, reg h (by decide)⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), reg h (by decide)⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), reg h (by decide)⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), reg h (by decide)⟩

/-- **`CommitPostAt` holds between `mC` and `mPost`**, for a runtime whose invariant holds at the end. -/
theorem commit_post_at {rt : Runtime} (hrt : RtAt rt σP (dP3 G C)) (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    CommitPostAt rt S sT σP 2 pE wE cellW (scW C) proveCommitLoc (zs 1024) 0x10000520#64 0x10000740#64 0x10010F50#64 (mC G C) (mPost G C) := by
  obtain ⟨hlog, hrate, -⟩ := commit_sizes (G := G) (C := C)
  have w1992 : frameWord (mC G C) 1992 = 16 := hlog
  have w1832 : frameWord (mC G C) 1832 = 0x20003000 := word_commit (k := 1832) (v := 0x20003000) (hold_commit 3 (by decide))
  have hlen : (zs 1024).length = 1024 := List.length_replicate
  have hcut : cutOf 11 = 0 := by decide
  have at_ : ∀ k, frameAt (mC G C) k = 0x20100000#64 + BitVec.ofNat 64 k := fun _ => rfl
  have aRoot : proveCommitLoc.root (mC G C) = 0x20100A80#64 := (at_ 2688).trans (by decide)
  have aNtt : proveCommitLoc.ntt (mC G C) = 0x20100AE8#64 := (at_ 2792).trans (by decide)
  have aCode : proveCommitLoc.codeword (mC G C) = 0x20100AA0#64 := (at_ 2720).trans (by decide)
  have aRow : proveCommitLoc.rowWords (mC G C) = 0x20100B40#64 := (at_ 2880).trans (by decide)
  have aTree : proveCommitLoc.tree (mC G C) = 0x20100B18#64 := (at_ 2840).trans (by decide)
  have a120 : frameAt (mC G C) 120 = 0x20100078#64 := (at_ 120).trans (by decide)
  have a160 : frameAt (mC G C) 160 = 0x201000A0#64 := (at_ 160).trans (by decide)
  have hres : proveCommitLoc.results (mC G C) =
      [(0x20100A80#64, 32), (0x20100AE8#64, 48), (0x20100AA0#64, 72), (0x20100B40#64, 8), (0x20100B18#64, 40)] := by
    unfold CommitLoc.results
    rw [aRoot, aNtt, aCode, aRow, aTree]
  have hslots : proveCommitLoc.slots (mC G C) = [(0x20100078#64, 8, 16), (0x201000A0#64, 8, 0x20003000)] := by
    show [(frameAt (mC G C) 120, 8, frameWord (mC G C) 1992), (frameAt (mC G C) 160, 8, frameWord (mC G C) 1832)] = _
    rw [a120, a160, w1992, w1832]
  have hfr1 : (0x20100078#64, 8) ∈ proveCommitLoc.frame (mC G C) :=
    a120 ▸ List.mem_map.mpr ⟨(120, 8), by decide, rfl⟩
  have hfr2 : (0x201000A0#64, 8) ∈ proveCommitLoc.frame (mC G C) :=
    a160 ▸ List.mem_map.mpr ⟨(160, 8), by decide, rfl⟩
  have fr1 := block_post (G := G) (C := C) hF hS (A := 0x10000520) (n := 528)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by decide) (by decide) (by decide)
    fun q h1 h2 ho => (own_post ho).2.1 ⟨h1, h2⟩
  have fr2 := block_post (G := G) (C := C) hF hS (A := 0x10000740) (n := 67584)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) (by decide) (by decide)
    fun q h1 h2 ho => (own_post ho).2.2.1 ⟨h1, h2⟩
  have fr3 := block_post (G := G) (C := C) hF hS (A := 0x10010F50) (n := 131040)
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide) (by decide) fun q h1 h2 ho => (own_post ho).2.2.2.1 ⟨h1, h2⟩
  have fr4 := block_post (G := G) (C := C) hF hS (A := 0x10030F40) (n := 131072)
    List.mem_cons_self (by decide) (by decide) (by decide) fun q h1 h2 ho => (own_post ho).2.2.2.2 ⟨h1, h2⟩
  unfold CommitPostAt
  dsimp only
  rw [hlog, hrate, hlen, aRoot, aNtt, aCode, aRow, aTree, hres, hslots, show 16 - 6 + 1 = 11 from rfl,
    show rowWordsOf (1024 / 2 ^ (16 - 6)) = 8 by decide, show 1024 / 2 ^ (16 - 6) = 1 by decide, show 16 - 6 = 10 from rfl, hcut, wordC_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, fun b hb => ?_, ?_, ?_, 131040, ?_, ?_⟩
  · as_aux_lemma => exact (show rspOf (mPost G C) = 0x20100000#64 from rfl).trans (show rspOf (mC G C) = 0x20100000#64 from rfl).symm
  · as_aux_lemma =>
    intro r hr
    simp only [proveCommitLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  · as_aux_lemma =>
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact res_nat (i := 3) (a := 0x20100078#64) rfl (by decide)
    · exact res_nat (i := 4) (a := 0x201000A0#64) rfl (by decide)
  · as_aux_lemma => exact ⟨(scW C).lines, dispatch_post hrt hF hT⟩
  · as_aux_lemma => exact fun p _ h => post_kept p h
  · as_aux_lemma =>
    refine post_off fun hw => hq ?_
    rcases written_ok (S := S) hF hw with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, hfr1, rgN' (A := 0x20100078) (n := 8) h (by decide)⟩)
    · exact .inr (.inr ⟨_, hfr2, rgN' (A := 0x201000A0) (n := 8) h (by decide)⟩)
  · as_aux_lemma => exact root_post
  · as_aux_lemma => exact ntt_post
  · as_aux_lemma =>
    rw [evals_length]
    exact fr1
  · as_aux_lemma => exact fr2
  · as_aux_lemma => exact code_post
  · as_aux_lemma =>
    have hb : b ∈ (CodewordBuf (dP3 G C) 0x20100AA0#64).toList := hb
    rw [CodewordBuf, (res_nat (i := 6) (a := 0x20100AA0#64) (v := 1) rfl (by decide)).2, ite_eq_right (by decide),
      (by decide : off 0x20100AA0#64 56 = 0x20100AD8#64), (by decide : off 0x20100AA0#64 64 = 0x20100AE0#64),
      (res_nat (i := 26) (a := 0x20100AD8#64) (v := 0x10030F40) rfl (by decide)).2, (res_nat (i := 27) (a := 0x20100AE0#64) (v := 16384) rfl (by decide)).2] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨131072, by decide, fr4⟩
  · as_aux_lemma => exact res_word (i := 24) (a := 0x20100B40#64) (v := 8) rfl (by decide) rfl
  · as_aux_lemma => exact tree_post
  · as_aux_lemma =>
    rw [nodes_length]
  · as_aux_lemma =>
    exact ⟨⟨fr3.1.1, fr3.1.2.1, fun i hi => ⟨(fr3.1.2.2 i hi).1.elim (fun h => .inl h) fun h => h.elim (fun h => .inr (.inl h)) False.elim,
      (fr3.1.2.2 i hi).2⟩⟩, fr3.2.1, .inl fr3.2.2⟩

/-- **`CommitPost` holds between `mC` and `mPost`.** -/
theorem commit_post_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    CommitPost (wrt 64) S sT 2 pE wE cellW (scW C) proveCommitLoc (zs 1024) (mC G C) (mPost G C) :=
  ⟨_, _, _, _, commit_post_at (rt_post hF) hF hT hS⟩

/-- The blocks of the `ProverData`: the table's two, the tree's nodes, and the codeword's rows. -/
theorem blocks_post : dataBlocks ⟨0x10000520#64, 0x10000740#64, 0x10010F50#64⟩ (dP3 G C) (frameAt (mC G C) 2720) =
    [(0x10000520#64, 528), (0x10000740#64, 67584), (0x10010F50#64, 131040), (0x10030F40#64, 131072)] := by
  have at_ : ∀ k, off (frameAt (mC G C) 2720) k = 0x20100000#64 + BitVec.ofNat 64 2720 + BitVec.ofNat 64 k := fun _ => rfl
  unfold dataBlocks codewordBlock
  have h0 : frameAt (mC G C) 2720 = 0x20100AA0#64 := (rfl : _ = 0x20100000#64 + BitVec.ofNat 64 2720).trans (by decide)
  rw [(at_ 72).trans (by decide : _ = 0x20100AE8#64),
    (at_ 96).trans (by decide : _ = 0x20100B00#64), (at_ 120).trans (by decide : _ = 0x20100B18#64), (at_ 56).trans (by decide : _ = 0x20100AD8#64),
    (at_ 48).trans (by decide : _ = 0x20100AD0#64), h0, (res_nat (i := 6) (a := 0x20100AA0#64) (v := 1) rfl (by decide)).2, ite_eq_right (by decide),
    (res_nat (i := 26) (a := 0x20100AD8#64) (v := 0x10030F40) rfl (by decide)).2, (res_nat (i := 12) (a := 0x20100AD0#64) (v := 16384) rfl (by decide)).2,
    (res_nat (i := 13) (a := 0x20100AE8#64) (v := 66) rfl (by decide)).2, (res_nat (i := 16) (a := 0x20100B00#64) (v := 11) rfl (by decide)).2,
    (res_nat (i := 19) (a := 0x20100B18#64) (v := 4095) rfl (by decide)).2]
  rfl

/-- **`CommitEnd` holds between `mC` and `mPost`**: `CommitPost`, the four blocks made by the commitment and apart, the hole left alone, and the plan. -/
theorem commit_end_two {rt : Runtime} (hrt : RtAt rt σP (dP3 G C)) (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    CommitEnd rt S sT 2 pE wE cellW (scW C) (zs 1024) (mC G C) (mPost G C) := by
  refine ⟨_, (scW C).lines, _, _, _, commit_post_at hrt hF hT hS, dispatch_post hrt hF hT, ?_, ?_, fun p hp h => ?_, ?_⟩
  · rw [show (mPost G C).dmem = dP3 G C from rfl, blocks_post]
    have made : ∀ A n, (BitVec.ofNat 64 A, n) ∈ σP.live → 0x10000510 ≤ A → A + n ≤ 0x10050F40 →
        Made sT σP 2 (scW C) (scW C).lines (mC G C) (BitVec.ofNat 64 A, n) := fun A n hb h1 h2 =>
      ⟨hb, fun i _ p h => absurd h (WarmProve.no_line (i := i)), fun p hp => .inl (own_new hF (by
        have := rgN (A := A) (n := n) hp (by omega)
        omega))⟩
    intro b hb _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact made 0x10000520 528 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by decide) (by decide)
    · exact made 0x10000740 67584 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) (by decide)
    · exact made 0x10010F50 131040 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
    · exact made 0x10030F40 131072 List.mem_cons_self (by decide) (by decide)
  · rw [show (mPost G C).dmem = dP3 G C from rfl, blocks_post]
    unfold BlocksApart Apart
    decide
  · have h62 : 2 ^ 62 ≤ p.toNat := hp.1
    have e : (dP3 G C).get? p = (dT G C esC).get? p := post_off (by unfold Written; omega)
    show ((dP3 G C).get? p).isNone
    rw [e]
    exact h
  · obtain ⟨hlog, hrate, -⟩ := commit_sizes (G := G) (C := C)
    have h0 : frameAt (mC G C) 2720 = 0x20100AA0#64 := (rfl : _ = 0x20100000#64 + BitVec.ofNat 64 2720).trans (by decide)
    rw [hlog, hrate, h0]
    exact backing_post

/-- The rate at the start is at most `4`: it is `1`. -/
theorem commitRate_two : proveCommitLoc.rate (mC G C) ≤ 4 := by
  have h : frameWord (mC G C) 136 = 1 := word_commit (hold_commit 1 (by decide))
  show frameWord (mC G C) 136 ≤ 4
  omega

/-- **The sizes at the start**: 1024 words, `log_n` 16, one lane block. -/
theorem commitSizes_two : ProverAsm.Contract.Prove.CommitSizes (zs 1024) (mC G C) := by
  have h1 : frameWord (mC G C) 1840 = 1024 := word_commit (k := 1840) (v := 1024) (hold_commit 4 (by decide))
  have h2 : frameWord (mC G C) 1992 = 16 := word_commit (k := 1992) (v := 16) (hold_commit 5 (by decide))
  have h3 : frameWord (mC G C) 2000 = 1 := word_commit (k := 2000) (v := 1) (hold_commit 6 (by decide))
  have hl : (zs 1024).length = 1024 := List.length_replicate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, hl] <;> decide

end

end

#guard_axioms commit_post_two
#guard_axioms commit_end_two

end ProverAsm.Witness.TwoState
