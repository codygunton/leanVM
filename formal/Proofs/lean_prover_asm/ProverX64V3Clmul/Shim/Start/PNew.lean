module

public import ProverX64V3Clmul.Shim.Start.TailWalk
public import ProverX64V3Clmul.Shim.Start.KitB
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# `start`'s phase H: `Program::new` and the return

From `h669` (`.LBB19_133`, before `Program::new`): the compiled program built in the frame
(`480(%rsp)`), `Program::new` called on it, its program copied into the slot and returned, or its
failure (`BAD_PROGRAM`) after the witness's drop.

- `MapOk.hintsAt`: the hint map's entries in its buckets' order (`HintsAt`, which `Program::new`'s
  precondition reads), a permutation of the entries it holds.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverAsm.Model.Shim (Leads start fail programNew)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.Commit.X64 (OffStack RegionsApart)
open ProverAsm.Statement.TranscriptTier (InRegions)

set_option linter.unusedSectionVars false

set_option Elab.async false

@[expose] public section

section
variable [Host] {c : SC}

omit [Host] in
/-- In a list of pairs with distinct keys, a member's key looks up its value. -/
theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {e : α × β}, (l.map (·.1)).Nodup → e ∈ l → l.lookup e.1 = some e.2
  | [], _, _, he => absurd he List.not_mem_nil
  | x :: l, e, hnd, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he
    · simp [List.lookup]
    · have hne : (e.1 == x.1) = false := by
        refine beq_false_of_ne fun h ↦ hnd.1 ?_
        rw [← h]
        exact List.mem_map_of_mem he
      simp only [List.lookup, hne]
      exact lookup_of_mem_nodup hnd.2 he

omit [Host] in
/-- A table's full buckets by index, as `Repr.fullIdx` reads its control bytes. -/
theorem fullIdx_eq [Kraken.Labels] {d : DataMem} {a ctrl : BitVec 64}
    {t : ProverAsm.Runtime.HashTable.RawTable UInt32 VecWords}
    (hraw : ProverAsm.Runtime.HashTable.RawTableAtBy 32 hintE d a ctrl t) :
    Repr.fullIdx d ctrl.toNat t.mask = (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i) := by
  unfold Repr.fullIdx
  refine List.filter_congr fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  have hb : DecodeOp.byteAt d (BitVec.ofNat 64 ctrl.toNat) i = (t.ctrl i).toNat := by
    unfold DecodeOp.byteAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      hraw.ctrlBytes i (by unfold ProverAsm.Runtime.HashTable.ctrlLen; omega)]
    rfl
  rw [hb]

omit [Host] in
/-- **The hint map's entries in its buckets' order** (`HintsAt`, which `Program::new`'s
precondition reads): a permutation `hs` of the entries `byPc` it holds (`MapOk`), its buckets data
memory. -/
theorem MapOk.hintsAt [Kraken.Labels] {d : DataMem} {a : BitVec 64}
    {byPc : List (Nat × List RHint)} (h : MapOk c d a byPc)
    (hmap : fieldOf d a 1 ≠ 0 → ∀ i ≤ fieldOf d a 1, Mapped d (Repr.bucketAt (fieldOf d a 0) i) 32) :
    ∃ hs, hs.Perm byPc ∧ Repr.HintsAt d (fieldOf d a 0) (fieldOf d a 1) (fieldOf d a 3) hs := by
  by_cases hm : fieldOf d a 1 = 0
  · obtain ⟨rfl, h3⟩ := h.2 hm
    exact ⟨[], List.Perm.refl _, fun _ ↦ ⟨rfl, h3⟩, fun h' ↦ absurd hm h'⟩
  have hmap' := hmap hm
  obtain ⟨ctrl, t, mp, hraw, hrep, -, hitems, hnd, -, hfull⟩ := h.1 hm
  have h0 : fieldOf d a 0 = ctrl.toNat := by
    rw [← hraw.ptr.2]
    unfold fieldOf
    simp
  have h1 : fieldOf d a 1 = t.mask := hraw.mask.2
  have h3 : fieldOf d a 3 = t.items := hraw.items.2
  rw [h0, h1] at hmap'
  rw [h0, h1, h3]
  rw [h1] at hm
  -- The entry of each full bucket: its key and the list `byPc` gives that key.
  let ent : Nat → Nat × List RHint := fun i ↦ ((t.key i).toNat, (byPc.lookup (t.key i).toNat).getD [])
  have hent : ∀ i ≤ t.mask, t.Full i → ∃ e ∈ byPc, ent i = e ∧ (t.val i).2.2 = e.2.length ∧
      Repr.VecBody d 40 8 (Repr.RHintAt d) (t.val i).1 (t.val i).2.1 e.2 := by
    intro i hi hf
    obtain ⟨e, he, hk, hl, hv⟩ := hfull i hi hf
    refine ⟨e, he, ?_, hl, hv⟩
    have hlk : byPc.lookup e.1 = some e.2 := lookup_of_mem_nodup hnd he
    simp only [ent, hk, hlk, Option.getD_some]
  let F := Repr.fullIdx d ctrl.toNat t.mask
  have hF : F = (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i) := fullIdx_eq hraw
  have hFmem : ∀ i ∈ F, i ≤ t.mask ∧ t.Full i := fun i hi ↦ by
    rw [hF, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨by omega, hi.2⟩
  have hFlen : F.length = t.items := by
    rw [hF, hrep.items]
    rfl
  refine ⟨F.map ent, ?_, fun h' ↦ absurd h' hm, fun _ ↦ ⟨?_, hFlen, by rw [List.length_map, hFlen], ?_⟩⟩
  · -- Distinct full buckets hold distinct keys; as many full buckets as entries.
    have hsub : F.map ent ⊆ byPc := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hi1, hi2⟩ := hFmem i hi
      obtain ⟨e, he, hee, -⟩ := hent i hi1 hi2
      rw [hee]
      exact he
    have hndF : (F.map ent).Nodup := by
      refine List.Nodup.map_on (fun i hi i' hi' he ↦ ?_) (by rw [hF]; exact (List.nodup_range).filter _)
      obtain ⟨hi1, hi2⟩ := hFmem i hi
      obtain ⟨hi1', hi2'⟩ := hFmem i' hi'
      have hk : (t.key i).toNat = (t.key i').toNat := congrArg Prod.fst he
      exact hrep.uniq i hi1 i' hi1' hi2 hi2' (UInt32.toNat_inj.mp hk)
    refine (List.subperm_of_subset hndF hsub).perm_of_length_le ?_
    rw [List.length_map, hFlen, hitems]
  · intro j hj
    have hlt : t.mask + 1 ≤ ProverAsm.Runtime.HashTable.ctrlLen t.mask := by
      unfold ProverAsm.Runtime.HashTable.ctrlLen; omega
    have := hraw.ctrlBytes j (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, this]
    rfl
  · intro k hk
    rw [List.length_map] at hk
    have hiF : F.getD k 0 ∈ F := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    obtain ⟨hi1, hi2⟩ := hFmem _ hiF
    obtain ⟨e, -, hee, hl, hv⟩ := hent _ hi1 hi2
    have hget : (F.map ent)[k] = e := by
      rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hk]
      exact hee
    obtain ⟨hku, hv0, hv1, hv2⟩ := hraw.elems _ hi1 hi2
    have hb : Repr.bucketAt ctrl.toNat (F.getD k 0) =
        ProverAsm.Runtime.HashTable.bucketAt ctrl 32 (F.getD k 0) := by
      unfold Repr.bucketAt ProverAsm.Runtime.HashTable.bucketAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hm32 := hmap' _ hi1
    rw [hget, hb]
    rw [hb] at hm32
    set b := ProverAsm.Runtime.HashTable.bucketAt ctrl 32 (F.getD k 0)
    have hw : ∀ o, b + 8#64 + BitVec.ofNat 64 (8 * o) = b + BitVec.ofNat 64 (8 + 8 * o) := fun o ↦ by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    refine ⟨hm32, ?_, ?_⟩
    · rw [hku, ← hee]
    unfold Repr.VecIn
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm32 _ (by omega)
    · show ProverAsm.Runtime.wordOf d (b + BitVec.ofNat 64 (8 + 16)) 8 = e.2.length
      rw [← hl, ← hv2]
      unfold fieldOf
      rw [hw 2]
    · have e1 : DecodeOp.u64At d b 8 = (t.val (F.getD k 0)).1 := by
        rw [← hv0]
        unfold fieldOf DecodeOp.u64At
        rw [hw 0]
      have e2 : DecodeOp.u64At d b (8 + 8) = (t.val (F.getD k 0)).2.1 := by
        rw [← hv1]
        unfold fieldOf DecodeOp.u64At
        rw [hw 1]
      rw [e1, e2]
      exact hv

end

/-! ## The model: `Program::new` reads no oracle and fails only with `BAD_PROGRAM` -/

section
open ProverAsm.Model.Shim

/-- A decoder computation that neither reads nor consumes the allocation oracle. -/
def NoOracle {α : Type} (x : Dec α) : Prop := ∀ o, x o = (x []).map fun p ↦ (p.1, o)

/-- A decoder computation whose only failure is `BAD_PROGRAM`. -/
def FailsBad {α : Type} (x : Dec α) : Prop := ∀ o e, x o = .error e → e = badProgram

theorem NoOracle.pure {α : Type} (a : α) : NoOracle (Pure.pure a : Dec α) := fun _ ↦ rfl

theorem NoOracle.fail {α : Type} (s : Nat) : NoOracle (fail s : Dec α) := fun _ ↦ rfl

theorem NoOracle.bind {α β : Type} {x : Dec α} {f : α → Dec β} (hx : NoOracle x)
    (hf : ∀ a, NoOracle (f a)) : NoOracle (x >>= f) := by
  intro o
  show StateT.bind x f o = (StateT.bind x f []).map _
  simp only [StateT.bind]
  rw [hx o]
  cases x [] with
  | error e => rfl
  | ok p =>
    obtain ⟨a, s⟩ := p
    show f a o = (f a s).map _
    rw [hf a o, hf a s]
    cases f a [] <;> rfl

theorem NoOracle.mapM {α β : Type} {f : α → Dec β} (hf : ∀ a, NoOracle (f a)) :
    ∀ l : List α, NoOracle (l.mapM f)
  | [] => NoOracle.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b ↦ (NoOracle.mapM hf l).bind fun bs ↦ NoOracle.pure _

theorem FailsBad.pure {α : Type} (a : α) : FailsBad (Pure.pure a : Dec α) := fun _ _ h ↦ by cases h

theorem FailsBad.fail {α : Type} : FailsBad (fail badProgram : Dec α) := fun _ _ h ↦ by
  cases h
  rfl

theorem FailsBad.bind {α β : Type} {x : Dec α} {f : α → Dec β} (hx : FailsBad x)
    (hf : ∀ a, FailsBad (f a)) : FailsBad (x >>= f) := by
  intro o e h
  change StateT.bind x f o = _ at h
  simp only [StateT.bind] at h
  cases hxo : x o with
  | error e' =>
    rw [hxo] at h
    cases h
    exact hx o _ hxo
  | ok p =>
    obtain ⟨a, s⟩ := p
    rw [hxo] at h
    exact hf a s e h

theorem FailsBad.mapM {α β : Type} {f : α → Dec β} (hf : ∀ a, FailsBad (f a)) :
    ∀ l : List α, FailsBad (l.mapM f)
  | [] => FailsBad.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b ↦ (FailsBad.mapM hf l).bind fun bs ↦ FailsBad.pure _

theorem programNew_noOracle (prog : List Op) : NoOracle (programNew prog) := by
  unfold programNew encodeAll
  refine (NoOracle.mapM (fun op ↦ ?_) prog).bind fun t ↦ ?_
  · split
    · exact NoOracle.pure _
    · exact NoOracle.fail _
  · dsimp only
    split
    · exact NoOracle.pure _
    · exact NoOracle.fail _

theorem programNew_failsBad (prog : List Op) : FailsBad (programNew prog) := by
  unfold programNew encodeAll
  refine (FailsBad.mapM (fun op ↦ ?_) prog).bind fun t ↦ ?_
  · split
    · exact FailsBad.pure _
    · exact FailsBad.fail
  · dsimp only
    split
    · exact FailsBad.pure _
    · exact FailsBad.fail

/-- `Program::new` on any oracle, its result `programNewE`. -/
theorem programNew_run (prog : List Op) (o : List Bool) :
    programNew prog o = (ProgramNew.programNewE prog).map (·, o) := by
  rw [programNew_noOracle prog o]
  unfold ProgramNew.programNewE
  show _ = (((·.1) <$> programNew prog []) : Except Nat (Array Nat)).map _
  cases programNew prog [] <;> rfl

/-- `Program::new`'s only failure is `BAD_PROGRAM`. -/
theorem programNewE_error {prog : List Op} {e : Nat} (h : ProgramNew.programNewE prog = .error e) :
    e = badProgram := by
  refine programNew_failsBad prog [] e ?_
  rw [programNew_run, h]
  rfl

end

section

/-- **`start` on `Program::new`'s success**: the program. -/
theorem start_ok {c : SC} {o : List Bool} {prog : List Op} {byPc : List (Nat × List RHint)}
    {w : List (String × List (List E))} {stacked : Array Nat}
    (hlead : Leads (start c.hd c.ct) o (restPN c.hd prog byPc w c.hd.mainFrame))
    (h : ProgramNew.programNewE prog = .ok stacked) :
    start c.hd c.ct o = .ok (⟨⟨prog, byPc, c.hd.mainFrame, w,
      (ProverAsm.Model.Shim.eOf (c.hd.publicInput.take 3),
        ProverAsm.Model.Shim.eOf (c.hd.publicInput.drop 3))⟩, stacked⟩, []) := by
  have := hlead []
  rw [List.append_nil] at this
  rw [this]
  unfold restPN
  show StateT.bind (programNew prog) _ [] = _
  simp only [StateT.bind]
  rw [programNew_run, h]
  rfl

/-- **`start` on `Program::new`'s failure**: `BAD_PROGRAM`. -/
theorem start_bad {c : SC} {o : List Bool} {prog : List Op} {byPc : List (Nat × List RHint)}
    {w : List (String × List (List E))} {e : Nat}
    (hlead : Leads (start c.hd c.ct) o (restPN c.hd prog byPc w c.hd.mainFrame))
    (h : ProgramNew.programNewE prog = .error e) :
    Leads (start c.hd c.ct) o (fail ProverAsm.Model.Shim.badProgram) := by
  intro rest
  rw [hlead rest]
  unfold restPN
  show StateT.bind (programNew prog) _ rest = _
  simp only [StateT.bind]
  rw [programNew_run, h, programNewE_error h]
  rfl

end

/-! ## A `Program`'s blocks: `programBlocks` (the drop's layout) and `progBlocks` (the bytes') -/

section
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At byteAt)

/-- A word of bytes held in memory: the memory's word. -/
theorem bsWord_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {o n : Nat} (hon : o + n ≤ bs.length) :
    Repr.bsWord bs o n = ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) n := by
  unfold Repr.bsWord ProverAsm.Runtime.wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [Repr.addr_add, h (o + i) (by omega), Option.getD_some, List.getD_eq_getElem _ _ (by omega)]

/-- Field `k` from byte `o` of a value whose bytes memory holds. -/
theorem fieldOf_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {o k : Nat} (hk : o + 8 * k + 8 ≤ bs.length) :
    fieldOf d (a + BitVec.ofNat 64 o) k = Repr.bsWord bs (o + 8 * k) 8 := by
  rw [bsWord_of_bytes h hk]
  unfold fieldOf
  rw [Repr.addr_add]

theorem rhintBlocks_bridge (d : DataMem) (e : BitVec 64) :
    ProverAsm.Model.End.rhintBlocks d e = Repr.rhintBlocks d e := by
  unfold ProverAsm.Model.End.rhintBlocks Repr.rhintBlocks
  rw [u32_zero]
  rfl

theorem bucketBlocks_bridge (d : DataMem) (b : BitVec 64) :
    ProverAsm.Model.End.bucketBlocks d b = Repr.bucketBlocks d b := by
  have hr : ProverAsm.Model.End.rhintBlocks d = Repr.rhintBlocks d := funext (rhintBlocks_bridge d)
  unfold ProverAsm.Model.End.bucketBlocks Repr.bucketBlocks
  rw [hr]
  rfl

/-- **The hint map's blocks**, the drop's (at an address) and the bytes' (its words). -/
theorem hintsBlocks_bridge (d : DataMem) (h : BitVec 64) :
    ProverAsm.Model.End.hintsBlocks d h =
      Repr.hintsBlocks d (fieldOf d h 0) (fieldOf d h 1) (fieldOf d h 3) := by
  have hb : ProverAsm.Model.End.bucketBlocks d = Repr.bucketBlocks d := funext (bucketBlocks_bridge d)
  unfold ProverAsm.Model.End.hintsBlocks Repr.hintsBlocks
  rw [hb]
  rfl

/-- **`bytecode.blocks`' blocks**, the drop's (at an address) and the bytes' (its words). -/
theorem bytecodeBlocks_bridge (d : DataMem) (v : BitVec 64) :
    ProverAsm.Model.End.bytecodeBlocks d v =
      Repr.bytecodeBlocks d (fieldOf d v 0) (fieldOf d v 1) (fieldOf d v 2) := rfl

/-- **A `Program`'s blocks from its bytes** (`programBlocks`, `progBlocks`), its empty
`fn_ranges` and `src_lines`. -/
theorem programBlocks_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hlen : bs.length = 216) (h3 : Repr.bsWord bs 24 8 = 0) (h5 : Repr.bsWord bs 40 8 = 0)
    (h6 : Repr.bsWord bs 48 8 = 0) : programBlocks d a = Repr.progBlocks bs d := by
  have hf : ∀ o k, o + 8 * k + 8 ≤ 216 → fieldOf d (a + BitVec.ofNat 64 o) k =
      Repr.bsWord bs (o + 8 * k) 8 := fun o k hk ↦ fieldOf_bytes h (by omega)
  have hf0 : ∀ k, 8 * k + 8 ≤ 216 → fieldOf d a k = Repr.bsWord bs (8 * k) 8 := fun k hk ↦ by
    have := hf 0 k (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add] at this
  unfold programBlocks Repr.progBlocks Repr.compiledBlocks Repr.stackedBlocks
  rw [hintsBlocks_bridge, bytecodeBlocks_bridge, hf 72 0 (by omega), hf 72 1 (by omega),
    hf 72 3 (by omega), hf 152 0 (by omega), hf 152 1 (by omega), hf 152 2 (by omega),
    hf0 0 (by omega), hf0 1 (by omega), hf0 3 (by omega), hf0 4 (by omega), hf0 5 (by omega),
    hf0 6 (by omega), hf0 7 (by omega), hf0 16 (by omega), hf0 17 (by omega)]
  have hv0 : ∀ s p, vecBlock s 0 p = [] := fun _ _ ↦ by simp [vecBlock]
  have ha0 : ∀ s p (f : BitVec 64 → List HeapBlock), ProverAsm.Model.End.arrayBlocks s p 0 f = [] :=
    fun _ _ _ ↦ rfl
  simp only [Nat.reduceMul, Nat.reduceAdd, h3, h5, h6, hv0, ha0, List.append_nil,
    List.append_assoc]

end

/-! ## The compiled program and `bytecode.blocks` in other memory -/

section
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At byteAt)

theorem arrayBlocksR_congr {size ptr n : Nat} {f g : BitVec 64 → List HeapBlock}
    (h : ∀ j < n, f (Repr.elemAddr ptr size j) = g (Repr.elemAddr ptr size j)) :
    Repr.arrayBlocks size ptr n f = Repr.arrayBlocks size ptr n g :=
  flatMap_congr' fun j hj ↦ h j (List.mem_range.mp hj)

/-- **A bucket's blocks in other memory**: its 32 bytes the same, its `Vec<RHint>` no longer than
its capacity, the memories agreeing on its buffer. -/
theorem bucketBlocksR_congr {d d' : DataMem} {b : BitVec 64} (hb : AgreeAt d d' b 32)
    (hcap : u64At d b 24 ≤ u64At d b 8)
    (hbuf : u64At d b 8 ≠ 0 → AgreeAt d d' (BitVec.ofNat 64 (u64At d b 16)) (40 * u64At d b 8)) :
    Repr.bucketBlocks d' b = Repr.bucketBlocks d b := by
  unfold Repr.bucketBlocks
  rw [hb.u64 (o := 8) (by omega), hb.u64 (o := 16) (by omega), hb.u64 (o := 24) (by omega)]
  refine congrArg (· ++ _) (arrayBlocksR_congr fun j hj ↦ ?_)
  have hae : AgreeAt d d' (Repr.elemAddr (u64At d b 16) 40 j) 40 := (hbuf (by omega)).elem (by omega)
  unfold Repr.rhintBlocks
  rw [hae.u32 (o := 0) (by omega), hae.u64 (o := 8) (by omega), hae.u64 (o := 16) (by omega),
    hae.u64 (o := 24) (by omega)]

/-- The full buckets of a table of `mask + 1` buckets are at most `mask`. -/
theorem fullIdx_le {d : DataMem} {ctrl mask i : Nat} (hi : i ∈ Repr.fullIdx d ctrl mask) : i ≤ mask := by
  unfold Repr.fullIdx at hi
  have := List.mem_range.mp (List.mem_filter.mp hi).1
  omega

/-- The blocks of a nonempty hint map: its full buckets', then the table's. -/
theorem hintsBlocks_ne {d : DataMem} {ctrl mask items : Nat} (hm : mask ≠ 0) :
    Repr.hintsBlocks d ctrl mask items = ((Repr.fullIdx d ctrl mask).take items).flatMap
      (fun i ↦ Repr.bucketBlocks d (Repr.bucketAt ctrl i)) ++
      [(BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16)] := by
  unfold Repr.hintsBlocks
  simp only [hm, ↓reduceIte]

/-- The full buckets in memory that agrees on the control bytes. -/
theorem fullIdx_frame {d d' : DataMem} {ctrl mask : Nat}
    (hc : AgreeAt d d' (BitVec.ofNat 64 ctrl) (mask + 1)) :
    Repr.fullIdx d' ctrl mask = Repr.fullIdx d ctrl mask := by
  unfold Repr.fullIdx
  refine List.filter_congr fun i hi ↦ ?_
  rw [hc.byteAt (List.mem_range.mp hi)]

/-- A bucket's buffer, in memory that agrees on the bucket's blocks. -/
theorem bucketBuf_agree {d d' : DataMem} {b : BitVec 64}
    (hbl : ∀ x ∈ Repr.bucketBlocks d b, AgreeAt d d' x.1 x.2) (hc : u64At d b 8 ≠ 0) :
    AgreeAt d d' (BitVec.ofNat 64 (u64At d b 16)) (40 * u64At d b 8) :=
  hbl (BitVec.ofNat 64 (u64At d b 16), 40 * u64At d b 8) (by
    unfold Repr.bucketBlocks
    exact List.mem_append_right _ (ProverAsm.Model.End.vecBlock_mem hc))

/-- **A full bucket's entry in other memory** (its key and its `Vec<RHint>`), the memories
agreeing on its 32 bytes and its blocks. -/
theorem bucketEntry_frame {d d' : DataMem} {b : BitVec 64} {k : Nat} {xs : List RHint}
    (hb : AgreeAt d d' b 32) (hbl : ∀ x ∈ Repr.bucketBlocks d b, AgreeAt d d' x.1 x.2)
    (h : Mapped d b 32 ∧ u32At d b 0 = k ∧ Repr.VecIn d b 8 40 8 (Repr.RHintAt d) xs) :
    Mapped d' b 32 ∧ u32At d' b 0 = k ∧ Repr.VecIn d' b 8 40 8 (Repr.RHintAt d') xs := by
  obtain ⟨hm32, hkey, hv⟩ := h
  refine ⟨hb.mapped hm32, (hb.u32 (o := 0) (by omega)).trans hkey, ?_⟩
  have hlen : u64At d b (8 + 16) = xs.length := hv.2.1
  rw [show (8 : Nat) + 16 = 24 from rfl] at hlen
  refine VecIn.frame hv (hb.shift (by omega)) (bucketBuf_agree hbl) fun j hj hae hr ↦
    RHintAt.frame hae (fun x hx ↦ ?_) hr
  rw [rhintBlocks_bridge] at hx
  have hj' : j < u64At d b 24 := by omega
  exact hbl x (by
    unfold Repr.bucketBlocks
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj', hx⟩))

/-- **A full bucket's blocks in other memory**, the memories agreeing on its 32 bytes and its
blocks. -/
theorem bucketBlocks_frame {d d' : DataMem} {b : BitVec 64} {xs : List RHint}
    (hb : AgreeAt d d' b 32) (hbl : ∀ x ∈ Repr.bucketBlocks d b, AgreeAt d d' x.1 x.2)
    (hv : Repr.VecIn d b 8 40 8 (Repr.RHintAt d) xs) :
    Repr.bucketBlocks d' b = Repr.bucketBlocks d b := by
  have hlen : u64At d b (8 + 16) = xs.length := hv.2.1
  have hcap : xs.length ≤ u64At d b 8 := hv.2.2.1
  rw [show (8 : Nat) + 16 = 24 from rfl] at hlen
  exact bucketBlocksR_congr hb (by omega) (bucketBuf_agree hbl)

/-- **The hint map's entries and blocks in other memory** (`HintsAt`, `Repr.hintsBlocks`), the
memories agreeing on its blocks. -/
theorem HintsAt.frame {d d' : DataMem} {ctrl mask items : Nat} {hints : List (Nat × List RHint)}
    (h : Repr.HintsAt d ctrl mask items hints)
    (hag : Agree d d' (Repr.hintsBlocks d ctrl mask items)) :
    Repr.HintsAt d' ctrl mask items hints ∧
      Repr.hintsBlocks d' ctrl mask items = Repr.hintsBlocks d ctrl mask items := by
  by_cases hm : mask = 0
  · refine ⟨⟨h.1, fun h' ↦ absurd hm h'⟩, ?_⟩
    unfold Repr.hintsBlocks
    simp only [hm, ↓reduceIte]
  obtain ⟨hmap, hcnt, hlen, hel⟩ := h.2 hm
  have hFt : (Repr.fullIdx d ctrl mask).take items = Repr.fullIdx d ctrl mask :=
    List.take_of_length_le (by omega)
  have hBl := hintsBlocks_ne (d := d) (ctrl := ctrl) (items := items) hm
  rw [hFt] at hBl
  -- The table's block: the buckets and the control bytes.
  have hT : AgreeAt d d' (BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (mask + 1)))
      (33 * (mask + 1) + 16) :=
    hag (BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16) (by
      rw [hBl]
      exact List.mem_append_right _ List.mem_cons_self)
  have hctl : AgreeAt d d' (BitVec.ofNat 64 ctrl) (mask + 1) := fun i hi ↦ by
    rw [ctrl_addr _ mask i]
    exact hT _ (by omega)
  have hfull := fullIdx_frame hctl
  have hbk : ∀ i ∈ Repr.fullIdx d ctrl mask, AgreeAt d d' (Repr.bucketAt ctrl i) 32 := fun i hi ↦ by
    have hi' := fullIdx_le hi
    unfold Repr.bucketAt
    rw [bucket_addr _ hi']
    exact hT.shift (by
      have := Nat.mul_le_mul_left 32 (show i + 1 ≤ mask + 1 by omega)
      omega)
  have hsub : ∀ i ∈ Repr.fullIdx d ctrl mask, ∀ x ∈ Repr.bucketBlocks d (Repr.bucketAt ctrl i),
      AgreeAt d d' x.1 x.2 := fun i hi x hx ↦
    hag x (by rw [hBl]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, hx⟩))
  have hmemF : ∀ t < hints.length, (Repr.fullIdx d ctrl mask).getD t 0 ∈ Repr.fullIdx d ctrl mask :=
    fun t ht ↦ by
      rw [List.getD_eq_getElem _ 0 (by omega)]
      exact List.getElem_mem _
  refine ⟨⟨fun h' ↦ absurd h' hm, fun _ ↦ ⟨hctl.mapped hmap, by rw [hfull]; exact hcnt, hlen,
    fun t ht ↦ ?_⟩⟩, ?_⟩
  · rw [hfull]
    exact bucketEntry_frame (hbk _ (hmemF t ht)) (hsub _ (hmemF t ht)) (hel t ht)
  · rw [hintsBlocks_ne hm, hintsBlocks_ne hm, hfull, hFt]
    refine congrArg (· ++ _) (flatMap_congr' fun i hi ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hi
    have ht' : t < hints.length := by omega
    have hD : (Repr.fullIdx d ctrl mask)[t] = (Repr.fullIdx d ctrl mask).getD t 0 :=
      (List.getD_eq_getElem _ 0 ht).symm
    rw [hD]
    exact bucketBlocks_frame (hbk _ (hmemF t ht')) (hsub _ (hmemF t ht')) (hel t ht').2.2

/-- **A compiled program's instructions, hint map and blocks in other memory** (`CompiledAt`,
`compiledBlocks`), the memories agreeing on its blocks. -/
theorem CompiledAt.frame {d d' : DataMem} {bs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} (h : Repr.CompiledAt d bs prog hints)
    (hag : Agree d d' (Repr.compiledBlocks bs d)) :
    Repr.CompiledAt d' bs prog hints ∧ Repr.compiledBlocks bs d' = Repr.compiledBlocks bs d := by
  obtain ⟨hlen, hv, h3, h5, h6, h8, hH⟩ := h
  have hagH : Agree d d' (Repr.hintsBlocks d (Repr.bsWord bs 72 8) (Repr.bsWord bs 80 8)
      (Repr.bsWord bs 96 8)) := fun b hb ↦ hag b (List.mem_append_right _ hb)
  obtain ⟨hH', hHB⟩ := HintsAt.frame hH hagH
  refine ⟨⟨hlen, VecBody.frame hv (fun hc ↦ hag _ (List.mem_append_left _ (ProverAsm.Model.End.vecBlock_mem hc)))
    (fun _ _ hae hop ↦ OpAt.frame hae hop), h3, h5, h6, h8, hH'⟩, ?_⟩
  unfold Repr.compiledBlocks
  rw [hHB]

/-- **`bytecode.blocks`' blocks in other memory**, the memories agreeing on them, its `Vec`s no
longer than their capacities (`BlocksShape`). -/
theorem bytecodeR_congr {d d' : DataMem} {cap ptr len : Nat} (hsh : Repr.BlocksShape d cap ptr len)
    (hag : Agree d d' (Repr.bytecodeBlocks d cap ptr len)) :
    Repr.bytecodeBlocks d' cap ptr len = Repr.bytecodeBlocks d cap ptr len := by
  obtain ⟨hle, -, hin⟩ := hsh
  have hdef : ∀ d0 : DataMem, Repr.bytecodeBlocks d0 cap ptr len = Repr.arrayBlocks 24 ptr len (fun o ↦
      Repr.arrayBlocks 32 (u64At d0 o 8) (u64At d0 o 16) (fun e ↦ vecBlock 2 (u64At d0 e 8) (u64At d0 e 16)) ++
        vecBlock 32 (u64At d0 o 0) (u64At d0 o 8)) ++ vecBlock 24 cap ptr := fun _ ↦ rfl
  have hout : cap ≠ 0 → AgreeAt d d' (BitVec.ofNat 64 ptr) (24 * cap) := fun hc ↦
    hag (BitVec.ofNat 64 ptr, 24 * cap)
      (by rw [hdef]; exact List.mem_append_right _ (ProverAsm.Model.End.vecBlock_mem hc))
  rw [hdef, hdef]
  refine congrArg (· ++ _) (arrayBlocksR_congr fun j hj ↦ ?_)
  have hj' : j < len := hj
  obtain ⟨-, hil, -, -⟩ := hin j hj'
  have hae : AgreeAt d d' (Repr.elemAddr ptr 24 j) 24 := (hout (by omega)).elem (by omega)
  rw [hae.u64 (o := 0) (by omega), hae.u64 (o := 8) (by omega), hae.u64 (o := 16) (by omega)]
  refine congrArg (· ++ _) (arrayBlocksR_congr fun i hi ↦ ?_)
  have hi' : i < u64At d (Repr.elemAddr ptr 24 j) 0 := Nat.lt_of_lt_of_le hi hil
  have hinner : AgreeAt d d' (BitVec.ofNat 64 (u64At d (Repr.elemAddr ptr 24 j) 8))
      (32 * u64At d (Repr.elemAddr ptr 24 j) 0) :=
    hag (BitVec.ofNat 64 (u64At d (Repr.elemAddr ptr 24 j) 8), 32 * u64At d (Repr.elemAddr ptr 24 j) 0) (by
    rw [hdef]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj',
      List.mem_append_right _ (ProverAsm.Model.End.vecBlock_mem (by omega))⟩))
  have hie : AgreeAt d d' (Repr.elemAddr (u64At d (Repr.elemAddr ptr 24 j) 8) 32 i) 32 := hinner.elem hi'
  rw [hie.u64 (o := 8) (by omega), hie.u64 (o := 16) (by omega)]

end

/-! ## `Program::new`'s precondition at its call -/

/-- The read-only tables `Program::new`'s callees read are nonempty. -/
theorem rodata_pos : ((Bus.clmulRodata ++ Keccak.keccakFTables).all fun t ↦ decide (0 < t.2.length)) = true := by
  decide +kernel

/-- `Program::new`'s jump tables are nonempty. -/
theorem jumpTables_pos : (ProgramNew.jumpTables.all fun t ↦ decide (0 < 4 * t.2.length)) = true := by
  decide +kernel

section
variable [Host] {c : SC}

/-- `TABLES` with more blocks live. -/
theorem GPowTablesMem.mono [Kraken.Labels] {L L' : BitVec 64 × Nat → Prop} {d : DataMem}
    (h : Build.X64.GPowTablesMem L d) (hL : ∀ b, L b → L' b) : Build.X64.GPowTablesMem L' d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.imp id fun ⟨hw, hk⟩ ↦ ⟨hw, fun k hk' ↦ ?_⟩⟩
  obtain ⟨buf, cap, a, b, e, f, g, i⟩ := hk k hk'
  exact ⟨buf, cap, a, b, e, f, hL _ g, i⟩

/-- A statics' region: not wrapping around, apart from the GOT slots. -/
theorem static_nw (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem) :
    NoWrap r.1 r.2 ∧ GotApart r.1 r.2 :=
  let ⟨hnw, hg, _⟩ := h.statics.2.2.1 r hr; ⟨hnw, hg⟩

/-- **A statics' region at a call** (RSP the frame's base): off the call's stack. -/
theorem static_offStack (h : SHyp c) {m : MachineData} (hrsp : rspOf m = c.base)
    {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem) (hpos : 0 < r.2) :
    OffStack m c.S r.1 r.2 := by
  have hnw := (static_nw h hr).1
  have := h.rsp
  have hbt := SC.base_toNat h
  have hlo : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hl := low_toNat h
  refine ⟨hnw, apart_symm (apart_of_bytes (by unfold NoWrap; omega) hnw (by omega) hpos
    fun i hi hin ↦ ?_)⟩
  refine (static_byte h hr hi).2.2.1 ((stack_scratch h).mp ?_)
  rw [inRange_iff (by omega), hlo] at hin
  rw [inRange_iff (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **A statics' byte is in none of a call's objects**: ranges of the frame or fresh blocks. -/
theorem static_not_objs (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem)
    {objs : List (BitVec 64 × Nat)}
    (hobj : ∀ o ∈ objs, ∀ p, InRange o.1 o.2 p → InRange c.base (fsz + 8) p ∨ c.rc.Fresh p) :
    ∀ p, InRange r.1 r.2 p → ¬ InRegions objs p := by
  intro p hp ⟨o, ho, hin⟩
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (static_nw h hr).1 hp
  obtain ⟨-, hf, hs, -, -⟩ := static_byte h hr hi
  rcases hobj o ho _ hin with hx | hx
  · exact hs (frame_scratch h hx)
  · exact hf hx

/-- A range of the frame from offset `o` lies in the frame. -/
theorem inFrame_of (h : SHyp c) {o n : Nat} (hon : o + n ≤ fsz + 8) {p : BitVec 64}
    (hp : InRange (c.base + BitVec.ofNat 64 o) n p) : InRange c.base (fsz + 8) p := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hlt := (c.base + BitVec.ofNat 64 o).isLt
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [inRange_iff (by omega)] at hp
    omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  rw [inRange_iff (by omega)]
  omega

/-- A byte of the frame is not fresh. -/
theorem frame_not_fresh (h : SHyp c) {p : BitVec 64} (hp : InRange c.base (fsz + 8) p) :
    ¬ c.rc.Fresh p := by
  have := h.rsp
  have hbt := SC.base_toNat h
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (by unfold NoWrap; omega) hp
  exact (held_frame h hi).not_fresh

/-- A live block of fresh bytes is apart from `n` bytes none of which is fresh. -/
theorem fresh_apart {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) {b : HeapBlock}
    (hb : b ∈ σ.live) (hf : ProverX64V3Clmul.Shim.FreshB c.rc b) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n) (hn0 : 0 < n) (hnf : ∀ i < n, ¬ c.rc.Fresh (a + BitVec.ofNat 64 i)) :
    Apart b.1 b.2 a n := by
  obtain ⟨-, hnwb, -, -, hpos, -⟩ := hn.2.1.2.2 b hb
  refine apart_of_bytes hnwb hnw hpos hn0 fun i hi hin ↦ ?_
  obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwb hin
  exact hnf i hi (he ▸ hf j hj)

/-- **The live blocks at a call** (RSP the frame's base) are off its stack: those live at the
entry by `StartPre`'s `StackOffLive`, the others fresh. -/
theorem stackOffLive_call (h : SHyp c)
    (hB0 : StackOffLive c.σ₀ (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)) (c.S + fsz + 8))
    {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem) (hlf : LiveFrom c σ)
    (hrsp : rspOf d = c.base) :
    StackOffLive σ (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hl := low_toNat h
  rw [hrsp]
  intro b hb
  rcases hlf.2 b hb with hb0 | hf
  · have := hB0 b hb0
    unfold Apart at this ⊢
    rw [← low_eq h, hl] at this
    rw [hl]
    omega
  · exact fresh_apart hn hb hf (by unfold NoWrap; omega) (by omega) fun i hi ↦
      stack_not_fresh h (inRange_mono (by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hl]
        omega) (Nat.le_refl _))

/-- A list of distinct live blocks is pairwise apart. -/
theorem live_pairwise {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) {bl : List HeapBlock}
    (hnd : bl.Nodup) (hl : ∀ b ∈ bl, b ∈ σ.live) : bl.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  hnd.pairwise_of_forall_ne fun a ha b hb hne ↦
    @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hn.2.1.2.1 _ (hl a ha) _ (hl b hb) hne

/-- **`Program::new`'s precondition** at its call (RSP the frame's base): RDI the slot at
`608(%rsp)`, RSI the compiled program's 128 bytes `cbs` at `480(%rsp)`, holding `prog` and `hints`
through the restriction to their blocks `cbl` (`start`'s); the statics from `StartPre` and the
entry's facts (D), (B0), (C), (F). -/
theorem programNew_pre (h : SHyp c) (hD : (rspOf c.m0).toNat % 16 = 8)
    (hB0 : StackOffLive c.σ₀ (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)) (c.S + fsz + 8))
    (hC : ∀ b ∈ c.σ₀.live, Apart b.1 b.2 ProgramNew.tablesRegion.1 56)
    (hF : RegionsApart [ProgramNew.tablesRegion] (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      ProgramNew.jumpTables.map fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)))
    {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem) (hlf : LiveFrom c σ)
    (hk : Kept c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) (hdf : d.df = false)
    (hag : AgreeOn c.m0.dmem d.dmem (staticsIn c.m0.dmem)) {cbl : List HeapBlock}
    (hcbl : TodoOk c.rc σ cbl d.dmem d.dmem) (hrdi : reg d .rdi = c.base + BitVec.ofNat 64 616)
    (hrsi : reg d .rsi = c.base + BitVec.ofNat 64 488) {cbs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} (hlen : cbs.length = 128)
    (hbytes : BytesAt d.dmem (c.base + BitVec.ofNat 64 488) cbs)
    (hcb : cbl = Repr.compiledBlocks cbs (Repr.restrict d.dmem cbl))
    (hca : Repr.CompiledAt (Repr.restrict d.dmem cbl) cbs prog hints) :
    ProgramNew.ProgramNewPre c.rt c.S σ cbs prog hints cbl d := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  have hcont : StaticsContent c.σ₀ d.dmem := h.statics.2.1 d.dmem hag
  have hstat : ∀ r ∈ staticsIn c.m0.dmem, Mapped d.dmem r.1 r.2 := fun r hr i hi ↦
    hk _ ((h.statics.2.2.2 r hr).1 i hi)
  -- The call's objects: two ranges of the frame, then the compiled program's blocks.
  have hobj : ∀ o ∈ [(c.base + BitVec.ofNat 64 616, 216), (c.base + BitVec.ofNat 64 488, 128)] ++ cbl,
      ∀ p, InRange o.1 o.2 p → InRange c.base (fsz + 8) p ∨ c.rc.Fresh p := by
    intro o ho p hp
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inl (inFrame_of h (o := 616) (by omega) hp)
      · exact .inl (inFrame_of h (o := 488) (by omega) hp)
    · obtain ⟨hl, hfr, -, -⟩ := hcbl.2 o ho
      obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn.2.1.2.2 o hl).2.1 hp
      exact .inr (hfr i hi)
  have hTr : ProgramNew.tablesRegion ∈ staticsIn c.m0.dmem := List.mem_append_left _ tablesRegion_mem
  have hTnw := static_nw h hTr
  -- A static region's bytes are none of the runtime's at `σ`.
  have hnown : ∀ r ∈ staticsIn c.m0.dmem, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ho ↦ (static_byte h hr hi).2.1 (hn.2.2.2 _ ho)
  have hstatic : ∀ r ∈ staticRegions, r ∈ staticsIn c.m0.dmem := fun r hr ↦ List.mem_append_left _ hr
  have hro : ∀ r ∈ startRo, r ∈ staticsIn c.m0.dmem := fun r hr ↦
    hstatic r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have htabs : ∀ ts, (ts = Bus.clmulRodata ∨ ts = Keccak.keccakFTables) →
      ∀ r ∈ tableRegions ts, r ∈ staticsIn c.m0.dmem := by
    rintro ts (rfl | rfl) r hr
    · exact hstatic r (List.mem_append_left _ (List.mem_append_right _ hr))
    · exact hstatic r (List.mem_append_right _ hr)
  have hpos : ∀ ts, (ts = Bus.clmulRodata ∨ ts = Keccak.keccakFTables) → ∀ t ∈ ts, 0 < t.2.length := by
    rintro ts hts t ht
    refine of_decide_eq_true (List.all_eq_true.mp rodata_pos t ?_)
    rcases hts with rfl | rfl
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ ht
  have hFsym : ∀ rs, (∀ p, InRegions rs p → InRegions (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      ProgramNew.jumpTables.map fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) p) →
      RegionsApart rs [ProgramNew.tablesRegion] := fun rs hsub p hp hT ↦ hF p hT (hsub p hp)
  have hrsp16 : (rspOf d).toNat % 16 = 8 := by rw [hrsp, hbt]; omega
  unfold ProgramNew.ProgramNewPre
  dsimp only
  rw [hrdi, hrsi]
  refine ⟨rtpre_of h hn hk hrsp, hdf, hrsp16, stackOffLive_call h hB0 hn hlf hrsp, hlen, hbytes,
    hcb, hca, hcbl.1, fun b hb ↦ (hcbl.2 b hb).1, ?_, ?_, gotApart_frame h (o := 616) (by omega)
    (by omega), gotApart_frame h (o := 488) (by omega) (by omega), ?_, ?_, ?_⟩
  · -- `CallerObjs`.
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact callerObjs_frame h hn hk hrsp (fun q hq ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨616, 216, rfl, by omega, by omega, by omega⟩
        · exact ⟨488, 128, rfl, by omega, by omega, by omega⟩) q hq
    · obtain ⟨hl, hfr, -, -⟩ := hcbl.2 q hq
      obtain ⟨hm, hnw, -⟩ := hn.2.1.2.2 q hl
      exact ⟨hm, hnw, fun i hi ↦ ⟨hn.2.1.1 q hl i hi, fun hs ↦ scratchRet_not_fresh h hrsp hs (hfr i hi)⟩⟩
  · -- `Disjoint`.
    have hnwF : ∀ o n, 0 < n → o + n ≤ fsz + 8 → NoWrap (c.base + BitVec.ofNat 64 o) n :=
      fun o n hn0 hon ↦ by
        unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨?_, live_pairwise hn hcbl.1 fun b hb ↦ (hcbl.2 b hb).1,
      fun a ha b hb ↦ ?_⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        · exact hnwF 616 216 (by omega) (by omega)
        · exact hnwF 488 128 (by omega) (by omega)
      · exact (hn.2.1.2.2 r (hcbl.2 r hr).1).2.1
    · refine List.pairwise_pair.mpr ?_
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · have hfr := (hcbl.2 b hb).2.1
      have hpos' := (hcbl.2 b hb).2.2.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      have hsym : ∀ o n, 0 < n → o + n ≤ fsz + 8 → Apart (c.base + BitVec.ofNat 64 o) n b.1 b.2 :=
        fun o n hn0 hon ↦ apart_symm (fresh_apart hn (hcbl.2 b hb).1 hfr (hnwF o n hn0 hon) hn0
          fun i hi ↦ by
            rw [ProverAsm.Model.End.Repr.addr_add]
            exact (held_frame h (by omega)).not_fresh)
      rcases ha with rfl | rfl
      · exact hsym 616 216 (by omega) (by omega)
      · exact hsym 488 128 (by omega) (by omega)
  · -- `TablesOk`.
    have hvt : (ProverAsm.Runtime.addrOf Build.X64.gPowInitVtableLabel + 32#64, 8) ∈ staticsIn c.m0.dmem :=
      hstatic _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    refine ⟨⟨fun i hi ↦ hnown _ hTr i hi, GPowTablesMem.mono hcont.1.2 fun b hb ↦ hlf.1 b hb⟩,
      static_offStack h hrsp hTr (by show 0 < 56; decide), hTnw.2, fun p ⟨r, hr, hin⟩ ↦ ?_,
      fun b hb ↦ ?_, hcont.2.1, static_offStack h hrsp hvt (by show 0 < 8; decide)⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      exact static_not_objs h hTr hobj p hin
    · rcases hlf.2 b hb with hb0 | hfr
      · exact hC b hb0
      · exact fresh_apart hn hb hfr hTnw.1 (by show 0 < 56; decide) fun i hi ↦
          (static_byte h hTr hi).2.1
  · -- `ConstsOk`.
    intro ts hts
    have hts' : ts = Bus.clmulRodata ∨ ts = Keccak.keccakFTables := by
      simpa only [List.mem_cons, List.mem_nil_iff, or_false] using hts
    have hdata : ∀ t ∈ ts, TableDataAt d.dmem t := hcont.2.2.1 ts hts
    have hreg : ∀ t ∈ ts, ((Kraken.label! t.1).toBitVec, t.2.length) ∈ staticsIn c.m0.dmem :=
      fun t ht ↦ htabs ts hts' _ (List.mem_map_of_mem ht)
    refine ⟨fun t ht ↦ ⟨hdata t ht, hstat _ (hreg t ht), (static_offStack h hrsp (hreg t ht)
      (hpos ts hts' t ht)).1, (static_offStack h hrsp (hreg t ht) (hpos ts hts' t ht)).2⟩,
      fun p ⟨r, hr, hin⟩ hin' ↦ ?_, fun t ht i hi ↦ hnown _ (hreg t ht) i hi⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rcases hin' with ⟨q, hq, hinq⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · refine hFsym (tableRegions ts) (fun p' ⟨r', hr', hin''⟩ ↦ ⟨r', ?_, hin''⟩) p
        ⟨_, List.mem_map_of_mem ht, hin⟩ ⟨_, List.mem_singleton_self _, hinq⟩
      rcases hts' with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hr')
      · exact List.mem_append_left _ (List.mem_append_right _ hr')
    · exact static_not_objs h (hreg t ht) hobj p hin ⟨q, hq, hinq⟩
  · -- `JumpTablesOk`.
    intro t ht
    have hrj : (((Kraken.label! t.1).toBitVec, 4 * t.2.length) : BitVec 64 × Nat) ∈ staticsIn c.m0.dmem :=
      hro _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ht)))
    have hjpos : 0 < 4 * t.2.length := of_decide_eq_true (List.all_eq_true.mp jumpTables_pos t ht)
    obtain ⟨-, -, hent⟩ := hcont.2.2.2.2.2.2.2.2.1 t ht
    refine ⟨static_offStack h hrsp hrj hjpos, hstat _ hrj, fun p ⟨r, hr, hin⟩ hin' ↦ ?_,
      fun i hi ↦ hnown _ hrj i hi, hent⟩
    simp only [List.mem_singleton] at hr
    subst hr
    rcases hin' with ⟨q, hq, hinq⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hF p ⟨_, List.mem_singleton_self _, hinq⟩
        ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht), hin⟩
    · exact static_not_objs h hrj hobj p hin ⟨q, hq, hinq⟩

end

/-! ## Helpers for the walks past the checks -/

section
variable [Host] {c : SC}

theorem cmpEq_true [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = true) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem cmpEq_false [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = false) : a.eval env ≠ b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

omit [Host] in
/-- A word below `2^64` read as the niche `-1`. -/
theorem niche_of_eq {x : Nat} (hx : x < 2 ^ 64)
    (h : BitVec.ofNat 64 x = BitVec.ofNat 64 18446744073709551615) : x = 2 ^ 64 - 1 := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at h'
  rw [h']
  decide

omit [Host] in
theorem niche_lit : BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.ofNat 64 18446744073709551615 := by
  congr 1

omit [Host] in
/-- Field `k` is field `0` of the value `8 k` bytes on. -/
theorem field_shift (d : DataMem) (a : BitVec 64) (k : Nat) :
    fieldOf d (a + BitVec.ofNat 64 (8 * k)) 0 = fieldOf d a k := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- A word whose four bytes are a value's. -/
theorem word4_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) :
    wordOf d a 4 = x.toNat % 2 ^ 32 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, h0, h1, h2, h3, Option.getD_some]
  simp only [byteOf, UInt8.toNat_ofNat']
  omega

/-- **A frame word of a cut** (`⟨0, slot X, n, v⟩`): its bytes `v`'s. -/
theorem frame_bytes {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s) {X n : Nat}
    {v : Sym} (hw : (⟨0, slot X, n, v⟩ : Write) ∈ A.words) :
    ∀ i < n, s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot X + i)) =
      some (byteOf (v.eval (A.envAt c.k g s.data)) i) := by
  have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  intro i hi
  have := hA.m.known _ hw i hi
  rw [hb] at this
  exact this

/-- A frame word of a cut holding ghost `j` (`slotW X (.var j)`), read from field `k`. -/
theorem slot_field {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {X k : Nat} {v : Sym} (hw : slotW (X + 8 * k) v ∈ A.words) :
    fieldOf s.data.dmem (c.base + BitVec.ofNat 64 (slot X)) k =
      (v.eval (A.envAt c.k g s.data)).toNat := by
  unfold fieldOf
  rw [Repr.addr_add, show slot X + 8 * k = slot (X + 8 * k) by unfold slot; omega]
  exact word_bytes fun i hi ↦ by rw [Repr.addr_add]; exact frame_bytes hA0 hA hw i hi

/-- A frame byte is in none of a leaf's writes that miss it: frame ranges missing it, or `res`'. -/
theorem frame_not_in1 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    {i : Nat} (hi : i < fsz + 8)
    (hl : ∀ q ∈ lim, (q.1 = 1 ∧ q.2.2 ≤ 296) ∨ (q.1 = 0 ∧ (q.2.2 ≤ i ∨ i < q.2.1))) :
    ¬ InLim (A.env g d ret) lim (c.base + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  rcases hl q hq with ⟨hq1, hq2⟩ | ⟨hq0, hqi⟩
  · rw [hq1, base1 (rs_get hrs (by decide)) hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := nw_res h
    have hin : InRange c.res 296 (c.base + BitVec.ofNat 64 i) := by
      rw [inRange_iff hnw]
      omega
    obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
    exact ((h.objs (c.res, 296) (by simp [SC.res])).2.2 j hj).2 (he ▸ frame_scratch0 h hi)
  · exact frame_not_in h hrs hfx hi (lim := [q]) (by simp [hq0, hqi]) ⟨q, by simp, b, sz, hb, h1, h2⟩

/-- A byte of a range of the frame from `o` is in the call's frame writes `[(0, lo, hi)]`. -/
theorem inLim_frame (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lo hi o n : Nat} (h1 : lo ≤ o)
    (h2 : o + n ≤ hi) (h3 : hi ≤ fsz + 8) {p : BitVec 64} (hp : InRange (c.base + BitVec.ofNat 64 o) n p) :
    InLim (A.env g d ret) [(0, lo, hi)] p := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hlt := (c.base + BitVec.ofNat 64 o).isLt
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [inRange_iff (by omega)] at hp
    omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  exact ⟨(0, lo, hi), List.mem_singleton_self _, c.base, fsz + 8,
    base0 (rs_get hrs (by decide)) hfx d ret, by simp only; omega, by simp only; omega⟩

/-- **A live block of fresh bytes kept by a call** (RSP the frame's base) writing `W`, none of
its bytes in `W`. -/
theorem block_kept (h : SHyp c) {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hrsp : rspOf d1 = c.base) (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    {b : HeapBlock} (hl : b ∈ σ.live) (hf : ProverX64V3Clmul.Shim.FreshB c.rc b)
    (hW : ∀ i < b.2, ¬ W (b.1 + BitVec.ofNat 64 i)) :
    ∀ i < b.2, d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  intro i hi
  refine hpost.2.2.2.1 _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact hn.2.1.1 b hl i hi hx
  · unfold scratch at hx
    rw [hrsp] at hx
    exact below_not_fresh h hx (hf i hi)
  · exact hW i hi hx
  · have := (hn.2.1.2.2 b hl).1 i hi
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

/-- **The input's areas kept** by a call (RSP the frame's base) writing frame bytes, the statics
memory and fresh bytes. -/
theorem areas_kept (h : SHyp c) {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hk : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    (hW : ∀ a, W a → InRange c.base (fsz + 8) a ∨ c.SM a ∨ c.rc.Fresh a)
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d1.dmem.get? p = c.m0.dmem.get? p) :
    ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d2.dmem.get? p = c.m0.dmem.get? p := by
  intro p hp hm0
  rw [← hR p hp hm0]
  refine hpost.2.2.2.1 p fun hx ↦ ?_
  obtain ⟨ho, hsc, -, -⟩ := h.areas p hp
  rcases hx with hx | hx | hx | hx
  · exact Ctx.not_fresh hm0 ho (hn.2.2.2 _ hx)
  · unfold scratch at hx
    rw [hrsp] at hx
    exact hsc ((stack_scratch h).mp (below_stack h hx))
  · rcases hW p hx with hx | hx | hx
    · exact hsc (frame_scratch h hx)
    · exact (h.sm p hx).2.2.2.2.1 hp
    · exact Ctx.not_fresh hm0 ho hx
  · have := hk _ hm0
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

end

/-! ## A `Program` built by `Program::new` -/

section
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)

theorem bsWord_take {bs cbs : List UInt8} {N : Nat} (h : bs.take N = cbs.take N) {o n : Nat}
    (hon : o + n ≤ N) : Repr.bsWord bs o n = Repr.bsWord cbs o n := by
  unfold Repr.bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  have e := congrArg (·[o + i]?) h
  simp only [List.getElem?_take, show o + i < N by omega, ↓reduceIte] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e]

/-- A compiled program's facts read from the bytes' first `124`. -/
theorem CompiledAt.of_take {d : DataMem} {bs cbs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} (h : Repr.CompiledAt d cbs prog hints)
    (ht : bs.take 124 = cbs.take 124) : Repr.CompiledAt d bs prog hints := by
  have e : ∀ o, o + 8 ≤ 124 → Repr.bsWord bs o 8 = Repr.bsWord cbs o 8 :=
    fun o ho ↦ bsWord_take ht ho
  unfold Repr.CompiledAt at h ⊢
  rw [e 16 (by omega), e 0 (by omega), e 8 (by omega), e 24 (by omega), e 40 (by omega),
    e 48 (by omega), e 64 (by omega), e 72 (by omega), e 80 (by omega), e 96 (by omega)]
  exact h

theorem compiledBlocks_take {d : DataMem} {bs cbs : List UInt8} (ht : bs.take 124 = cbs.take 124) :
    Repr.compiledBlocks bs d = Repr.compiledBlocks cbs d := by
  unfold Repr.compiledBlocks
  rw [bsWord_take ht (o := 0) (n := 8) (by omega), bsWord_take ht (o := 8) (n := 8) (by omega),
    bsWord_take ht (o := 72) (n := 8) (by omega), bsWord_take ht (o := 80) (n := 8) (by omega),
    bsWord_take ht (o := 96) (n := 8) (by omega)]

/-- **The `Program` `Program::new` built at `a`**, its bytes `bs` (the compiled program's first
`124`, then the stacked bytecode), its heap the compiled program's blocks `cbl` (unchanged) and
the blocks `nbl` it added. -/
theorem programAt_new {d0 d : DataMem} {cbs bs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} {stacked : Array Nat} {cbl nbl : List HeapBlock}
    {a : BitVec 64} {mf : Nat} {w : List (String × List (List E))} {pi : E × E}
    (hca : Repr.CompiledAt (Repr.restrict d0 cbl) cbs prog hints)
    (hcb : cbl = Repr.compiledBlocks cbs (Repr.restrict d0 cbl)) (hmf : Repr.bsWord cbs 120 4 = mf)
    (hagC : Agree d0 d cbl) (hlenb : bs.length = 216) (hbs : BytesAt d a bs)
    (htake : bs.take 124 = cbs.take 124)
    (hnbl : nbl = Repr.stackedBlocks bs (Repr.restrict d (cbl ++ nbl)))
    (hst : Repr.StackedAt (Repr.restrict d (cbl ++ nbl)) bs stacked)
    (hlt : ∀ b ∈ cbl ++ nbl, b.2 < 2 ^ 64) (hHok : HintsTableOk d (a + BitVec.ofNat 64 72)) :
    shimRepr.programAt d a ⟨⟨prog, hints, mf, w, pi⟩, stacked⟩ (cbl ++ nbl) := by
  set X := Repr.restrict d (cbl ++ nbl) with hX
  have hXd : ∀ b ∈ cbl ++ nbl, ∀ i < b.2, X.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ Repr.restrict_of_mem hb hi (Nat.lt_trans hi (hlt b hb))
  have h0d : ∀ b ∈ cbl, ∀ i < b.2, (Repr.restrict d0 cbl).get? (b.1 + BitVec.ofNat 64 i) =
      d0.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ Repr.restrict_of_mem hb hi (Nat.lt_trans hi (hlt b (List.mem_append_left _ hb)))
  -- The compiled program in `X`.
  have hagX : Agree (Repr.restrict d0 cbl) X (Repr.compiledBlocks bs (Repr.restrict d0 cbl)) := by
    rw [compiledBlocks_take htake, ← hcb]
    intro b hb i hi
    rw [hXd b (List.mem_append_left _ hb) i hi, hagC b hb i hi, h0d b hb i hi]
  obtain ⟨hcaX, hcbX⟩ := CompiledAt.frame (CompiledAt.of_take hca htake) hagX
  rw [compiledBlocks_take (d := X) htake, compiledBlocks_take (d := Repr.restrict d0 cbl) htake, ← hcb] at hcbX
  have hpb : Repr.progBlocks bs X = cbl ++ nbl := by
    unfold Repr.progBlocks
    rw [compiledBlocks_take htake, hcbX, ← hnbl]
  have hw : ∀ o n, o + n ≤ 124 → Repr.bsWord bs o n = Repr.bsWord cbs o n := fun o n h ↦ bsWord_take htake h
  obtain ⟨-, -, h24, h40, h48, -, -⟩ := hca
  have e24 : Repr.bsWord bs 24 8 = 0 := (hw 24 8 (by omega)).trans h24
  have e40 : Repr.bsWord bs 40 8 = 0 := (hw 40 8 (by omega)).trans h40
  have e48 : Repr.bsWord bs 48 8 = 0 := (hw 48 8 (by omega)).trans h48
  have hsh := hst.2.2.2.1
  -- The blocks the drop reads, at `a` in `d`, are the bytes' in `X`.
  have hXd' : ∀ B, B ⊆ cbl ++ nbl → Agree X d B := fun B hB b hb i hi ↦ (hXd b (hB hb) i hi).symm
  have hpbd : programBlocks d a = cbl ++ nbl := by
    rw [programBlocks_eq hbs hlenb e24 e40 e48, ← hpb]
    unfold Repr.progBlocks Repr.compiledBlocks Repr.stackedBlocks
    have hHA := hcaX.2.2.2.2.2.2
    obtain ⟨-, hH⟩ := HintsAt.frame hHA (hXd' _ fun x hx ↦ by
      rw [← hpb]; unfold Repr.progBlocks Repr.compiledBlocks
      exact List.mem_append_left _ (List.mem_append_right _ hx))
    rw [hH, bytecodeR_congr hsh (hXd' _ fun x hx ↦ by
      rw [← hpb]; unfold Repr.progBlocks Repr.stackedBlocks
      exact List.mem_append_right _ (List.mem_append_right _ hx))]
  have hf : ∀ o k, o + 8 * k + 8 ≤ 216 → fieldOf d (a + BitVec.ofNat 64 o) k = Repr.bsWord bs (o + 8 * k) 8 :=
    fun o k hk ↦ fieldOf_bytes hbs (by omega)
  have hf0 : ∀ k, 8 * k + 8 ≤ 216 → fieldOf d a k = Repr.bsWord bs (8 * k) 8 := fun k hk ↦ by
    have := hf 0 k (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add] at this
  have hle := hsh.1
  have hin := hsh.2.2
  refine ⟨⟨bs, hlenb, hbs, hpb.symm, hcaX, (hw 120 4 (by omega)).trans hmf, hst⟩, ⟨hHok, ?_, ?_, ?_⟩,
    hpbd.symm⟩
  · rw [hf0 5 (by omega), hf0 3 (by omega)]
    simp only [show 8 * 5 = 40 from rfl, show 8 * 3 = 24 from rfl, e40, e24, Nat.le_refl]
  · rw [hf 152 2 (by omega), hf 152 0 (by omega)]
    exact hle
  · intro j hj
    rw [hf 152 2 (by omega)] at hj
    have hp : fieldOf d (a + BitVec.ofNat 64 152) 1 = Repr.bsWord bs 160 8 := hf 152 1 (by omega)
    rw [hp]
    obtain ⟨hm, hl, -⟩ := hin j hj
    have hS : ∀ b ∈ cbl ++ nbl, ∀ i < b.2, d.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
      fun _ _ _ _ ↦ rfl
    have e0 := Repr.u64_of_restrict hS (a := Repr.elemAddr (Repr.bsWord bs 160 8) 24 j + BitVec.ofNat 64 0)
      (fun i hi ↦ by rw [Repr.addr_add]; exact hm _ (by omega))
    have e16 := Repr.u64_of_restrict hS (a := Repr.elemAddr (Repr.bsWord bs 160 8) 24 j + BitVec.ofNat 64 16)
      (fun i hi ↦ by rw [Repr.addr_add]; exact hm _ (by omega))
    unfold fieldOf
    show wordOf d (Repr.elemAddr _ 24 j + BitVec.ofNat 64 16) 8 ≤ wordOf d (Repr.elemAddr _ 24 j + BitVec.ofNat 64 0) 8
    rw [e0, e16]
    exact hl

end

/-! ## The walks past the checks -/

sym_walk wH669 := run code jt cutsP h669.i h669.S
sym_walk wPN := run code jt cutsP hPN.i hPN.S
sym_walk wH694 := run code jt cutsP h694.i h694.S
sym_walk wH743 := run code jt cutsP h743.i h743.S

/-- `res`' bytes a leaf copies from the slot at `608(%rsp)`: byte `i` the frame's byte `616 + i`. -/
def copyOk (S : SState) : Bool :=
  (List.range 216).all fun i ↦ match findWrite 1 i S.mem with
    | some (.load r o n, t) => r == 0 && o + t == 616 + i && decide (t < n) && decide (n ≤ 8)
    | _ => false

theorem copy694 : copyOk wH694.S1 = true := by decide +kernel

/-- The frame's ranges `h669`'s leaf writes. -/
def limPN : List (Nat × Nat × Nat) := [(0, 24, 48), (0, 488, 616)]

/-! ## What the cuts past `Program::new` hold -/

section
variable [Kraken.Labels]

/-- **A cut past `Program::new`**: `SBaseOn` with no statics kept (`g_pow` may have built
`TABLES`) and no condition on the live set. -/
abbrev SBaseP (c : SC) (todo : List HeapBlock) (d : MachineData) : Prop :=
  SBaseOn c [] (fun _ ↦ True) todo d

/-- The slot at `608(%rsp)`, `Program::new`'s result. -/
def SC.slotA (c : SC) : BitVec 64 := c.base + BitVec.ofNat 64 (slot 608)

/-- **`start`'s program** past the checks: the decoded program, the stacked bytecode. -/
def progOf (c : SC) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (stacked : Array Nat) : ProverAsm.Model.Shim.Program :=
  ⟨⟨prog, byPc, c.hd.mainFrame, w, (ProverAsm.Model.Shim.eOf (c.hd.publicInput.take 3),
    ProverAsm.Model.Shim.eOf (c.hd.publicInput.drop 3))⟩, stacked⟩

/-- **After `Program::new`** (694): `start` leads to `restPN`; the witness `Vec` (ghosts `52` to
`54`) holds `w`; ghosts `101` to `106` the public input's words; by `Program::new`'s result, the
slot's word `0` the niche and `start` owning the witness's blocks, or the slot holding the program
(its hint map's entries in some order) and `start` owning its blocks and the witness's. -/
def P694 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))),
    Leads (start c.hd c.ct) o (restPN c.hd prog byPc w c.hd.mainFrame) ∧ WitVec d.dmem g w ∧
    (∀ j < 6, (g (101 + j)).toNat = (inW c).getD (17 + j) 0) ∧
    match ProgramNew.programNewE prog with
    | .error _ => fieldOf d.dmem c.slotA 0 = 2 ^ 64 - 1 ∧
        SBaseP c (wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d
    | .ok stacked => fieldOf d.dmem c.slotA 0 ≠ 2 ^ 64 - 1 ∧ ∃ p' bl,
        HintPerm (progOf c prog byPc w stacked) p' ∧ shimRepr.programAt d.dmem c.slotA p' bl ∧
        SBaseP c (bl ++ wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d

/-- **After the witness's drop on `Program::new`'s failure** (743): for some oracle prefix `o`,
`start` fails with `BAD_PROGRAM`; `start` owns no block. -/
def P743 (c : SC) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o : List Bool, Leads (start c.hd c.ct) o (fail ProverAsm.Model.Shim.badProgram) ∧ SBaseP c [] d

end

section
variable [Host] {c : SC}

theorem nil_statics : ∀ r ∈ ([] : List (BitVec 64 × Nat)), r ∈ staticsIn c.m0.dmem :=
  fun _ hr ↦ absurd hr List.not_mem_nil

theorem inW_pi (c : SC) {j : Nat} (hj : j < 6) :
    (inW c).getD (17 + j) 0 = (publicInputWords c.x.input).getD j 0 := by
  have hl : (publicInputWords c.x.input).length = 6 := by simp [publicInputWords, limbWords]
  unfold inW
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
    List.getElem?_append_right (by simp)]
  simp

/-- **743**: the return with `res` the failure `BAD_PROGRAM`, the run's end. -/
theorem h743_final (h : SHyp c) (hp : Placed code c.k) : Ends c h743 (P743 c) := by
  intro g s hA
  refine At2.walk hp hA wH743 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨o, hlead, hb⟩ := hA.p
  have hrs : h743.rs.take 6 = baseRs := rfl
  have hw : writesWithin wH743.S0 [] = true := by decide +kernel
  obtain ⟨⟨hdf1, ⟨σ', hn1, -, -⟩, -⟩, -, hsame⟩ :=
    leaf_base h h.got hrs hA hm hw (by decide +kernel) hb nil_statics
  have hb1 : (h743.envAt c.k g s.data).base 1 = c.res :=
    Env.base_eq (base1 (rs_get hrs (by decide)) hA.fixed s.data _)
  have hno : ∀ a, ¬ InLim (h743.envAt c.k g s.data) [] a := fun a ⟨q, hq, _⟩ ↦ List.not_mem_nil hq
  have hcons : start c.hd c.ct o = .error ProverAsm.Model.Shim.badProgram := by
    have := (ProverAsm.Model.Shim.Leads.consumes_fail hlead) []
    rw [List.append_nil] at this
    exact this
  refine exit_final h hA hrs rfl (by decide +kernel) hb.1 hm hpc (lim := [])
    (by decide +kernel) (by decide) hn1 hb.2.2.2.1 (startPost_of h (o := o) ?_)
  unfold StartRes
  rw [hcons]
  refine ⟨?_, ?_⟩
  · unfold fieldOf
    rw [word_bytes (x := BitVec.ofNat 64 18446744073709551615)]
    · rfl
    · intro i hi
      have hk := hA.m.known ⟨1, 0, 8, .lit 18446744073709551615⟩ (by decide) i hi
      rw [hb1] at hk
      rw [ProverAsm.Model.End.Repr.addr_add, hsame _ (hno _), show 8 * 0 + i = 0 + i by omega]
      exact hk
  · unfold fieldOf
    rw [word_low32 (x := BitVec.ofNat 64 2)]
    · rfl
    · intro i hi
      have hk := hA.m.known ⟨1, 8, 4, .lit 2⟩ (by decide) i hi
      rw [hb1] at hk
      rw [ProverAsm.Model.End.Repr.addr_add, hsame _ (hno _), show 8 * 1 + i = 8 + i by omega]
      exact hk

/-- `res`' bytes copied from the slot by a leaf whose writes over `res` copy it (`copyOk`). -/
theorem copy_of_match {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d d1 : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (A.env g d ret) S d1) (hc : copyOk S = true)
    (hmap : ∀ i < 216, (d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i))).isSome)
    (hmem0 : (A.env g d ret).mem0 = d.dmem) :
    ∀ i < 216, d1.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i)) := by
  intro i hi
  have hb1 := base1 (rs_get hrs (by decide)) hfx d ret
  have hb0 : (A.env g d ret).base 0 = c.base := Env.base_eq (base0 (rs_get hrs (by decide)) hfx d ret)
  have hi' := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [hm.mem 1 c.res 296 hb1 i (by omega)]
  unfold memByte
  rcases hf : findWrite 1 i S.mem with _ | ⟨v, t⟩
  · rw [hf] at hi'
    cases hi'
  · rw [hf] at hi'
    cases v <;> try cases hi'
    rename_i r o n
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi'
    obtain ⟨⟨⟨rfl, hot⟩, htn⟩, hn8⟩ := hi'
    show some (byteOf ((A.env g d ret).load 0 o n) t) = _
    rw [byteOf_load htn hn8, hb0, hmem0, hot]
    cases hx : d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i)) with
    | none => have := hmap i hi; rw [hx] at this; cases this
    | some x => rfl

end

/-! ## 669 to `Program::new`'s call -/

section
variable [Host] {c : SC}

/-- **The facts before `Program::new`** in memory that agrees on the hint map's header (frame
bytes `616` to `664`) and on the blocks `start` owns. -/
theorem P669_frame {g : Nat → BitVec 64} {d d' : MachineData} (hP : P669 c g d)
    (hhdr : ∀ i, 616 ≤ i → i < 664 →
      d'.dmem.get? (c.base + BitVec.ofNat 64 i) = d.dmem.get? (c.base + BitVec.ofNat 64 i))
    (hag : ∀ b ∈ vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat, AgreeAt d.dmem d'.dmem b.1 b.2)
    (hb : SBase c (vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d') : P669 c g d' := by
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, -, hops, hmap, hwv, hpi⟩ := hP
  have hok : HintsTableOk d.dmem c.mapA := fun hm ↦
    (let ⟨_, _, _, _, _, hok, _⟩ := hmap.1 hm; hok) hm
  obtain ⟨hmap1, hHB⟩ := MapOk.frame hmap (fun i hi ↦ by
    show d'.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i) =
      d.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hhdr _ (by omega) (by omega))
    (fun b hb' ↦ hag b (List.mem_append_left _ (List.mem_append_right _ hb'))) hok
  obtain ⟨hwv1, hWB⟩ := WitVec.frame hwv fun b hb' ↦ hag b (List.mem_append_right _ hb')
  refine ⟨o, prog, byPc, w, hlead, h100, hlt, ?_, OpsVec.frame hops fun h0 ↦
    hag _ (List.mem_append_left _ (List.mem_append_left _ (vecBlock_mem h0))), hmap1, hwv1, hpi⟩
  rw [hHB, hWB]
  exact hb

/-- **669**: `RBX` (the instructions' capacity, below `2^63`) is not the niche; the compiled
program built at `480(%rsp)`, to `Program::new`'s call (693). -/
theorem h669_final (h : SHyp c) (hp : Placed code c.k) (hPN' : Ends c hPN (P669 c)) :
    Ends c h669 (P669 c) := by
  intro g s hA
  have hP := hA.p
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, hb, hops, hmap, hwv, hpi⟩ := hA.p
  have hrs : h669.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  refine At2.walk hp hA wH669 ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨_, hc, _⟩ ↦ ?_, fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `RBX` the niche: the instructions' capacity is below `2^63`.
    exfalso
    have h33 : g 33 = BitVec.ofNat 64 18446744073709551615 := cmpEq_true hc.1
    have hcap : (g 33).toNat < 2 ^ 63 := hops.2.2.1
    rw [h33, BitVec.toNat_ofNat] at hcap
    exact absurd hcap (by decide)
  · -- The compiled program built: to 693.
    refine hPN' _ s1 (edge_step h hrs hA hb hm hpc (B := hPN) (P' := P669 c) (σs := []) (p := 6)
      (lim := limPN) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide +kernel)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
    show P669 c g s1.data
    refine P669_frame hP (fun i h1 h2 ↦ hsame _ (frame_not_in h hrs hA.fixed (by omega) fun q hq ↦ by
        simp only [limPN, List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨rfl, by simp only; omega⟩))
      (fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel)
        (let ⟨_, _, ht0, _⟩ := hb.2.1; (ht0.2 b hb').2.1 i hi))) hb1

end

/-! ## `Program::new`'s call (693) -/

section
variable [Host] {c : SC}

/-- **693**: `Program::new` called on the compiled program at `480(%rsp)`; its return at 694
(or a stop). -/
theorem hPN_final (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64}
    (C : StartCallees c.rt c.S c.H c.SM tb) (hD : (rspOf c.m0).toNat % 16 = 8)
    (hB0 : StackOffLive c.σ₀ (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)) (c.S + fsz + 8))
    (hC : ∀ b ∈ c.σ₀.live, Apart b.1 b.2 ProgramNew.tablesRegion.1 56)
    (hF : RegionsApart [ProgramNew.tablesRegion] (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      ProgramNew.jumpTables.map fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)))
    (h694e : Ends c h694 (P694 c)) : Ends c hPN (P669 c) := by
  intro g s hA
  obtain ⟨o, prog, byPc, w, hlead, h100, hlt, hb, hops, hmap, hwv, hpi⟩ := hA.p
  have hrs : hPN.rs.take 6 = baseRs := rfl
  have hA0 : hPN.rs[0]? = some (17, fsz + 8) := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  refine At2.walk hp hA wPN ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  -- The leaf: the return address pushed.
  have hw : writesWithin wPN.S0 [(0, 0, 8)] = true := by decide +kernel
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn1, ht1, hlf1⟩, hR1, hH1, hag1⟩ := hb1
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (o := 0) (by decide +kernel)
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 616 :=
    leaf_ptr0 hA0 hA.fixed hm (o := 616) (by decide +kernel)
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 488 :=
    leaf_ptr0 hA0 hA.fixed hm (o := 488) (by decide +kernel)
  have hsameF : ∀ i, 8 ≤ i → i < fsz + 8 →
      s1.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun i h8 hi ↦ hsame _ (frame_not_ret h hrs hA.fixed h8 hi)
  -- The blocks: the compiled program's `cbl`, the witness's `wbl`.
  set cbl := vecBlock 48 (g 33).toNat (g 34).toNat ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA
    with hcblD
  set wbl := wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat with hwblD
  have htodo : ∀ b ∈ cbl ++ wbl, b ∈ σ.live ∧ ProverX64V3Clmul.Shim.FreshB c.rc b ∧ 0 < b.2 :=
    fun b hb' ↦ let ⟨hl, hfr, _, hpos⟩ := ht1.2 b hb'; ⟨hl, hfr, hpos⟩
  have hsameB : ∀ b ∈ cbl ++ wbl, ∀ i < b.2,
      s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel) ((htodo b hb').2.1 i hi))
  have hlt64 : ∀ b ∈ cbl ++ wbl, b.2 < 2 ^ 64 := fun b hb' ↦
    Nat.lt_trans (hn1.2.1.2.2 b (htodo b hb').1).2.2.2.1 (by decide)
  have hcblT : TodoOk c.rc σ cbl s1.data.dmem s1.data.dmem :=
    ⟨ht1.1.sublist (List.sublist_append_left _ _), fun b hb' ↦ ht1.2 b (List.mem_append_left _ hb')⟩
  -- The compiled program's 128 bytes.
  set cbs := (List.range 128).map fun i ↦ (s.data.dmem.get? (c.base + BitVec.ofNat 64 (488 + i))).getD 0
    with hcbsD
  have hlen : cbs.length = 128 := by simp [hcbsD]
  have hbytesS : BytesAt s.data.dmem (c.base + BitVec.ofNat 64 488) cbs := by
    intro i hi
    rw [hlen] at hi
    simp only [hcbsD, List.getElem_map, List.getElem_range]
    rw [ProverAsm.Model.End.Repr.addr_add]
    have hm0 := hA.kept _ (held_frame h (show 488 + i < fsz + 8 by omega)).1
    cases hx : s.data.dmem.get? (c.base + BitVec.ofNat 64 (488 + i)) with
    | none => rw [hx] at hm0; cases hm0
    | some x => rfl
  have hbytes1 : BytesAt s1.data.dmem (c.base + BitVec.ofNat 64 488) cbs := fun i hi ↦ by
    rw [hlen] at hi
    rw [ProverAsm.Model.End.Repr.addr_add, hsameF _ (by omega) (by omega), ← ProverAsm.Model.End.Repr.addr_add]
    exact hbytesS i (by rw [hlen]; exact hi)
  have hW8 : ∀ X (v : Sym), slotW X v ∈ hPN.words → 480 ≤ X → X + 8 ≤ 608 →
      Repr.bsWord cbs (X - 480) 8 = (v.eval (hPN.envAt c.k g s.data)).toNat := by
    intro X v hX h1 h2
    rw [bsWord_of_bytes hbytesS (by rw [hlen]; omega), ProverAsm.Model.End.Repr.addr_add,
      show 488 + (X - 480) = slot X by unfold slot; omega]
    exact word_bytes fun i hi ↦ by rw [Repr.addr_add]; exact frame_bytes hA0 hA hX i hi
  have w0 : Repr.bsWord cbs 0 8 = (g 33).toNat := hW8 480 (.var 33) (by decide +kernel) (by omega) (by omega)
  have w8 : Repr.bsWord cbs 8 8 = (g 34).toNat := hW8 488 (.var 34) (by decide +kernel) (by omega) (by omega)
  have w16 : Repr.bsWord cbs 16 8 = (g 35).toNat := hW8 496 (.var 35) (by decide +kernel) (by omega) (by omega)
  have w24 : Repr.bsWord cbs 24 8 = 0 := hW8 504 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w40 : Repr.bsWord cbs 40 8 = 0 := hW8 520 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w48 : Repr.bsWord cbs 48 8 = 0 := hW8 528 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w64 : Repr.bsWord cbs 64 8 = 0 := hW8 544 (.lit 0) (by decide +kernel) (by omega) (by omega)
  have w72 : Repr.bsWord cbs 72 8 = (g 44).toNat := hW8 552 (.var 44) (by decide +kernel) (by omega) (by omega)
  have w80 : Repr.bsWord cbs 80 8 = (g 45).toNat := hW8 560 (.var 45) (by decide +kernel) (by omega) (by omega)
  have w96 : Repr.bsWord cbs 96 8 = (g 47).toNat := hW8 576 (.var 47) (by decide +kernel) (by omega) (by omega)
  have w120 : Repr.bsWord cbs 120 4 = c.hd.mainFrame := by
    rw [bsWord_of_bytes hbytesS (by rw [hlen]; omega), ProverAsm.Model.End.Repr.addr_add,
      word4_bytes (x := BitVec.ofNat 64 c.hd.mainFrame) fun i hi ↦ ?_]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), Nat.mod_eq_of_lt hlt]
    · have hk := frame_bytes hA0 hA (X := 600) (n := 4) (v := .un .trunc .W32 (.var 100))
        (by decide +kernel) i hi
      rw [show 488 + 120 = slot 600 from rfl, Repr.addr_add, hk, ev_trunc32,
        byteOf_trunc32 _ hi]
      show some (byteOf (g 100) i) = _
      rw [show g 100 = BitVec.ofNat 64 c.hd.mainFrame by
        apply BitVec.eq_of_toNat_eq; rw [h100, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]]
  -- The hint map's header.
  have hfld : ∀ k, k < 6 → fieldOf s.data.dmem c.mapA k = (g (44 + k)).toNat := by
    intro k hk
    have := slot_field (X := 608) (k := k) (v := .var (44 + k)) hA0 hA (by
      interval_cases k <;> decide +kernel)
    exact this
  have hok : HintsTableOk s.data.dmem c.mapA := fun hm ↦
    (let ⟨_, _, _, _, _, hok, _⟩ := hmap.1 hm; hok) hm
  -- The buckets lie in the table's block, a live block.
  have hbuck : fieldOf s.data.dmem c.mapA 1 ≠ 0 → ∀ i ≤ fieldOf s.data.dmem c.mapA 1,
      Mapped s.data.dmem (Repr.bucketAt (fieldOf s.data.dmem c.mapA 0) i) 32 := by
    intro hm i hi
    obtain ⟨ctrl, t, mp, hraw, -, -, -, -, -, -⟩ := hmap.1 hm
    have hc0 : fieldOf s.data.dmem c.mapA 0 = ctrl.toNat := by
      have := hraw.ptr.2; rw [← this]; unfold fieldOf; simp
    have hc1 : fieldOf s.data.dmem c.mapA 1 = t.mask := hraw.mask.2
    have hT : (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)), 33 * (t.mask + 1) + 16) ∈
        ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA := by
      unfold ProverAsm.Model.End.hintsBlocks
      rw [hc1, show BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 0) = ctrl by rw [hc0]; simp]
      simp only [show t.mask ≠ 0 from hc1 ▸ hm, ↓reduceIte]
      exact List.mem_append_right _ List.mem_cons_self
    have hTl := htodo _ (List.mem_append_left _ (List.mem_append_right _ hT))
    have hmT := (hn1.2.1.2.2 _ hTl.1).1
    rw [hc1] at hi
    intro j hj
    unfold Repr.bucketAt
    rw [hc0, BitVec.ofNat_toNat, BitVec.setWidth_eq, bucket_addr ctrl hi, Repr.addr_add,
      ← hsameB _ (List.mem_append_left _ (List.mem_append_right _ hT)) _ (by
        have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
        simp only; omega)]
    exact hmT _ (by
      have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
      simp only; omega)
  obtain ⟨hs, hperm, hHA⟩ := MapOk.hintsAt hmap hbuck
  rw [hfld 0 (by omega), hfld 1 (by omega), hfld 3 (by omega)] at hHA
  -- The compiled program's blocks and facts through the restriction.
  have hHB : ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA =
      Repr.hintsBlocks s.data.dmem (g 44).toNat (g 45).toNat (g 47).toNat := by
    rw [hintsBlocks_bridge, hfld 0 (by omega), hfld 1 (by omega), hfld 3 (by omega)]
  have hRs : ∀ b ∈ cbl, ∀ i < b.2, (Repr.restrict s.data.dmem cbl).get? (b.1 + BitVec.ofNat 64 i) =
      s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦
    Repr.restrict_of_mem hb' hi (Nat.lt_trans hi (hlt64 b (List.mem_append_left _ hb')))
  obtain ⟨hHAr, hHBr⟩ := HintsAt.frame hHA (fun b hb' i hi ↦ hRs b (by
    rw [hcblD, hHB]; exact List.mem_append_right _ hb') i hi)
  have hcbS : cbl = Repr.compiledBlocks cbs (Repr.restrict s.data.dmem cbl) := by
    unfold Repr.compiledBlocks
    rw [w0, w8, w72, w80, w96, hHBr, ← hHB]
  have hcaS : Repr.CompiledAt (Repr.restrict s.data.dmem cbl) cbs prog hs := by
    refine ⟨by rw [w16]; exact hops.1, ?_, w24, w40, w48, w64, by rw [w72, w80, w96]; exact hHAr⟩
    rw [w0, w8]
    exact VecBody.frame hops.2 (fun h0 i hi ↦ (hRs _ (List.mem_append_left _ (vecBlock_mem h0)) i hi))
      fun _ _ hae hop ↦ OpAt.frame hae hop
  have hres1 : Repr.restrict s1.data.dmem cbl = Repr.restrict s.data.dmem cbl :=
    Repr.restrict_congr fun b hb' i hi ↦ hsameB b (List.mem_append_left _ hb') i hi
  have hpre := programNew_pre h hD hB0 hC hF hn1 hlf1 hk1 hrsp1 hdf1 hag1 hcblT hrdi hrsi hlen hbytes1
    (by rw [hres1]; exact hcbS) (by rw [hres1]; exact hcaS)
  -- The call.
  have hTnw := static_nw h (List.mem_append_left _ tablesRegion_mem)
  have hGT : ∀ a, InRange ProgramNew.tablesRegion.1 56 a → c.SM a := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hTnw.1 ha
    exact h.smTables _ List.mem_cons_self i hi
  have hGC : ∀ a, InRegions cbl a → c.rc.Fresh a := fun a ⟨b, hb', ha⟩ ↦ by
    have hbl := htodo b (List.mem_append_left _ hb')
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn1.2.1.2.2 b hbl.1).2.1 ha
    exact hbl.2.1 i hi
  have hG : ∀ a, (InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) → c.rc.Fresh a ∨ c.SM a :=
    fun a ha ↦ ha.elim (fun ht ↦ .inr (hGT a ht)) fun hc ↦ .inl (hGC a hc)
  have hWF : ∀ a, (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨ InRange (c.base + BitVec.ofNat 64 488) 128 a) →
      InRange c.base (fsz + 8) a := by
    rintro a (ha | ha)
    · exact inFrame_of h (o := 616) (by omega) ha
    · exact inFrame_of h (o := 488) (by omega) ha
  have hWlim : ∀ a, (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨ InRange (c.base + BitVec.ofNat 64 488) 128 a) →
      InLim (hPN.envAt c.k g s.data) [(0, 488, 832)] a := by
    rintro a (ha | ha)
    · exact inLim_frame h hrs hA.fixed (lo := 488) (hi := 832) (by omega) (by omega) (by omega) ha
    · exact inLim_frame h hrs hA.fixed (lo := 488) (hi := 832) (by omega) (by omega) (by omega) ha
  -- A block of `start`'s other than the compiled program's is kept by the call.
  have hkeepW : ∀ {σ' : RtState} {W : BitVec 64 → Prop} {s2 : MachineState},
      RtPost c.rt c.S σ σ' W s1.data s2.data →
      (∀ a, W a → InRange c.base (fsz + 8) a ∨ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) →
      ∀ b ∈ wbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro σ' W s2 hrp hW b hb' i hi
    have hbw := htodo b (List.mem_append_right _ hb')
    refine block_kept h hn1 hrsp1 hrp hbw.1 hbw.2.1 (fun j hj hx ↦ ?_) i hi
    rcases hW _ hx with hx | hx | ⟨b', hb'', hx⟩
    · exact frame_not_fresh h hx (hbw.2.1 j hj)
    · obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hTnw.1 hx
      exact (static_byte h (List.mem_append_left _ tablesRegion_mem) hk).2.1 (he ▸ hbw.2.1 j hj)
    · have hne : b ≠ b' := fun he ↦ List.disjoint_of_nodup_append ht1.1 hb'' (he ▸ hb')
      have hbl' := htodo b' (List.mem_append_left _ hb'')
      obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists (hn1.2.1.2.2 b' hbl'.1).2.1 hx
      exact live_apart hn1.2.1 hbw.1 hbl'.1 hne hj hk he
  have hspec := C.programNew σ cbs prog hs cbl
  refine (At2.callS (Stp := AtStop) hA hm hpc
    (Pc := ProgramNew.ProgramNewPre c.rt c.S σ cbs prog hs cbl)
    (Qc := fun m m' ↦ ProgramNew.ProgramNewPost c.rt c.S σ cbs prog cbl m m' ∧ HoleKept m m')
    hspec hpre (B := h694) rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := [(0, 488, 832)]) (cp := [])
    (Rc := Rc c σ (fun a ↦ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) s1.data)
    (by decide +kernel) fun s2 hq ↦ ?_).bind fun s2 h2 ↦
      h2.elim (fun hA2 ↦ h694e _ s2 hA2) fun hs ↦ .done _ (.inr hs)
  obtain ⟨hpost, hH2⟩ := hq
  unfold ProgramNew.ProgramNewPost at hpost
  dsimp only at hpost
  rw [hrdi, hrsi] at hpost
  obtain ⟨σ', hdf2, -, hcase⟩ := hpost
  have hgC : gC [] [] [] (hPN.envAt c.k g s.data) s2.data = g := rfl
  -- What both cases give: the call's effect, the witness kept, the runtime after it.
  have hcommon : ∀ {W : BitVec 64 → Prop}, RtPostW c.rt c.S σ σ' W s1.data s2.data →
      (∀ a, W a → (InRange (c.base + BitVec.ofNat 64 616) 216 a ∨
        InRange (c.base + BitVec.ofNat 64 488) 128 a) ∨ InRange ProgramNew.tablesRegion.1 56 a ∨
        InRegions cbl a) →
      CallEff (hPN.envAt c.k g s.data) c.Out c.m0 h694 g 6 [(0, 488, 832)]
          (Rc c σ (fun a ↦ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a) s1.data)
          s1.data s2.data ∧
        RtNow c.rc σ' s2.data.dmem ∧ Kept c.m0.dmem s2.data.dmem ∧
        (∀ p, c.R p → (c.m0.dmem.get? p).isSome → s2.data.dmem.get? p = c.m0.dmem.get? p) ∧
        HoleKept c.m0 s2.data ∧ WitVec s2.data.dmem g w ∧
        wBlocks s2.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat = wbl ∧
        ∀ b ∈ wbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
          s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro W hrp hW
    have hce := callEff_rtSM h hrs rfl hA hrp.1 hn1.2.2.2 hk1 hrsp1 (clim := [(0, 488, 832)])
      (G := fun a ↦ InRange ProgramNew.tablesRegion.1 56 a ∨ InRegions cbl a)
      (fun a ha ↦ (hW a ha).elim (fun hf ↦ .inl (hWlim a hf)) .inr) hG
      (fun r _ _ h6 hr ↦ absurd (regions_lt hr) (by show ¬ r < 6; omega)) (B := h694) (g' := g) (p := 6)
    have hwk : ∀ b ∈ wbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦ by
      rw [hkeepW hrp.1 (fun a ha ↦ (hW a ha).elim (fun hf ↦ .inl (hWF a hf)) .inr) b hb' i hi,
        hsameB b (List.mem_append_right _ hb') i hi]
    obtain ⟨hwv2, hWB2⟩ := WitVec.frame hwv fun b hb' i hi ↦ hwk b hb' i hi
    refine ⟨hce, rtNow_post hrp.1 hn1.2.2.2 hk1 fun a ho _ hno hm ↦ ?_, hk1.trans hrp.1.1.2,
      areas_kept h hn1 hk1 hrsp1 hrp.1 (fun a ha ↦ ?_) hR1, hH1.trans hH2, hwv2, hWB2, hwk⟩
    · rcases hrp.2 a ho with h' | h'
      · exact absurd h' hno
      · rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm
    · rcases hW a ha with hf | ht | hc
      · exact .inl (hWF a hf)
      · exact .inr (.inl (hGT a ht))
      · exact .inr (.inr (hGC a hc))
  have hbd : ∀ q ∈ h694.bounds, (q.1.eval (h694.envAt c.k g s2.data)).toNat < q.2 := by
    intro q hq
    have henv : (h694.envAt c.k g s2.data).base 0 = g 17 :=
      Env.base_eq (n := fsz + 8) (by show (h694.regions _)[0]? = _; rw [Cut.regions_get]; rfl)
    change q ∈ alignB at hq
    simp only [alignB, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact align_ok h hD hA.fixed _ henv (by decide) (by decide)
  have hcv : (hPN.dirty ++ [(0, 0, 8)] ++ [(0, 488, 832)]).all (covered [] (exOf [] []) hPN h694) = true := by
    decide +kernel
  have hdirty : ∀ a, InLim (hPN.envAt c.k g s.data) (hPN.dirty ++ [(0, 0, 8)] ++ [(0, 488, 832)]) a ∨ False →
      InLim (h694.envAt c.k g s2.data) h694.dirty a ∨ False ∨ c.Out a ∨ Unm c.m0 a := fun a h' ↦
    .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ s2.data) hcv (h'.elim id False.elim))
  rw [hgC]
  have hwnd : wbl.Nodup := ht1.1.sublist (List.sublist_append_right _ _)
  have hwnc : ∀ b ∈ wbl, b ∉ cbl := fun b hb' hc ↦ List.disjoint_of_nodup_append ht1.1 hc hb'
  cases hpe : ProgramNew.programNewE prog with
  | error e =>
    rw [hpe] at hcase
    obtain ⟨hrp, hniche, -, -, hkeep, -⟩ := hcase
    obtain ⟨hce, hn2, -, hR2, hH, hwv2, hWB2, hwk⟩ := hcommon hrp fun a ha ↦ by
      rcases ha with (hf | hf | ht) | hc
      · exact .inl (.inl hf)
      · exact .inl (.inr hf)
      · exact .inr (.inl ht)
      · exact .inr (.inr hc)
    refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by decide +kernel),
      fun _ hq ↦ (List.not_mem_nil hq).elim, hbd, hdirty, o, prog, byPc, w, hlead, hwv2, hpi, ?_⟩
    rw [hpe]
    refine ⟨hniche, ?_⟩
    rw [hWB2]
    refine ⟨hdf2, ⟨σ', hn2, ⟨hwnd, fun b hb' ↦ ?_⟩, trivial⟩, hR2, hH, fun r hr ↦ absurd hr List.not_mem_nil⟩
    obtain ⟨hl, hfr, hpos⟩ := htodo b (List.mem_append_right _ hb')
    exact ⟨hkeep b hl (hwnc b hb'), hfr, fun _ _ ↦ rfl, hpos⟩
  | ok stacked =>
    rw [hpe] at hcase
    obtain ⟨hrp, hne, bs, nbl, hlenb, hbs, htake, hnbl, hst, hown, hkeepL, -⟩ := hcase
    obtain ⟨hce, hn2, -, hR2, hH, hwv2, hWB2, hwk⟩ := hcommon hrp fun a ha ↦ by
      rcases ha with hf | hf | ht
      · exact .inl (.inl hf)
      · exact .inl (.inr hf)
      · exact .inr (.inl ht)
    refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by decide +kernel),
      fun _ hq ↦ (List.not_mem_nil hq).elim, hbd, hdirty, o, prog, byPc, w, hlead, hwv2, hpi, ?_⟩
    rw [hpe]
    -- The compiled program's blocks, kept.
    have hck : ∀ b ∈ cbl, ∀ i < b.2, s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦ by
      have hbl := htodo b (List.mem_append_left _ hb')
      rw [block_kept h hn1 hrsp1 hrp.1 hbl.1 hbl.2.1 (fun j hj hx ↦ ?_) i hi,
        hsameB b (List.mem_append_left _ hb') i hi]
      rcases hx with hx | hx | hx
      · exact frame_not_fresh h (inFrame_of h (o := 616) (by omega) hx) (hbl.2.1 j hj)
      · exact frame_not_fresh h (inFrame_of h (o := 488) (by omega) hx) (hbl.2.1 j hj)
      · obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hTnw.1 hx
        exact (static_byte h (List.mem_append_left _ tablesRegion_mem) hk).2.1 (he ▸ hbl.2.1 j hj)
    have hnblL : ∀ b ∈ nbl, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ i < b.2,
        σ.own (b.1 + BitVec.ofNat 64 i) ∨ (s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
      fun b hb' ↦ let ⟨hpos, hl, hi⟩ := hown.2 b hb'; ⟨hl, hpos, hi⟩
    have hlt' : ∀ b ∈ cbl ++ nbl, b.2 < 2 ^ 64 := by
      intro b hb'
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact hlt64 b (List.mem_append_left _ hb')
      · exact Nat.lt_trans (hn2.2.1.2.2 b (hnblL b hb').1).2.2.2.1 (by decide)
    have hHok : HintsTableOk s2.data.dmem (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 72) := by
      refine (hints_congr (B := ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA)
        (fun b hb' i hi ↦ hck b (List.mem_append_right _ hb') i hi) (fun _ hx ↦ hx)
        (fun k hk ↦ ?_) hok).2
      rw [fieldOf_bytes hbs (o := 72) (k := k) (by omega), bsWord_take htake (by omega), hfld k (by omega)]
      interval_cases k
      · exact hW8 552 (.var 44) (by decide +kernel) (by omega) (by omega)
      · exact hW8 560 (.var 45) (by decide +kernel) (by omega) (by omega)
      · exact hW8 568 (.var 46) (by decide +kernel) (by omega) (by omega)
      · exact hW8 576 (.var 47) (by decide +kernel) (by omega) (by omega)
    refine ⟨hne, ⟨⟨prog, hs, c.hd.mainFrame, w, (ProverAsm.Model.Shim.eOf (c.hd.publicInput.take 3),
      ProverAsm.Model.Shim.eOf (c.hd.publicInput.drop 3))⟩, stacked⟩, cbl ++ nbl, ⟨hs, hperm, rfl⟩,
      programAt_new (d0 := s.data.dmem) hcaS hcbS w120 (fun b hb' i hi ↦ hck b hb' i hi) hlenb hbs
        htake hnbl hst hlt' hHok, ?_⟩
    rw [hWB2]
    -- The blocks `start` owns: the compiled program's, the new ones, the witness's.
    have hnew : ∀ b ∈ nbl, b ∉ cbl ++ wbl := fun b hb' hold ↦ by
      obtain ⟨-, hpos, hi⟩ := hnblL b hb'
      have hbo := htodo b hold
      rcases hi 0 hpos with ho | hu
      · exact hn1.2.1.1 b hbo.1 0 hpos ho
      · have := (hn1.2.1.2.2 b hbo.1).1 0 hpos
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
    have hnd : (cbl ++ nbl ++ wbl).Nodup := by
      have h1 : (nbl ++ (cbl ++ wbl)).Nodup :=
        List.nodup_append.mpr ⟨hown.1, ht1.1, fun a ha b hb' hab ↦ hnew a ha (hab ▸ hb')⟩
      have hp : (cbl ++ nbl ++ wbl).Perm (nbl ++ (cbl ++ wbl)) := by
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      exact hp.nodup_iff.mpr h1
    refine ⟨hdf2, ⟨σ', hn2, ⟨hnd, fun b hb' ↦ ?_⟩, trivial⟩, hR2, hH, fun r hr ↦ absurd hr List.not_mem_nil⟩
    rcases List.mem_append.mp hb' with hb' | hb'
    · rcases List.mem_append.mp hb' with hb' | hb'
      · obtain ⟨hl, hfr, hpos⟩ := htodo b (List.mem_append_left _ hb')
        exact ⟨hkeepL b hl, hfr, fun _ _ ↦ rfl, hpos⟩
      · obtain ⟨hl, hpos, hi⟩ := hnblL b hb'
        exact ⟨hl, fun i hi' ↦ fresh_of_new hn1 hk1 (hi i hi'), fun _ _ ↦ rfl, hpos⟩
    · obtain ⟨hl, hfr, hpos⟩ := htodo b (List.mem_append_right _ hb')
      exact ⟨hkeepL b hl, hfr, fun _ _ ↦ rfl, hpos⟩

end

section
variable [Host] {c : SC}

/-- **694**: the slot's niche word, then the witness's drop and `BAD_PROGRAM`; else the program
copied into `res` and the return, the run's end. -/
theorem h694_final (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64}
    (C : StartCallees c.rt c.S c.H c.SM tb) : Ends c h694 (P694 c) := by
  intro g s hA
  obtain ⟨o, prog, byPc, w, hlead, hwv, hpi, hcase⟩ := hA.p
  have hrs : h694.rs.take 6 = baseRs := rfl
  have hA0 : h694.rs[0]? = some (17, fsz + 8) := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hf : fsz = 976 := rfl
  have hb0 : (h694.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  have hslot : (Sym.load 0 616 8).eval (h694.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf s.data.dmem c.slotA 0) := by
    show (h694.envAt c.k g s.data).load 0 616 8 = _
    rw [Callees.load8, hb0]
    unfold fieldOf SC.slotA
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hflt : fieldOf s.data.dmem c.slotA 0 < 2 ^ 64 := ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  refine At2.walk hp hA wH694 ⟨rfl, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The slot's niche: `Program::new` failed.
    have hn : fieldOf s.data.dmem c.slotA 0 = 2 ^ 64 - 1 := by
      have e := cmpEq_true hc.1
      rw [hslot] at e
      exact niche_of_eq hflt e
    cases hpe : ProgramNew.programNewE prog with
    | ok stacked =>
      rw [hpe] at hcase
      exact absurd hn hcase.1
    | error e =>
      rw [hpe] at hcase
      obtain ⟨-, hb⟩ := hcase
      have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 :=
        leaf_ptr0 hA0 hA.fixed hm (o := 24) (by decide +kernel)
      have hfw : ∀ k, k < 3 → fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) k = (g (52 + k)).toNat := by
        intro k hk
        exact slot_field (X := 16) (k := k) (v := .var (52 + k)) hA0 hA (by interval_cases k <;> decide +kernel)
      have hwok : WitnessVecOk s.data.dmem (c.base + BitVec.ofNat 64 24) :=
        witnessVecOk_of (by rw [hfw 2 (by omega), hfw 0 (by omega)]; exact hwv.2.2.1)
          (by rw [hfw 1 (by omega), hfw 2 (by omega)]; exact hwv.2.2.2.2)
      have hwbl : wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat =
          wBlocks s.data.dmem (fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 1)
            (fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 2)
            (fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 0) := by
        rw [hfw 0 (by omega), hfw 1 (by omega), hfw 2 (by omega)]
      refine (give_call h hrs rfl rfl hA hb hm hpc (B := h743) rfl (lim := [(0, 0, 8), (1, 0, 12)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
        (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
        (G := wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat) (todo' := [])
        (fun b hb' ↦ hb') List.nodup_nil (fun b hb' ↦ absurd hb' List.not_mem_nil)
        (fun σ ↦ C.witnessVecDrop σ _)
        (fun σ hn ht hpre hdf hk hrsp hsame ↦ witDropAt_pc h (o := 24) rfl (by omega) (by omega) hrs hA
          (fun b hb' ↦ hb') ht.1 hwok (by rw [hwbl]; exact wBlocks_free _ _)
          (fun r hr ↦ by rw [hwbl]; exact wBlocks_reads hwok r hr) (by decide +kernel)
          (fun i h1 h2 ↦ frame_not_in1 h hrs hA.fixed (by omega) fun q hq ↦ by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
            rcases hq with rfl | rfl
            · exact .inr ⟨rfl, .inl (by simp only; omega)⟩
            · exact .inl ⟨rfl, by simp only; omega⟩)
          hrdi σ hn ht hpre hdf hk hrsp hsame)
        (fun s2 hb2 _ _ ↦ ⟨o, start_bad hlead hpe, hb2⟩) nil_statics
        (fun _ _ _ _ _ _ ↦ trivial)).bind fun s2 h2 ↦ h743_final h hp _ s2 h2
  · -- Not the niche: the program copied into `res`, the return.
    have hn : fieldOf s.data.dmem c.slotA 0 ≠ 2 ^ 64 - 1 := fun he ↦ by
      have e := cmpEq_false hc.1
      rw [hslot, he, niche_lit] at e
      exact e rfl
    cases hpe : ProgramNew.programNewE prog with
    | error e =>
      rw [hpe] at hcase
      exact absurd hcase.1 hn
    | ok stacked =>
      rw [hpe] at hcase
      obtain ⟨hne, p', bl, hperm, hprog, hb⟩ := hcase
      have hw : writesWithin wH694.S1 [(1, 0, 296)] = true := by decide +kernel
      obtain ⟨⟨hdf1, ⟨σ', hn1, ht1, -⟩, -⟩, -, hsame⟩ :=
        leaf_base h h.got hrs hA hm hw (by decide +kernel) hb nil_statics
      have hres1 : (h694.envAt c.k g s.data).regions[1]? = some (c.res, 296) :=
        base1 (rs_get hrs (by decide)) hA.fixed s.data _
      have hfr : ∀ b ∈ bl ++ wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, ∀ i < b.2,
          s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
        fun b hb' i hi ↦ hsame _ (fresh_not_lim h hrs hA.fixed (by decide +kernel)
          (let ⟨_, _, ht0, _⟩ := hb.2.1; (ht0.2 b hb').2.1 i hi))
      have hcopy := copy_of_match hrs hA.fixed hm copy694
        (fun i hi ↦ hA.kept _ (held_frame h (by omega)).1) rfl
      have hprog1 : shimRepr.programAt s1.data.dmem c.res p' bl :=
        ProgramRepr.programAt_copy hprog (fun i hi ↦ by
          show _ = s.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
          rw [Repr.addr_add]
          exact hcopy i hi) fun b hb' i hi ↦ hfr b (List.mem_append_left _ hb') i hi
      obtain ⟨hwv1, hWB⟩ := WitVec.frame hwv fun b hb' i hi ↦ hfr b (List.mem_append_right _ hb') i hi
      have hword : ∀ (k : Nat) (v : Sym), (∀ i < 8, findWrite 1 (8 * k + i) wH694.S1.mem = some (v, i)) →
          8 * k + 8 ≤ 296 → fieldOf s1.data.dmem c.res k = (v.eval (h694.envAt c.k g s.data)).toNat :=
        fun k v hv hk ↦ by
          rw [← field_shift]
          exact written_word hm hres1 hk hv
      have f27 := hword 27 (.var 52) (by decide +kernel) (by omega)
      have f28 := hword 28 (.var 53) (by decide +kernel) (by omega)
      have f29 := hword 29 (.var 54) (by decide +kernel) (by omega)
      have f30 := hword 30 (.ptr 3 0) (by decide +kernel) (by omega)
      have hcons : start c.hd c.ct o = .ok (progOf c prog byPc w stacked, []) := start_ok hlead hpe
      have hf0 : fieldOf s1.data.dmem c.res 0 = fieldOf s.data.dmem c.slotA 0 := by
        unfold fieldOf
        refine ProverAsm.Model.End.wordOf_shift fun t ht ↦ ?_
        rw [Repr.addr_add, Repr.addr_add, Nat.mul_zero, Nat.zero_add, hcopy t (by omega)]
        unfold SC.slotA
        rw [Repr.addr_add]
      refine .done _ (exit_final h hA hrs rfl (by decide +kernel) hb.1 hm hpc (lim := [(1, 0, 296)])
        (by decide +kernel) (by decide) hn1 hb.2.2.2.1 (startPost_of h (o := o) ?_))
      unfold StartRes
      rw [hcons]
      have h52 : (g 52).toNat = ((Sym.var 52).eval (h694.envAt c.k g s.data)).toNat := rfl
      refine ⟨by rw [hf0]; exact hne, p', bl, hperm, hprog1, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, ?_⟩
      · rw [f28]; exact hwv1.1
      · rw [f29]; exact hwv1.2.1
      · rw [f29, f27]; exact hwv1.2.2.1
      · rw [f27]; exact hwv1.2.2.2.1
      · rw [f28, f29]; exact hwv1.2.2.2.2
      · rw [f30]
        show (Env.base _ 3 + BitVec.ofInt 64 0).toNat = _
        have hb3 : (h694.envAt c.k g s.data).base 3 = c.outp :=
          Env.base_eq (base3 (rs_get hrs (by decide)) hA.fixed s.data _)
        rw [hb3]
        simp
      · rw [← inW_pi c hj, ← hpi j hj]
        interval_cases j
        · exact hword 31 (.var 101) (by decide +kernel) (by omega)
        · exact hword 32 (.var 102) (by decide +kernel) (by omega)
        · exact hword 33 (.var 103) (by decide +kernel) (by omega)
        · exact hword 34 (.var 104) (by decide +kernel) (by omega)
        · exact hword 35 (.var 105) (by decide +kernel) (by omega)
        · exact hword 36 (.var 106) (by decide +kernel) (by omega)
      · rw [f27, f28, f29]
        show Owned c.σ₀ c.m0 σ' (bl ++ wBlocks s1.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat)
        rw [hWB]
        exact ⟨ht1.1, fun b hb' ↦ let ⟨hl, hfrb, _, hpos⟩ := ht1.2 b hb'; ⟨hpos, hl, hfrb⟩⟩

end

/-! ## Phase H -/

section
variable [Host] {c : SC}

/-- **Phase H**: from `tail` to the run's end, given `StartPre`'s facts at the entry that
`Program::new`'s precondition reads: RSP `8` modulo `16` (D), the stack off the live blocks (B0),
`TABLES` apart from them (C) and from the read-only tables `Program::new`'s callees read (F). -/
theorem tailWalk (h : SHyp c) (hp : Placed code c.k) {tb : BitVec 64}
    (C : StartCallees c.rt c.S c.H c.SM tb) (hD : (rspOf c.m0).toNat % 16 = 8)
    (hB0 : StackOffLive c.σ₀ (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)) (c.S + fsz + 8))
    (hC : ∀ b ∈ c.σ₀.live, Apart b.1 b.2 ProgramNew.tablesRegion.1 56)
    (hF : RegionsApart [ProgramNew.tablesRegion] (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      ProgramNew.jumpTables.map fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length))) :
    TailWalk c :=
  tailWalk_of h hp C hD (h669_final h hp (hPN_final h hp C hD hB0 hC hF (h694_final h hp C)))

end


end

#guard_axioms MapOk.hintsAt
#guard_axioms tailWalk

end ProverX64V3Clmul.Shim.Start
