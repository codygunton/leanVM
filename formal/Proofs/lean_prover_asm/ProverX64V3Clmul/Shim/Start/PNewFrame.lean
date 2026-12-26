module

public import ProverX64V3Clmul.Shim.Start.TailWalk
public import ProverX64V3Clmul.Shim.Start.KitB
public import ProverAsm.Model.End.ReprTable
import ProverAsm.Heavy

/-!
# `start`'s phase H: the compiled program and the `Program` in other memory

- `MapOk.hintsAt`: the hint map's entries in its buckets' order (`HintsAt`, which `Program::new`'s
  precondition reads), a permutation of the entries it holds.
- The model: `Program::new` reads no oracle and fails only with `BAD_PROGRAM` (`start_ok`,
  `start_bad`).
- `programBlocks_eq`: a `Program`'s blocks, the drop's and the bytes'.
- `HintsAt.frame`, `CompiledAt.frame`, `bytecodeR_congr`: the compiled program and
  `bytecode.blocks` in memory that agrees on their blocks.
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
memory and its block not wrapping. -/
theorem MapOk.hintsAt [Kraken.Labels] {d : DataMem} {a : BitVec 64}
    {byPc : List (Nat × List RHint)} (h : MapOk c d a byPc)
    (hmap : fieldOf d a 1 ≠ 0 → ∀ i ≤ fieldOf d a 1, Mapped d (Repr.bucketAt (fieldOf d a 0) i) 32)
    (hnw : fieldOf d a 1 ≠ 0 → NoWrap (BitVec.ofNat 64 (fieldOf d a 0) - BitVec.ofNat 64 (32 * (fieldOf d a 1 + 1)))
      (33 * (fieldOf d a 1 + 1) + 16)) :
    ∃ hs, hs.Perm byPc ∧ Repr.HintsAt d (fieldOf d a 0) (fieldOf d a 1) (fieldOf d a 3) hs := by
  by_cases hm : fieldOf d a 1 = 0
  · obtain ⟨rfl, h3⟩ := h.2 hm
    exact ⟨[], List.Perm.refl _, fun _ ↦ ⟨rfl, h3⟩, fun h' ↦ absurd hm h'⟩
  have hmap' := hmap hm
  have hnw' := hnw hm
  obtain ⟨ctrl, t, mp, hraw, hrep, -, hitems, hnd, -, hfull⟩ := h.1 hm
  have h0 : fieldOf d a 0 = ctrl.toNat := by
    rw [← hraw.ptr.2]
    unfold fieldOf
    simp
  have h1 : fieldOf d a 1 = t.mask := hraw.mask.2
  have h3 : fieldOf d a 3 = t.items := hraw.items.2
  rw [h0, h1] at hmap' hnw'
  rw [h0, h1, h3]
  rw [h1] at hm
  obtain ⟨hpow, hal, hlow, hcm, hcnw, hpad, -, -⟩ := Repr.hintsLayout_of_table hraw hrep (fun b hb ↦ by
    simp only [HashTable.block, hm, ↓reduceIte, List.mem_singleton] at hb
    subst hb
    have hoff : HashTable.ctrlOff 32 (t.mask + 1) = 32 * (t.mask + 1) := by
      unfold HashTable.ctrlOff; omega
    dsimp only
    rw [hoff, show 32 * (t.mask + 1) + t.mask + 1 + 16 = 33 * (t.mask + 1) + 16 by omega]
    rwa [Repr.ofNat_toNat_eq] at hnw') hm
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
  refine ⟨F.map ent, ?_, fun h' ↦ absurd h' hm, fun _ ↦
    ⟨hpow, hal, hlow, hcm, hcnw, hpad, hFlen, by rw [List.length_map, hFlen], ?_⟩⟩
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
  -- Case by case on the tag (rule 36: no `rfl` across the two matches).
  have e1 : fieldOf d e 1 = u64At d e 8 := rfl
  have e2 : fieldOf d e 2 = u64At d e 16 := rfl
  have e3 : fieldOf d e 3 = u64At d e 24 := rfl
  unfold ProverAsm.Model.End.rhintBlocks Repr.rhintBlocks
  rw [u32_zero, e1, e2, e3]
  generalize ProverAsm.Runtime.wordOf d e 4 = w
  split <;> split <;> simp_all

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
  obtain ⟨hpow, hal, hlow, hmap, hcnw, hpad, hcnt, hlen, hel⟩ := h.2 hm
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
  have hctlG : AgreeAt d d' (BitVec.ofNat 64 ctrl) (mask + 16) := fun i hi ↦ by
    rw [ctrl_addr _ mask i]
    exact hT _ (by omega)
  have hctl : AgreeAt d d' (BitVec.ofNat 64 ctrl) (mask + 1) := fun i hi ↦ hctlG i (by omega)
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
  refine ⟨⟨fun h' ↦ absurd h' hm, fun _ ↦ ⟨hpow, hal, hlow, hctlG.mapped hmap, hcnw,
    fun j h1 h2 ↦ (hctlG.byteAt (by omega)).trans (hpad j h1 h2), by rw [hfull]; exact hcnt, hlen,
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

end

#guard_axioms MapOk.hintsAt

end ProverX64V3Clmul.Shim.Start
