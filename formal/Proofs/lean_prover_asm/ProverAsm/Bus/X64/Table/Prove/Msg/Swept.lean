module

public import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandJob
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith

/-!
# A table's first active round: the state after `expand`'s job

- `SlotsDone`: the workers' slots after the claims, and the state's vectors. `heldBy`: the scratches that the slots hold.
- `Swept`: the cut where both ways to the job's end join (2351, `IN_TASK` still set).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The job is done**, by the claims `cs`: each slot has its worker's sums, or none, and the state has its vectors. -/
structure SlotsDone (y : ExpandJob) (n : Nat) (cs : List Claim) (d : DataMem) : Prop where
  tiles : Tiles y.T 0 n cs
  slot : ∀ w < y.T, y.K.I w (cs.filter (·.worker == w)) d
  vecs : ∀ cl ∈ cs, y.Q cl [] d

/-- The blocks that the slots hold. -/
def heldBy (y : ExpandJob) (d : DataMem) : List (BitVec 64 × Nat) := (List.range y.T).flatMap fun w ↦ y.K.H w d

/-- A byte of a slot or of the state. -/
def Made (y : ExpandJob) (q : BitVec 64) : Prop := InRange y.slots (1280 * y.T) q ∨ InRange y.base (192 * (2 * y.side)) q

/-- **After the job** (2351): the words of the state's buffer, the slots with their blocks, the registers. -/
structure Swept [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  buf : Buf c r i g q rs v ((s, slotBytes * c.T) :: heldBy (jobX c r i g q rs v s P d) (clr (itOf c) m).dmem) σ' lines P d sp bytes pv (clr (itOf c) m)
  done : ∃ cs, SlotsDone (jobX c r i g q rs v s P d) (tasksN c r) cs (clr (itOf c) m).dmem
  words : FW c (clr (itOf c) m) 1248 c.T ∧ FW c (clr (itOf c) m) 1064 c.T ∧ FW c (clr (itOf c) m) 1072 s.toNat ∧ FW c (clr (itOf c) m) 352 (slotBytes * c.T) ∧ FW c (clr (itOf c) m) 528 v.toNat
  align : s.toNat % 128 = 0
  some : (m.dmem.get? (itOf c)).isSome
  regs : SlotRegs c s m
  rbx : reg m .rbx = recOf P i

end

public section

section
variable {y : ExpandJob} {n : Nat} {cs : List Claim} {d d' : DataMem}

/-- The slot's words and sums stay with its bytes. -/
theorem slot_keep {w : Nat} {ks : List Claim} (h : y.K.I w ks d) (hs : ∀ q, y.slotV w q → d'.get? q = d.get? q) : y.K.I w ks d' := by
  have S : Same d d' (y.slot w) 1184 := Same.of_range hs
  rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨p, a1, a2, a3, a4⟩, h3, h4, h5⟩
  · exact .inl ⟨h1, word_same h2 (S.head (by decide))⟩
  · have pk : ∀ {o : Nat} {x : Vec8}, o + 384 ≤ 1184 → Prod8At d (off (y.slot w) o) x → Prod8At d' (off (y.slot w) o) x := fun {o x} ho hx ↦ prod8At_agree hx fun q hq ↦ hs q (inRange_sub (m := 1184) ho (by decide) hq)
    exact .inr ⟨h1, ⟨p, word_same a1 (S.head (by decide)), word_same a2 (S.part 8 8 (by decide)), word_same a3 (S.part 16 8 (by decide)), a4⟩, pk (by decide) h3, pk (by decide) h4, pk (by decide) h5⟩

theorem slot_held {w : Nat} (hs : ∀ q, y.slotV w q → d'.get? q = d.get? q) : y.K.H w d' = y.K.H w d := by
  have S : Same d d' (y.slot w) 1184 := Same.of_range hs
  have e0 : wordOf d' (y.slot w) 8 = wordOf d (y.slot w) 8 := wordOf_congr fun i hi ↦ S i (by omega)
  have e1 : wordOf d' (off (y.slot w) 8) 8 = wordOf d (off (y.slot w) 8) 8 := wordOf_congr (S.part 8 8 (by decide))
  show (if _ then _ else _) = if _ then _ else _
  rw [e0, e1]

theorem made_slot (hn : NoWrap y.slots (1280 * y.T)) {w : Nat} (hw : w < y.T) {q : BitVec 64} (hq : y.slotV w q) : Made y q := by
  unfold NoWrap at hn
  have e : (y.slot w).toNat = y.slots.toNat + 1280 * w := toNat_add_ofNat _ _ (by have := y.slots.isLt; omega)
  have hq : InRange (y.slot w) 1184 q := hq
  rw [inRange_iff (by rw [e]; omega), e] at hq
  exact .inl ((inRange_iff (by omega)).mpr (by omega))

theorem made_vec (hn : NoWrap y.base (192 * (2 * y.side))) {t x : Nat} (hx : x ∈ y.taskVecs t) {q : BitVec 64} (hq : InRange (y.vec x) 192 q) : Made y q := by
  unfold NoWrap at hn
  have hx : x < 2 * y.side := pairVecs_lt hx
  have e : (y.vec x).toNat = y.base.toNat + 192 * x := toNat_add_ofNat _ _ (by have := y.base.isLt; omega)
  rw [inRange_iff (by rw [e]; omega), e] at hq
  exact .inr ((inRange_iff (by omega)).mpr (by omega))

/-- More blocks at the end. -/
theorem ownE_hs {c : TCall} {i : Nat} {g q : BitVec 64} {rs : List (BitVec 64)} {a b : BitVec 64 × Nat} {hs : List (BitVec 64 × Nat)} {P : Ptrs} {d : Driver} {pv : VecHdr} :
    (ownE c i g q rs (a :: b :: hs) P d pv).Perm (ownE c i g q rs [a, b] P d pv ++ hs) := by
  refine (ownE_cons.trans (.cons _ ownE_cons)).trans (.trans ?_ (List.Perm.append_right hs (ownE_cons.trans (.cons _ ownE_cons)).symm))
  refine .cons _ (.cons _ ?_)
  show (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ hs) ++ pv.block 1).Perm (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ []) ++ pv.block 1 ++ hs)
  simp only [List.append_assoc, List.append_nil]
  exact .append_left _ (.append_left _ (.append_left _ (.append_left _ List.perm_append_comm)))

/-- The slots' blocks are different, where no two slots have one. -/
theorem heldBy_nodup (h : ∀ w < y.T, ∀ w' < y.T, w ≠ w' → ∀ b ∈ y.K.H w d, b ∉ y.K.H w' d) : (heldBy y d).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun w _ ↦ ?_, List.Pairwise.imp_of_mem (fun {w w'} hw hw' hne ↦ ?_) (List.nodup_range (n := y.T))⟩
  · show (if _ then _ else _ : List _).Nodup
    split
    · exact .nil
    · exact List.nodup_singleton _
  · exact fun b hb hb' ↦ h w (List.mem_range.mp hw) w' (List.mem_range.mp hw') hne b hb hb'

theorem SlotsDone.keep (h : SlotsDone y n cs d) (hn : NoWrap y.slots (1280 * y.T)) (hn' : NoWrap y.base (192 * (2 * y.side))) (hs : ∀ q, Made y q → d'.get? q = d.get? q) : SlotsDone y n cs d' :=
  ⟨h.tiles, fun w hw ↦ slot_keep (h.slot w hw) fun q hq ↦ hs q (made_slot hn hw hq),
    fun cl hc t ht x hx ↦ x8_keep (h.vecs cl hc t ht x hx) (Same.of_range fun q hq ↦ hs q (made_vec hn' hx hq))⟩

theorem heldBy_keep (hn : NoWrap y.slots (1280 * y.T)) (hs : ∀ q, Made y q → d'.get? q = d.get? q) : heldBy y d' = heldBy y d := by
  exact List.flatMap_congr fun w hw ↦ slot_held fun q hq ↦ hs q (made_slot hn (List.mem_range.mp hw) hq)

end

end

#guard_axioms SlotsDone.keep
#guard_axioms heldBy_keep

end ProverAsm.Bus.X64.Table.Prove.Msg
