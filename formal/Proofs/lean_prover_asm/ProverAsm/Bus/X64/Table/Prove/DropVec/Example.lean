import ProverAsm.Bus.X64.Table.Prove.DropVec
import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
import ProverX64V3Clmul.Runtime.Witness.Joint.States.Table
import ProverAsm.Witness.BusEntry
import ProverAsm.Heavy

/-!
# A state where the drop of the tables may be called

`drop_two`: the precondition of `TableVecDropSpec` holds at a state of the host with two threads, its blocks given out by the model library. Each of the six tables has one term in its linear part, in a block of its own, and no group
and no state.
-/

namespace ProverAsm.Bus.X64.Table.Prove.DropVec.Example

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve
open ProverAsm.Witness.Commit (Ent w)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Model.Table
open ProverAsm.Witness.TwoState hiding esT rsT
open ProverAsm.Witness.HeapState
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

/-- The tables' buffer, and the block of table `i`'s linear part. -/
abbrev tbA : BitVec 64 := 0x10000520#64
def linA (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x10000A70 + 0x30 * i)

def sizes : List Nat := 1344 :: List.replicate 6 32

def blks : List (BitVec 64 × Nat) := (tbA, 1344) :: (List.range 6).map fun i ↦ (linA i, 32)

theorem blks_eq : blocksAt bump0 sizes = blks := by decide +kernel

/-- The table. -/
def tabl : Table := ⟨0, 0, ⟨0, [(0, 1)], [], []⟩, [], none, none⟩

def bufs1 (i : Nat) : TableBufs := ⟨(linA i, 1), (8#64, 0), [], (8#64, 0), none⟩

def ptrs : Ptrs := ⟨tbA, (List.range 6).map bufs1, (8#64, 0), 8#64⟩

def args0 : TableArgs := ⟨[], [], [], ProverAsm.Witness.TableTwo.psT⟩

/-- The bytes of table `i`. -/
def rec1 (i : Nat) : List UInt8 :=
  w 0 ++ List.replicate 48 0 ++ (w 1 ++ w (linA i).toNat ++ w 1) ++ (w 0 ++ w 8 ++ w 0) ++ (w 0 ++ w 8 ++ w 0) ++ (0 : E).toBytes ++
    w (2 ^ 64 - 1) ++ List.replicate 16 0 ++ (w (args0.bufs.getD i default).slice.toNat ++ w 0 ++ w 0) ++ (0 : E).toBytes

/-- **The data**: the `Vec`, the tables, their linear parts. -/
def ents : List Ent := (0x20001000#64, 24, w 6 ++ w tbA.toNat ++ w 6) ::
  (List.range 6).flatMap fun i ↦ [(off tbA (224 * i), 224, rec1 i), (linA i, 32, w 0 ++ (1 : E).toBytes)]

theorem ents_ok : (∀ e ∈ ents, e.2.2.length = e.2.1) ∧ ProverAsm.Witness.Commit.LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_place : ∀ e ∈ ents, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨ ∃ b ∈ blks, Within (e.1, e.2.1) b := by
  unfold Within
  decide +kernel

/-- The regions: the `Vec` and the blocks. -/
def regs : List (BitVec 64 × Nat) := (0x20001000#64, 24) :: blks

theorem tabs_eq : ptrs.tabs = blks := by decide +kernel

theorem regs_place : ∀ r ∈ regs, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blks, Within r b) ∧ (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide +kernel

theorem regs_apart : regs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

/-- The entry. -/
def mE (d : DataMem) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x20001000 }
  dmem := d
  fsBase := 0

theorem part {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (o : Nat) {ws : List UInt8} (e : (bs.drop o).take ws.length = ws) : BytesAt d (off a o) ws := fun i hi ↦ by
  have hl : i < ((bs.drop o).take ws.length).length := by rw [e]; exact hi
  have h1 : o + i < bs.length := by
    rw [List.length_take, List.length_drop] at hl
    omega
  have h2 := h (o + i) h1
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h2]
  congr 1
  have : ((bs.drop o).take ws.length)[i]'hl = ws[i] := List.getElem_of_eq e hl
  rw [← this, List.getElem_take, List.getElem_drop]

/-- The words of a table's record. -/
def wordsOf (i : Nat) : List (Nat × Nat) := [(0, 0), (56, 1), (64, (linA i).toNat), (72, 1), (80, 0), (88, 8), (96, 0), (104, 0), (112, 8), (120, 0), (152, 2 ^ 64 - 1), (176, (args0.bufs.getD i default).slice.toNat), (184, 0), (192, 0), (200, 0), (208, 0), (216, 0)]

theorem words_ok : ∀ i < 6, ∀ x ∈ wordsOf i, x.2 < 2 ^ 64 ∧ ((rec1 i).drop x.1).take (w x.2).length = w x.2 := by decide +kernel

theorem elts_ok : ∀ i < 6, ((rec1 i).drop 128).take (0 : E).toBytes.length = (0 : E).toBytes := by decide +kernel

theorem lin_ok : ∀ i < 6, linA i ≠ 0 ∧ (linA i).toNat % 8 = 0 := by decide +kernel

theorem term_ok : ((w 0 ++ (1 : E).toBytes).drop 0).take (w 0).length = w 0 ∧ ((w 0 ++ (1 : E).toBytes).drop 8).take (1 : E).toBytes.length = (1 : E).toBytes := by decide +kernel

theorem off2 (p : BitVec 64) (a b : Nat) : off (off p a) b = off p (a + b) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem table_at {d : DataMem} (hd : ∀ e ∈ ents, BytesAt d e.1 e.2.2) {i : Nat} (hi : i < 6) : TableAt d (off tbA (224 * i)) (bufs1 i) (args0.bufs.getD i default).slice 0 tabl := by
  have hm : ∀ {e : Ent}, e ∈ [(off tbA (224 * i), 224, rec1 i), (linA i, 32, w 0 ++ (1 : E).toBytes)] → BytesAt d e.1 e.2.2 := fun h ↦
    hd _ (.tail _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩))
  have h1 := hm (.head _)
  have h2 := hm (.tail _ (.head _))
  have wd : ∀ o v, (o, v) ∈ wordsOf i → UsizeAt d (off (off tbA (224 * i)) o) v := fun o v h ↦ ⟨(words_ok i hi _ h).1, part h1 o (words_ok i hi _ h).2⟩
  have none8 : (8#64 : BitVec 64) ≠ 0 ∧ (8#64 : BitVec 64).toNat % 8 = 0 := by decide
  have g : ∀ {x : Nat × Nat} (n : Nat), (wordsOf i)[n]? = some x → x ∈ wordsOf i := fun _ h ↦ List.mem_of_getElem? h
  refine ⟨?_, ⟨⟨⟨⟨1, wd 56 1 (g 1 rfl), by rw [off2]; exact wd 64 _ (g 2 rfl), by rw [off2]; exact wd 72 1 (g 3 rfl), Nat.le_refl _, by decide, lin_ok i hi⟩, wd 56 1 (g 1 rfl)⟩, fun j hj ↦ ?_⟩,
      ⟨⟨⟨0, by rw [off2]; exact wd 80 0 (g 4 rfl), by rw [off2, off2]; exact wd 88 8 (g 5 rfl), by rw [off2, off2]; exact wd 96 0 (g 6 rfl), Nat.le_refl _, by decide, none8⟩, by rw [off2]; exact wd 80 0 (g 4 rfl)⟩, rfl⟩,
      fun j hj ↦ absurd hj (Nat.not_lt_zero j),
      ⟨⟨⟨0, by rw [off2]; exact wd 104 0 (g 7 rfl), by rw [off2, off2]; exact wd 112 8 (g 8 rfl), by rw [off2, off2]; exact wd 120 0 (g 9 rfl), Nat.le_refl _, by decide, none8⟩, by rw [off2]; exact wd 104 0 (g 7 rfl)⟩,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩,
      by rw [off2]; exact part h1 128 (elts_ok i hi)⟩, wd 152 _ (g 10 rfl), ⟨wd 176 _ (g 11 rfl), wd 184 0 (g 12 rfl)⟩, wd 192 0 (g 13 rfl), ?_⟩
  · have := wd 0 0 (g 0 rfl)
    rwa [show off (off tbA (224 * i)) 0 = off tbA (224 * i) from BitVec.add_zero _] at this
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact ⟨⟨(by decide : (0 : Nat) < 2 ^ 64), part h2 0 term_ok.1⟩, part h2 8 term_ok.2⟩
  · have e8 : off (off tbA (224 * i)) 200 + 8#64 = off (off tbA (224 * i)) 208 := off2 _ 200 8
    have e16 : off (off tbA (224 * i)) 200 + 16#64 = off (off tbA (224 * i)) 216 := off2 _ 200 16
    refine ⟨wordAt_of_usizeAt (wd 200 0 (g 14 rfl)), ?_, ?_⟩
    · rw [e8]
      exact wordAt_of_usizeAt (wd 208 0 (g 15 rfl))
    · rw [e16]
      exact wordAt_of_usizeAt (wd 216 0 (g 16 rfl))

section
variable [Host] [End] {G C : Label → Nat} {S : Nat} {σ : RtState} {d : DataMem} {rt : Runtime}

theorem pre_two (H : Grown G C σ d blks) (hd : ∀ e ∈ ents, BytesAt d e.1 e.2.2) (hi : rt.Inv σ d) (hF : HostFacts G C) (hS : S ≤ 0x100008) : TableVecDropPre rt S σ args0 ptrs (fun _ ↦ 0) (List.replicate 6 tabl) (mE d) := by
  have hs : StackAt (mE d) S 0x20100000 0x20200008 := ⟨rfl, by omega, by decide, by decide⟩
  have hr : HeapRegs σ regs 0x20100000 0x20200008 := H.regs hF regs_place regs_apart
  have hdi : reg (mE d) .rdi = 0x20001000#64 := rfl
  have stk : ∀ r ∈ regs, ∀ q, InRange r.1 r.2 q → ¬ scratchRet (mE d) S q := fun r h q hq hx ↦ by
    obtain ⟨p1, p2, p3⟩ := hr.place r h
    have h1 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    have h2 := hs.inside hx
    omega
  have hv := hd _ (List.mem_cons_self (l := (List.range 6).flatMap fun i ↦ [(off tbA (224 * i), 224, rec1 i), (linA i, 32, w 0 ++ (1 : E).toBytes)]))
  have vw : ∀ (o v : Nat), v < 2 ^ 64 → ((w 6 ++ w tbA.toNat ++ w 6).drop o).take (w v).length = w v → ProverAsm.Runtime.WordAt d (off 0x20001000#64 o) 8 v := fun o v h e ↦ wordAt_of_usizeAt ⟨h, part hv o e⟩
  refine ⟨H.rtPre hF hi rfl hs, ⟨show (0x20200008#64).toNat % 16 = 8 by decide, rfl⟩, ⟨?_, vw 8 _ (by decide) (by decide +kernel), vw 16 6 (by decide) (by decide +kernel)⟩, by rw [hdi]; unfold NoWrap; decide, ?_, fun q hq ↦ ?_,
    ⟨by decide, fun i h ↦ ?_⟩, by rw [tabs_eq]; decide +kernel, fun b hb ↦ (H.live b).2 (.inl (tabs_eq ▸ hb)), fun q ⟨b, hb, hq⟩ ↦ stk b (.tail _ (tabs_eq ▸ hb)) q hq⟩
  · have := vw 0 6 (by decide) (by decide +kernel)
    rwa [show off 0x20001000#64 0 = 0x20001000#64 from BitVec.add_zero _] at this
  · exact got_free hF fun q hq ↦ Nat.le_trans (by decide) (hr.calm _ List.mem_cons_self q hq).2.2.1
  · have hq' : InRange 0x20001000#64 24 q := by rw [hdi] at hq; exact hq
    refine ⟨(hr.calm _ List.mem_cons_self q hq).2.1, stk _ List.mem_cons_self q hq, fun ⟨b, hb, h⟩ ↦ ?_⟩
    rw [tabs_eq] at hb
    have h1 := (List.pairwise_cons.mp regs_apart).1 b hb
    have h2 := (hr.place b (.tail _ hb)).2.1
    have h3 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
    have h4 := (NativeRustcX64.Sym.inRange_iff (show (0x20001000#64).toNat + 24 ≤ 2 ^ 64 by decide)).mp hq'
    unfold Apart at h1
    dsimp only at h1
    omega
  · have hi : i < 6 := by simpa using h
    rw [List.getElem_replicate, show ptrs.bufs.getD i default = bufs1 i by simp [ptrs, hi]]
    exact table_at hd hi

end

section
open ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.States

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The drop's precondition holds at a state of the model library**, with six tables and seven blocks. -/
theorem drop_two : ∃ (_ : End) (σ : RtState) (a : TableArgs) (P : Ptrs) (rows : Nat → Nat) (ts : List Table) (m : MachineData), ts.length = 6 ∧ P.tabs.length = 7 ∧ TableVecDropPre holeLib 0x20000 σ a P rows ts m := by
  obtain ⟨_⟩ := end_exists
  obtain ⟨σ, d, H, hi, hd⟩ := grown (ns := sizes) hostFacts2 (by decide) (by decide +kernel) ents_ok.1 ents_ok.2 (by rw [blks_eq]; exact ents_place)
  rw [blks_eq] at H
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq => Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq => H.none (hU q hq)⟩
  exact ⟨inferInstance, σ.addOwn InHole, args0, ptrs, fun _ ↦ 0, List.replicate 6 tabl, mE d, rfl, by rw [tabs_eq]; rfl, pre_two (H.addOwn hU) hd hinv hostFacts2 (by decide)⟩

end

#guard_axioms drop_two

end ProverAsm.Bus.X64.Table.Prove.DropVec.Example
