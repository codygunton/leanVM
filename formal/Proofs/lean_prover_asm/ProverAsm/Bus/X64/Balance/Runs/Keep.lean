module

public import ProverAsm.Bus.X64.Balance.Kept
public import ProverAsm.Bus.X64.Balance.Steps.Scan
public import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The parts of a cut of `leaf::prove_balance` across a step

`Same c L own m m'`: the frame's bytes in no range of `L`, the blocks `own` and the inputs are the same. For each part of a cut's state (`Base`, `BlocksOk`, `LevelsOk`, `GroupsOk`) a lemma `.same` says that it stays across
a step that keeps the words of the frame that it names (a check of ranges) and its blocks.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Bus.Callees (LeafBlockAt SlotsAt TermAt)
open ProverAsm.Statement.Whir (VecUsizesAt UsizesAt)
open ProverAsm.Bus.X64.Balance.Decompose (push pull count sideBlks sideLay sideBeta forms0 sidesRun)
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Verifier (busBits)
open LeanVM.Semantics LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What a step keeps**: the frame's bytes in no range of `L`, the blocks `own`, the inputs. -/
structure Same (c : Call) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop where
  fr : FrSame c.m0 2456 2472 L m.dmem m'.dmem
  own : OwnSame own m.dmem m'.dmem
  inputs : ∀ q, c.a.inputs q → m'.dmem.get? q = m.dmem.get? q

/-- The ranges `L` miss each of `ws` (an offset and a number of bytes), all within the frame. -/
def misses (L : List (Nat × Nat)) (ws : List (Nat × Nat)) : Bool := ws.all fun w ↦ clear L w.1 w.2 && Nat.ble (w.1 + w.2) 2472

/-- The words that `Base` names. -/
def baseW' : List (Nat × Nat) := [(600, 8), (1104, 8), (1288, 8), (1296, 96), (56, 8), (208, 8), (728, 8), (592, 8), (240, 8), (1680, 192)]

/-- The words that `BlocksOk` names. -/
def blocksW : List (Nat × Nat) := [(872, 24), (648, 24), (1112, 24), (1896, 8), (1960, 8), (2024, 8), (1096, 8)]

/-- The words that `LevelsOk` names. -/
def levelsW : List (Nat × Nat) := [(896, 72), (736, 72), (976, 72)]

/-- The words that `GroupsOk` names. -/
def groupsW : List (Nat × Nat) := [(640, 8), (672, 8), (816, 24)]

end

public section

section
variable {c : Call} {L L' : List (Nat × Nat)} {own own' : List (BitVec 64 × Nat)} {m m' m'' : MachineData} {ws : List (Nat × Nat)}

theorem Same.trans (h : Same c L own m m') (h' : Same c L' own m' m'') : Same c (L ++ L') own m m'' :=
  ⟨h.fr.trans h'.fr, h.own.trans h'.own, fun q hq ↦ (h'.inputs q hq).trans (h.inputs q hq)⟩

theorem Same.sub (h : Same c L own m m') (hs : ∀ b ∈ own', b ∈ own) : Same c L own' m m' := ⟨h.fr, h.own.sub hs, h.inputs⟩

theorem Same.mono (h : Same c L own m m') (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Same c L' own m m' := ⟨h.fr.mono hl, h.own, h.inputs⟩

theorem bf_slot (m0 : MachineData) (o : Nat) : bf m0 o = slot m0 2456 o := rfl

theorem bf_off (m0 : MachineData) (o k : Nat) : bf m0 (o + k) = off (bf m0 o) k := by
  unfold bf off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of the frame that a part names. -/
theorem Same.eqs (h : Same c L own m m') (hw : misses L ws = true) {o n o' n' : Nat} (hm : (o, n) ∈ ws) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Eqs m.dmem m'.dmem (bf c.m0 o') n' := by
  have := List.all_eq_true.mp hw _ hm
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  obtain ⟨o1, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [bf_off]
  exact (Eqs.ofFrame h.fr this.1 this.2).sub (by omega)

theorem Same.fw (h : Same c L own m m') (hw : misses L ws = true) {o n o' v : Nat} (hm : (o, n) ∈ ws) (h1 : o ≤ o') (h2 : o' + 8 ≤ o + n) (hv : FW c m o' v) : FW c m' o' v := (h.eqs hw hm h1 h2).wordAt hv

theorem vb_held {n : Nat} {b : BitVec 64 × Nat} {k : Nat} (hs : ∀ x ∈ vb n b, x ∈ own) (hk : k ≤ n * b.2) : Held own b.1 k := by
  unfold vb at hs
  split at hs
  · rename_i h
    rw [h] at hk
    exact .inl (by omega)
  · exact .inr ⟨_, hs _ (List.mem_singleton_self _), rfl, hk⟩

theorem vecOf_eqs {d d' : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {n : Nat} (h : Eqs d d' a 24) (hv : VecOf d a b n) : VecOf d' a b n := ⟨h.vec hv.1, (h.mono (by omega)).usize hv.2⟩

/-- A `Vec`'s length is at most its capacity. -/
theorem vecOf_le {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {n : Nat} (hv : VecOf d a b n) : n ≤ b.2 := by
  obtain ⟨⟨cap, h0, -, -, h1, -⟩, h2⟩ := hv
  rwa [← (usize_word h0).symm.trans (usize_word h2)]

end

/-! ## The inputs -/

section
variable {a : BalanceArgs} {m0 : MachineData}

/-- **A byte that the inputs' data are at is an input.** -/
theorem inputs_mem (hst : ∀ d, (∀ p, a.inputs p → d.get? p = m0.dmem.get? p) → a.InputsAt m0 d) {q : BitVec 64} (hq : ∀ d, a.InputsAt m0 d → (d.get? q).isSome) : a.inputs q := by
  refine Classical.byContradiction fun hn ↦ ?_
  have := hq (m0.dmem.erase q) (hst _ fun p hp ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl)
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at this
  cases this

theorem ks_some {d : DataMem} {p : BitVec 64} {xs : List K} (h : KsAt d p xs) {i : Nat} (hi : i < 8 * xs.length) : (d.get? (p + BitVec.ofNat 64 i)).isSome := by
  rw [h.2 i (by rw [length_flatMap K_length]; exact hi)]
  rfl

end

section
variable [Kraken.Labels] {c : Call} {L : List (Nat × Nat)} {own : List (BitVec 64 × Nat)} {m m' : MachineData}

/-- A committed column's words are inputs. -/
theorem col_inputs (hE : AtEntry c) {i : Nat} (h : i < c.a.cols.length) {j : Nat} (hj : j < 8 * c.a.cols[i].length) : c.a.inputs (c.a.colBufs.getD i 0 + BitVec.ofNat 64 j) :=
  inputs_mem hE.call.inputs.stable fun _ hd ↦ ks_some (hd.2.2.2.2.2.2.1.2.2 i h).2.2.2.2 hj

/-- The bytecode's words are inputs. -/
theorem bytecode_inputs (hE : AtEntry c) {j : Nat} (hj : j < 8 * c.a.L.bytecode.length) : c.a.inputs (BitVec.ofNat 64 (stackArg c.m0 4) + BitVec.ofNat 64 j) :=
  inputs_mem hE.call.inputs.stable fun _ hd ↦ ks_some hd.2.2.2.2.2.2.2.2.1 hj

theorem pubCols_length (a : BalanceArgs) : (pubCols a).length = 2 ^ busBits := by simp [pubCols, ProverAsm.Model.Bus.Leaves.publicCols]

theorem pubBufs_length (c : Call) : (pubBufs c).length = 2 ^ busBits := by simp [pubBufs]

/-- A public column's words are inputs. -/
theorem pub_inputs (hE : AtEntry c) {i : Nat} (h : i < (pubCols c.a).length) {j : Nat} (hj : j < 8 * (pubCols c.a)[i].length) : c.a.inputs ((pubBufs c).getD i 0 + BitVec.ofNat 64 j) := by
  have hi : i < 2 ^ busBits := by rwa [pubCols_length] at h
  have hl : (pubCols c.a)[i].length = 2 ^ c.a.L.logBytecode := by
    have h1 : c.a.L.bytecode.toArray.size = 2 ^ c.a.L.logBytecode * 2 ^ busBits := by simpa using hE.call.inputs.len
    have h2 : c.a.L.bytecode.toArray.size / 2 ^ busBits = 2 ^ c.a.L.logBytecode := by rw [h1]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    have h3 : (i + 1) * 2 ^ c.a.L.logBytecode ≤ 2 ^ busBits * 2 ^ c.a.L.logBytecode := Nat.mul_le_mul_right _ hi
    rw [Nat.mul_comm (2 ^ busBits), ← h1, Nat.add_mul, Nat.one_mul] at h3
    simp only [pubCols, List.getElem_map, Array.getElem_toList, ProverAsm.Model.Bus.Leaves.publicCols, Array.getElem_ofFn, Array.length_toList, Array.size_extract]
    rw [h2, Nat.add_mul, Nat.one_mul, Nat.min_eq_left h3, Nat.add_sub_cancel_left]
  have hb : (pubBufs c).getD i 0 = off (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * (i * 2 ^ c.a.L.logBytecode)) := by
    rw [List.getD_eq_getElem _ _ (by rw [pubBufs_length]; exact hi)]
    simp [pubBufs]
  rw [hl] at hj
  rw [hb, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine bytecode_inputs hE ?_
  rw [hE.call.inputs.len]
  have : (i + 1) * 2 ^ c.a.L.logBytecode ≤ 2 ^ busBits * 2 ^ c.a.L.logBytecode := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [Nat.mul_comm (2 ^ c.a.L.logBytecode)]
  omega

/-- **Slices of columns whose words are inputs**, across a step. -/
theorem cols_same (h : Same c L own m m') {p : BitVec 64} {cs : List (BitVec 64)} {cols : List (List K)} (hp : Held own p (16 * cols.length))
    (hin : ∀ i (h : i < cols.length), ∀ j < 8 * cols[i].length, c.a.inputs (cs.getD i 0 + BitVec.ofNat 64 j)) (hc : ColsAt m.dmem p cs cols) : ColsAt m'.dmem p cs cols := by
  have he := Eqs.ofOwn h.own hp
  refine ⟨hc.1, hc.2.1, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.2.2 i hi
  exact ⟨(he.sub (by omega)).usize h1, (he.sub (by omega)).usize h2, h3, h4, Eqs.ks (fun j hj ↦ h.inputs _ (hin i hi j hj)) h5⟩

end

/-! ## The parts -/

section
variable [Kraken.Labels] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bl bl' own : List (BitVec 64 × Nat)}
  {L : List (Nat × Nat)} {m m' : MachineData}

theorem Words0.same (hE : AtEntry c) (h : Words0 c F m) (hs : Same c L own m m') (ho : ∀ b ∈ F.blocks0 c.a, b ∈ own) (hw : misses L baseW' = true) : Words0 c F m' where
  pub := hs.fw hw (o := 600) (n := 8) (by decide) (by omega) (by omega) h.pub
  sponge := hs.fw hw (o := 1104) (n := 8) (by decide) (by omega) (by omega) h.sponge
  out := hs.fw hw (o := 1288) (n := 8) (by decide) (by omega) (by omega) h.out
  offs l hl := by
    have e := hs.eqs hw (o := 1296) (n := 96) (o' := 1296 + 32 * l) (n' := 24) (by decide) (by omega) (by omega)
    obtain ⟨h1, h2, h3⟩ := h.offs l hl
    have hh : Held own (F.offs l) (8 * (sideLay c.a l).offsets.length) := by
      have hx : (sideLay c.a l).offsets.length = (sideBlks c.a l).length := by
        obtain ⟨cap, -, -, a1, -⟩ := h1.1
        obtain ⟨cap', -, -, a2, -⟩ := h2
        exact (usize_word a2).symm.trans (usize_word a1)
      rw [hx]
      exact vb_held (b := (F.offs l, (sideBlks c.a l).length)) (fun x hx ↦ ho x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hx⟩))) (Nat.le_refl _)
    exact ⟨vecOf_eqs e h1, e.vec h2, (Eqs.ofOwn hs.own hh).usizes h3⟩
  pubAt := by
    refine cols_same hs (.inr ⟨(F.pub, 256), ho _ (List.mem_append_left _ (by simp)), rfl, ?_⟩) (fun i hi j hj ↦ pub_inputs hE hi hj) h.pubAt
    rw [pubCols_length]
    decide

theorem WordsP.same (h : WordsP c m) (hs : Same c L own m m') (hw : misses L baseW' = true) : WordsP c m' where
  len := hs.fw hw (o := 56) (n := 8) (by decide) (by omega) (by omega) h.len
  ptr := hs.fw hw (o := 208) (n := 8) (by decide) (by omega) (by omega) h.ptr
  bytes := hs.fw hw (o := 728) (n := 8) (by decide) (by omega) (by omega) h.bytes

theorem SidesOk.same {w : List E} {beta : E} (h : SidesOk c F w beta m) (hs : Same c L own m m') (ho : (F.w, 384) ∈ own ∧ (F.cw, 384) ∈ own) (hw : misses L baseW' = true) : SidesOk c F w beta m' where
  wPtr := hs.fw hw (o := 592) (n := 8) (by decide) (by omega) (by omega) h.wPtr
  cwPtr := hs.fw hw (o := 240) (n := 8) (by decide) (by omega) (by omega) h.cwPtr
  blocks l hl := ⟨hs.fw hw (o := 1680) (n := 192) (by decide) (by omega) (by omega) (h.blocks l hl).1, hs.fw hw (o := 1680) (n := 192) (by decide) (by omega) (by omega) (h.blocks l hl).2⟩
  layout l hl := ⟨hs.fw hw (o := 1680) (n := 192) (by decide) (by omega) (by omega) (h.layout l hl).1, hs.fw hw (o := 1296) (n := 96) (by decide) (by omega) (by omega) (h.layout l hl).2⟩
  weights l hl := by
    obtain ⟨h1, h2, h3, h4⟩ := h.weights l hl
    refine ⟨hs.fw hw (o := 1680) (n := 192) (by decide) (by omega) (by omega) h1, hs.fw hw (o := 1680) (n := 192) (by decide) (by omega) (by omega) h2, ?_, h4⟩
    refine (Eqs.ofOwn hs.own (.inr ⟨(F.sideW l, 384), ?_, rfl, by rw [h4]⟩)).es h3
    unfold Fix.sideW
    split
    · exact ho.2
    · exact ho.1
  betas l hl := (hs.eqs hw (o := 1680) (n := 192) (by decide) (by omega) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (h.betas l hl)

theorem pairs_eqs {d d' : DataMem} {a : BitVec 64} {xs : List (Nat × Nat)} (h : Eqs d d' a (16 * xs.length)) (hx : PairsAt d a xs) : PairsAt d' a xs := fun i hi ↦ ⟨(h.sub (by omega)).usize (hx i hi).1, (h.sub (by omega)).usize (hx i hi).2⟩

/-- **The transcript** across a step that keeps the `ProverState` and its blocks. -/
theorem Sent.same {pv : VecHdr} {bytes : List UInt8} (h : Sent c pv sp bytes σ' m) (hl : ∀ b ∈ psBlocks c pv, b ∈ σ''.live) (hs : OwnSame ((balancePs c.m0, 288) :: psBlocks c pv) m.dmem m'.dmem) : Sent c pv sp bytes σ'' m' :=
  ⟨h.1, Transcript.X64Tier.ProverStateAt.keepF_rt h.2 (fun b hb _ ↦ hl b hb) (R := fun q ↦ ¬ InRegions ((balancePs c.m0, 288) :: psBlocks c pv) q)
    (fun q hq ↦ by
      obtain ⟨b, hb, hin⟩ := Classical.not_not.mp hq
      exact hs b hb q hin) fun _ hq hn ↦ hn hq⟩

/-- **`Base` across a step** whose new state keeps `Body`, with other blocks in the place of `bl`. -/
theorem Base.same (hE : AtEntry c) (h : Base c F s sp σ' lines bl m) (hb : Body c σ'' lines' (c.a.ps.heap.blocks ++ F.blocks c.a ++ bl') 0 m') (hs : Same c L ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ bl)) m m')
    (hw : misses L baseW' = true) : Base c F s sp σ'' lines' bl' m' := by
  have hF : ∀ b ∈ F.blocks c.a, b ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ bl) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb))
  exact {
    body := hb
    sent := h.sent.same (fun b hb' ↦ hb.call.own.live b (List.mem_append_left _ (List.mem_append_left _ hb'))) (hs.own.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hb)))
    drawn := h.drawn
    words0 := h.words0.same hE hs (fun b hb ↦ hF b (List.mem_cons_of_mem _ hb)) hw
    wordsP := h.wordsP.same hs hw
    sides := h.sides.same hs ⟨hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)), hF _ List.mem_cons_self⟩ hw }

open ProverAsm.Bus.X64.Balance.Steps (lb_agree) in
/-- **A `Vec` of `LeafBlock`s** across a step that keeps its blocks and its header. -/
theorem leafBlocks_same {d d' : DataMem} {p : BitVec 64} {buf : BitVec 64 × Nat} {terms : Nat → BitVec 64 × Nat} {bs : List LeafBlock} (h : LeafBlocksAt d p buf terms bs) (hp : Eqs d d' p 24) (hs : OwnSame own d d')
    (ho : ∀ b ∈ lbBlocks buf terms bs.length, b ∈ own) : LeafBlocksAt d' p buf terms bs := by
  obtain ⟨h1, h2, h3⟩ := h
  have hle := vecOf_le h1
  have he : Eqs d d' buf.1 (88 * buf.2) := Eqs.ofOwn hs (vb_held (fun x hx ↦ ho x (List.mem_append_left _ hx)) (Nat.le_refl _))
  refine ⟨vecOf_eqs hp h1, h2, fun j hj ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 j hj
  have h7 : Eqs d d' (off buf.1 (88 * j)) 88 := he.sub (by omega)
  refine ⟨lb_agree h4 h7 (Eqs.ofOwn hs (vb_held (b := terms j) (n := 48) (fun x hx ↦ ho x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩))) (Nat.mul_le_mul_left _ h6))), (h7.mono (by omega)).usize h5, h6⟩

theorem BlocksOk.same (hE : AtEntry c) (h : BlocksOk c s B m) (hs : Same c L own m m') (ho : ∀ b ∈ B.blocks c.a s, b ∈ own) (hw : misses L blocksW = true) : BlocksOk c s B m' where
  cols := vecOf_eqs (hs.eqs hw (o := 872) (n := 24) (by decide) (by omega) (by omega)) h.cols
  colsAt := by
    have hlen : c.a.colBufs.length = c.a.cols.length := hE.call.inputs.inputsAt.2.2.2.2.2.2.1.2.1
    refine cols_same hs (vb_held (b := (B.cols, c.a.cols.length + 16)) (n := 16) (fun x hx ↦ ho x (List.mem_append_left _ hx)) ?_) (fun i hi j hj ↦ ?_) h.colsAt
    · rw [List.length_append, pubCols_length]
      exact Nat.le_refl _
    · by_cases hi' : i < c.a.cols.length
      · rw [List.getElem_append_left hi'] at hj
        rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hi')]
        exact col_inputs hE hi' hj
      · rw [List.getElem_append_right (by omega)] at hj
        rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
        exact pub_inputs hE _ hj
  blocks := leafBlocks_same h.blocks (hs.eqs hw (o := 648) (n := 24) (by decide) (by omega) (by omega)) hs.own fun b hb ↦ ho b (List.mem_append_right _ hb)
  lens l hl := hs.fw hw (o := 1112) (n := 24) (by decide) (by omega) (by omega) (h.lens l hl)
  counts l hl := by
    have := h.counts l hl
    interval_cases l
    · exact hs.fw hw (o := 1896) (n := 8) (by decide) (by omega) (by omega) this
    · exact hs.fw hw (o := 1960) (n := 8) (by decide) (by omega) (by omega) this
    · exact hs.fw hw (o := 2024) (n := 8) (by decide) (by omega) (by omega) this
  nPub := hs.fw hw (o := 1096) (n := 8) (by decide) (by omega) (by omega) h.nPub

theorem slotsAt_eqs {d d' : DataMem} {a : BitVec 64} {xs : Array (Option E)} (h : Eqs d d' a (24 * xs.size)) (hx : SlotsAt d a xs) : SlotsAt d' a xs := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨h1, fun i hi ↦ by rw [h i hi]; exact h2 i hi, fun i hi v hv ↦ (h.sub (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (h3 i hi v hv)⟩

theorem LevelsOk.same {v : Levels} (h : LevelsOk c V v m) (hs : Same c L own m m') (ho : ∀ b ∈ levBlocks V v, b ∈ own) (hw : misses L levelsW = true) : LevelsOk c V v m' := fun k hk l hl ↦ by
  obtain ⟨h1, h2⟩ := h k hk l hl
  have hle := vecOf_le h1
  have e : Eqs m.dmem m'.dmem (bf c.m0 (levOff k + 24 * l)) 24 := by
    interval_cases k
    · exact hs.eqs hw (o := 896) (n := 72) (by decide) (by simp only [levOff]; omega) (by simp only [levOff]; omega)
    · exact hs.eqs hw (o := 736) (n := 72) (by decide) (by simp only [levOff]; omega) (by simp only [levOff]; omega)
    · exact hs.eqs hw (o := 976) (n := 72) (by decide) (by simp only [levOff]; omega) (by simp only [levOff]; omega)
  exact ⟨vecOf_eqs e h1, slotsAt_eqs (Eqs.ofOwn hs.own (vb_held (b := (V k l, levCap v k l)) (n := 24) (fun x hx ↦ ho x (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hx⟩⟩))
    (Nat.mul_le_mul_left _ hle))) h2⟩

theorem GroupsOk.same {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} (h : GroupsOk c G shs gs m) (hs : Same c L own m m') (ho : ∀ b ∈ G.blocks gs, b ∈ own) (hw : misses L groupsW = true) : GroupsOk c G shs gs m' where
  shapesCap := hs.fw hw (o := 640) (n := 8) (by decide) (by omega) (by omega) h.shapesCap
  shapesPtr := hs.fw hw (o := 672) (n := 8) (by decide) (by omega) (by omega) h.shapesPtr
  shapes := by
    obtain ⟨h1, h2⟩ := h.shapes
    have e : Eqs m.dmem m'.dmem G.shapes.1 (16 * shs.length) := Eqs.ofOwn hs.own (vb_held (fun x hx ↦ ho x (List.mem_append_left _ (List.mem_append_left _ hx))) (Nat.mul_le_mul_left _ h1))
    exact ⟨h1, pairs_eqs e h2⟩
  groups := ⟨vecOf_eqs (hs.eqs hw (o := 816) (n := 24) (by decide) (by omega) (by omega)) h.groups.1, h.groups.2⟩
  each g hg := by
    have hle := vecOf_le h.groups.1
    have e : Eqs m.dmem m'.dmem G.buf.1 (24 * G.buf.2) := Eqs.ofOwn hs.own (vb_held (fun x hx ↦ ho x (List.mem_append_left _ (List.mem_append_right _ hx))) (Nat.le_refl _))
    refine leafBlocks_same (h.each g hg) (e.sub (by omega)) hs.own fun b hb ↦ ho b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩))
    rwa [List.getD_eq_getElem _ _ hg]

end

end

end ProverAsm.Bus.X64.Balance.CutState
