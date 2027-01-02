module

public import ProverAsm.Bus.X64.Balance.Keep
public import ProverAsm.Bus.X64.Balance.Steps.Scan
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The parts of a cut of `leaf::prove_balance` across a step

For each part of a cut's state from directive 1195 on (`Base`, `BlocksOk`, `LevelsOk`, `GroupsOk`) a lemma `.keep` says that it stays across a step that keeps the words of the frame that it names (a check of ranges, as
`blocksClear`) and its blocks (`Stay`).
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
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

def blocksClear (L : List (Nat × Nat)) : Bool := clear L 872 24 && clear L 648 24 && clear L 1112 24 && (List.range 3).all (fun l ↦ clear L (1896 + 64 * l)) && clear L 1096

def levelsClear (L : List (Nat × Nat)) : Bool := clear L 896 72 && clear L 736 72 && clear L 976 72

def groupsClear (L : List (Nat × Nat)) : Bool := clear L 640 && clear L 672 && clear L 816 24

def baseClear (L : List (Nat × Nat)) : Bool := words0Clear L && wordsPClear L && sidesClear L

end

public section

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

/-- A public column's words are inputs. -/
theorem pub_inputs (hE : AtEntry c) {i : Nat} (h : i < (pubCols c.a).length) {j : Nat} (hj : j < 8 * (pubCols c.a)[i].length) : c.a.inputs ((pubBufs c).getD i 0 + BitVec.ofNat 64 j) := by
  obtain ⟨-, hb, hw⟩ := pubCol_within hE.call.inputs.len h
  rw [hb, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact bytecode_inputs hE (by omega)

/-- **Slices of columns whose words are inputs**, across a step. -/
theorem cols_same (h : Stay c L own m m') (hi : ∀ q, c.a.inputs q → m'.dmem.get? q = m.dmem.get? q) {p : BitVec 64} {cs : List (BitVec 64)} {cols : List (List K)} (hp : Held own p (16 * cols.length))
    (hin : ∀ i (h : i < cols.length), ∀ j < 8 * cols[i].length, c.a.inputs (cs.getD i 0 + BitVec.ofNat 64 j)) (hc : ColsAt m.dmem p cs cols) : ColsAt m'.dmem p cs cols := by
  have he := Eqs.ofOwn h.own hp
  refine ⟨hc.1, hc.2.1, fun i hi' ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.2.2 i hi'
  exact ⟨(he.sub (by omega)).usize h1, (he.sub (by omega)).usize h2, h3, h4, Eqs.ks (fun j hj ↦ hi _ (hin i hi' j hj)) h5⟩

end

/-! ## The parts -/

section
variable [Kraken.Labels] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bl bl' own : List (BitVec 64 × Nat)}
  {L : List (Nat × Nat)} {m m' : MachineData}

theorem pairs_eqs {d d' : DataMem} {a : BitVec 64} {xs : List (Nat × Nat)} (h : Eqs d d' a (16 * xs.length)) (hx : PairsAt d a xs) : PairsAt d' a xs := fun i hi ↦ ⟨(h.sub (by omega)).usize (hx i hi).1, (h.sub (by omega)).usize (hx i hi).2⟩

/-- **The transcript** across a step that keeps the `ProverState` and its blocks. -/
theorem Sent.same {pv : VecHdr} {bytes : List UInt8} (h : Sent c pv sp bytes σ' m) (hl : ∀ b ∈ psBlocks c pv, b ∈ σ''.live) (hs : OwnSame ((balancePs c.m0, 288) :: psBlocks c pv) m.dmem m'.dmem) : Sent c pv sp bytes σ'' m' :=
  ⟨h.1, Transcript.X64Tier.ProverStateAt.keepF_rt h.2 (fun b hb _ ↦ hl b hb) (R := fun q ↦ ¬ InRegions ((balancePs c.m0, 288) :: psBlocks c pv) q)
    (fun q hq ↦ by
      obtain ⟨b, hb, hin⟩ := Classical.not_not.mp hq
      exact hs b hb q hin) fun _ hq hn ↦ hn hq⟩

/-- **The inputs are the same** in two states of the body. -/
theorem Body.inputs_same {own own' : List (BitVec 64 × Nat)} {δ δ' : Nat} (hE : AtEntry c) (h : Body c σ' lines own δ m) (h' : Body c σ'' lines' own' δ' m') (q : BitVec 64) (hq : c.a.inputs q) : m'.dmem.get? q = m.dmem.get? q :=
  (h'.inputs hE hq).trans (h.inputs hE hq).symm

/-- **`Base` across a step** whose new state keeps `Body`, with other blocks in the place of `bl`. -/
theorem Base.keep (hE : AtEntry c) (h : Base c F s sp σ' lines bl m) (hb : Body c σ'' lines' (c.a.ps.heap.blocks ++ F.blocks c.a ++ bl') 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a)) m m')
    (hw : baseClear L = true) : Base c F s sp σ'' lines' bl' m' := by
  simp only [baseClear, Bool.and_eq_true] at hw
  have hF : ∀ b ∈ F.blocks c.a, b ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  exact {
    body := hb
    sent := h.sent.same (fun b hb' ↦ hb.call.own.live b (List.mem_append_left _ (List.mem_append_left _ hb'))) (hs.own.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦
      List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    drawn := h.drawn
    words0 := h.words0.keep hE h.body hb hs hw.1.1 fun b hb ↦ hF b (List.mem_cons_of_mem _ hb)
    wordsP := h.wordsP.keep hs hw.1.2
    sides := h.sides.keep hs hw.2 (hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))) (hF _ List.mem_cons_self) }

open ProverAsm.Bus.X64.Balance.Steps (lb_agree) in
/-- **A `Vec` of `LeafBlock`s** across a step that keeps its blocks and its header. -/
theorem leafBlocks_same {d d' : DataMem} {p : BitVec 64} {buf : BitVec 64 × Nat} {terms : Nat → BitVec 64 × Nat} {bs : List LeafBlock} (h : LeafBlocksAt d p buf terms bs) (hp : Eqs d d' p 24) (hs : OwnSame own d d')
    (ho : ∀ b ∈ lbBlocks buf terms bs.length, b ∈ own) : LeafBlocksAt d' p buf terms bs := by
  obtain ⟨h1, h2, h3⟩ := h
  have hle := h1.le
  have he : Eqs d d' buf.1 (88 * buf.2) := Eqs.ofOwn hs (held_vb (fun x hx ↦ ho x (List.mem_append_left _ hx)) (Nat.le_refl _))
  refine ⟨h1.keep hp, h2, fun j hj ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 j hj
  have h7 : Eqs d d' (off buf.1 (88 * j)) 88 := he.sub (by omega)
  refine ⟨lb_agree h4 h7 (Eqs.ofOwn hs (held_vb (b := terms j) (n := 48) (fun x hx ↦ ho x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩))) h6)), (h7.mono (by omega)).usize h5, h6⟩

theorem BlocksOk.keep (hE : AtEntry c) (h : BlocksOk c s B m) (hs : Stay c L own m m') (hi : ∀ q, c.a.inputs q → m'.dmem.get? q = m.dmem.get? q) (ho : ∀ b ∈ B.blocks c.a s, b ∈ own) (hw : blocksClear L = true) :
    BlocksOk c s B m' := by
  simp only [blocksClear, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  refine ⟨h.cols.keep (hs.eqs w1 (by omega)), ?_, leafBlocks_same h.blocks (hs.eqs w2 (by omega)) hs.own fun b hb ↦ ho b (List.mem_append_right _ hb), fun l hl ↦ hs.fw (h.lens l hl) (clear_sub w3 (by omega) (by omega)) (by omega),
    fun l hl ↦ hs.fw (h.counts l hl) (w4 l hl) (by omega), hs.fw h.nPub w5 (by omega)⟩
  have hlen : c.a.colBufs.length = c.a.cols.length := hE.call.inputs.inputsAt.2.2.2.2.2.2.1.2.1
  refine cols_same hs hi (held_vb (b := (B.cols, c.a.cols.length + 16)) (n := 16) (fun x hx ↦ ho x (List.mem_append_left _ hx)) ?_) (fun i hi j hj ↦ ?_) h.colsAt
  · rw [List.length_append, pubCols_length]
    exact Nat.le_refl _
  · by_cases hi' : i < c.a.cols.length
    · rw [List.getElem_append_left hi'] at hj
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hi')]
      exact col_inputs hE hi' hj
    · rw [List.getElem_append_right (by omega)] at hj
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      exact pub_inputs hE _ hj

theorem slotsAt_eqs {d d' : DataMem} {a : BitVec 64} {xs : Array (Option E)} (h : Eqs d d' a (24 * xs.size)) (hx : SlotsAt d a xs) : SlotsAt d' a xs := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨h1, fun i hi ↦ by rw [h i hi]; exact h2 i hi, fun i hi v hv ↦ (h.sub (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (h3 i hi v hv)⟩

theorem LevelsOk.keep {v : Levels} (h : LevelsOk c V v m) (hs : Stay c L own m m') (ho : ∀ b ∈ levBlocks V v, b ∈ own) (hw : levelsClear L = true) : LevelsOk c V v m' := fun k hk l hl ↦ by
  simp only [levelsClear, Bool.and_eq_true] at hw
  obtain ⟨⟨w1, w2⟩, w3⟩ := hw
  obtain ⟨h1, h2⟩ := h k hk l hl
  have e : Eqs m.dmem m'.dmem (bf c.m0 (levOff k + 24 * l)) 24 := by
    match k, hk with
    | 0, _ => exact hs.eqs (clear_sub w1 (by simp only [levOff]; omega) (by simp only [levOff]; omega)) (by simp only [levOff]; omega)
    | 1, _ => exact hs.eqs (clear_sub w2 (by simp only [levOff]; omega) (by simp only [levOff]; omega)) (by simp only [levOff]; omega)
    | 2, _ => exact hs.eqs (clear_sub w3 (by simp only [levOff]; omega) (by simp only [levOff]; omega)) (by simp only [levOff]; omega)
  have hle : (levelAt v k l).size ≤ levCap v k l := h1.le
  exact ⟨h1.keep e, slotsAt_eqs (hs.held (held_vb (b := (V k l, levCap v k l)) (n := 24) (fun x hx ↦ ho x (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hx⟩⟩)) hle)) h2⟩

theorem GroupsOk.keep {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} (h : GroupsOk c G shs gs m) (hs : Stay c L own m m') (ho : ∀ b ∈ G.blocks gs, b ∈ own) (hw : groupsClear L = true) : GroupsOk c G shs gs m' := by
  simp only [groupsClear, Bool.and_eq_true] at hw
  obtain ⟨⟨w1, w2⟩, w3⟩ := hw
  refine ⟨hs.fw h.shapesCap w1 (by omega), hs.fw h.shapesPtr w2 (by omega), ⟨h.shapes.1, pairs_eqs (hs.held (held_vb (fun x hx ↦ ho x (List.mem_append_left _ (List.mem_append_left _ hx))) h.shapes.1)) h.shapes.2⟩,
    ⟨h.groups.1.keep (hs.eqs w3 (by omega)), h.groups.2⟩, fun g hg ↦ ?_⟩
  have hle := h.groups.1.le
  have e : Eqs m.dmem m'.dmem G.buf.1 (24 * G.buf.2) := hs.held (held_vb (fun x hx ↦ ho x (List.mem_append_left _ (List.mem_append_right _ hx))) (Nat.le_refl _))
  refine leafBlocks_same (h.each g hg) (e.sub (by omega)) hs.own fun b hb ↦ ho b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩))
  rwa [List.getD_eq_getElem _ _ hg]

end

end

end ProverAsm.Bus.X64.Balance.CutState
