module

public import ProverAsm.Bus.X64.Balance.CutRows
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# What `leaf::prove_balance` has in its frame and its blocks, across a step

`Stay c L bs m m'`: the frame outside the ranges `L`, the stack arguments and the blocks `bs` are the same. With it each part of a cut goes over a step: `Words0.keep`, `WordsP.keep`, `SidesOk.keep`, `PointOk.keep`.
Whether `L` is clear of a part is a computation (`words0Clear` and its like).

`bf_nat`, `mine_frame`: a word of the frame as a number, and that the body itself writes it.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64.Balance.Decompose (push sideBlks sideLay sideBeta)
open ProverAsm.Statement.Whir (VecUsizesAt UsizesAt)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (busBits)

@[expose] public section

/-- **The frame outside `L`, the stack arguments and the blocks `bs` are the same.** -/
structure Stay (c : Call) (L : List (Nat × Nat)) (bs : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop where
  fr : FrSame c.m0 2456 (2456 + 8 + 64) L m.dmem m'.dmem
  own : OwnSame bs m.dmem m'.dmem

/-- The ranges `L` are clear of the words of `Words0`. -/
def words0Clear (L : List (Nat × Nat)) : Bool := clear L 600 && clear L 1104 && clear L 1288 && (List.range 3).all fun l ↦ clear L (1296 + 32 * l) 24

def wordsPClear (L : List (Nat × Nat)) : Bool := clear L 56 && clear L 208 && clear L 728

def sidesClear (L : List (Nat × Nat)) : Bool := clear L 592 && clear L 240 && clear L 1680 192 && (List.range 3).all fun l ↦ clear L (1320 + 32 * l)

end

public section

theorem clear_sub {L : List (Nat × Nat)} {o n o' n' : Nat} (h : clear L o n = true) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : clear L o' n' = true := by
  simp only [clear, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h ⊢
  exact fun r hr ↦ (h r hr).imp (by omega) (by omega)

section
variable {c : Call} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {m m' : MachineData} {o n v : Nat}

theorem Stay.eqs (h : Stay c L bs m m') (hc : clear L o n = true) (ho : o + n ≤ 2528) : Eqs m.dmem m'.dmem (bf c.m0 o) n := Eqs.ofFrame h.fr hc ho

theorem Stay.fw (h : Stay c L bs m m') (hw : FW c m o v) (hc : clear L o = true) (ho : o + 8 ≤ 2528) : FW c m' o v := (h.eqs hc ho).wordAt hw

theorem Stay.held (h : Stay c L bs m m') {p : BitVec 64} (hp : Held bs p n) : Eqs m.dmem m'.dmem p n := Eqs.ofOwn h.own hp

theorem bf_off (m0 : MachineData) (o k : Nat) : off (bf m0 o) k = bf m0 (o + k) := by rw [off, bf, bf, BitVec.add_assoc, BitVec.ofNat_add]

theorem VecOf.keep {d d' : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {len : Nat} (h : VecOf d a b len) (he : Eqs d d' a 24) : VecOf d' a b len := ⟨he.vec h.1, (he.mono (by omega)).usize h.2⟩

end

section
variable [Kraken.Labels] {c : Call} {L : List (Nat × Nat)} {bs own own' : List (BitVec 64 × Nat)} {m m' : MachineData} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {δ δ' : Nat} {F : Fix}
  {o n : Nat} {q : BitVec 64}

/-- **The bytecode is the same**: it is an input. -/
theorem Body.bytecode (hE : AtEntry c) (h : Body c σ' lines own δ m) (h' : Body c σ'' lines' own' δ' m') : Eqs m.dmem m'.dmem (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * c.a.L.bytecode.length) := by
  have key : ∀ {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}, Body c σ' lines own δ m → KsAt m.dmem (BitVec.ofNat 64 (stackArg c.m0 4)) c.a.L.bytecode :=
    fun h ↦ (hE.call.inputs.stable _ fun _ hq ↦ h.inputs hE hq).2.2.2.2.2.2.2.2.1
  have hl := length_flatMap K_length c.a.L.bytecode
  exact fun i hi ↦ ((key h').2 i (by omega)).trans ((key h).2 i (by omega)).symm

omit [Kraken.Labels] in
theorem pubCol_len (a : BalanceArgs) {i : Nat} (hi : i < (pubCols a).length) : i < 2 ^ busBits ∧ (pubCols a)[i].length ≤ a.L.bytecode.length / 2 ^ busBits := by
  have h0 : i < 2 ^ busBits := by rwa [pubCols, List.length_map, Array.length_toList, ProverAsm.Model.Bus.Leaves.publicCols, Array.size_ofFn] at hi
  refine ⟨h0, ?_⟩
  simp only [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, List.getElem_map, Array.length_toList, Array.getElem_toList, Array.getElem_ofFn, Array.size_extract, List.size_toArray]
  generalize a.L.bytecode.length / 2 ^ busBits = n
  rw [Nat.add_mul, Nat.one_mul]
  generalize i * n = x
  omega

omit [Kraken.Labels] in
/-- Column `i` of the bytecode is in the bytecode. -/
theorem pubCol_within (hlen : c.a.L.bytecode.length = 2 ^ c.a.L.logBytecode * 2 ^ busBits) {i : Nat} (hi : i < (pubCols c.a).length) :
    i < 2 ^ busBits ∧ (pubBufs c).getD i 0 = off (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * (i * 2 ^ c.a.L.logBytecode)) ∧
      8 * (i * 2 ^ c.a.L.logBytecode) + 8 * (pubCols c.a)[i].length ≤ 8 * c.a.L.bytecode.length := by
  obtain ⟨hi', h2⟩ := pubCol_len c.a hi
  have hb : (pubBufs c).getD i 0 = off (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * (i * 2 ^ c.a.L.logBytecode)) := by
    unfold pubBufs
    generalize 2 ^ busBits = b at hi' ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']
    rfl
  refine ⟨hi', hb, ?_⟩
  have h1 := Nat.mul_le_mul_right (2 ^ c.a.L.logBytecode) (Nat.succ_le_of_lt hi')
  rw [Nat.mul_comm (2 ^ busBits), ← hlen, Nat.succ_mul] at h1
  have hn : c.a.L.bytecode.length / 2 ^ busBits = 2 ^ c.a.L.logBytecode := by rw [hlen, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [hn] at h2
  generalize i * 2 ^ c.a.L.logBytecode = x at h1 ⊢
  omega

/-- **The words of every cut**, over a step that leaves the layouts' blocks. -/
theorem Words0.keep (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hb' : Body c σ'' lines' own' δ' m') (h : Words0 c F m) (hs : Stay c L bs m m') (hc : words0Clear L = true) (hF : ∀ b ∈ F.blocks0 c.a, b ∈ bs) :
    Words0 c F m' := by
  simp only [words0Clear, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine ⟨hs.fw h.pub h1 (by omega), hs.fw h.sponge h2 (by omega), hs.fw h.out h3 (by omega), fun l hl ↦ ?_, h.pubAt.1, h.pubAt.2.1, fun i hi ↦ ?_⟩
  · obtain ⟨hv, hu⟩ := h.offs l hl
    have he := hs.eqs (h4 l hl) (by omega)
    have hlen := (ProverAsm.Contract.Layout.vec_unique hv.1 hu.1).2
    refine ⟨hv.keep he, he.vec hu.1, (hs.held (held_vb (b := (F.offs l, (sideBlks c.a l).length)) (fun b hb ↦ hF b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hb⟩))) ?_)).usizes hu.2⟩
    exact Nat.le_of_eq hlen.symm
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h.pubAt.2.2 i hi
    obtain ⟨k1, k2, k3⟩ := pubCol_within hE.call.inputs.len hi
    have hp : Eqs m.dmem m'.dmem F.pub 256 := hs.held (.inr ⟨_, hF _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, Nat.le_refl _⟩)
    have k1' : i < 16 := k1
    refine ⟨(hp.sub (by omega)).usize g1, (hp.sub (by omega)).usize g2, g3, g4, ?_⟩
    have := (Body.bytecode hE hb hb').sub k3
    rw [← k2] at this
    exact this.ks g5

omit [Kraken.Labels] in
theorem WordsP.keep (h : WordsP c m) (hs : Stay c L bs m m') (hc : wordsPClear L = true) : WordsP c m' := by
  simp only [wordsPClear, Bool.and_eq_true] at hc
  exact ⟨hs.fw h.len hc.1.1 (by omega), hs.fw h.ptr hc.1.2 (by omega), hs.fw h.bytes hc.2 (by omega)⟩

omit [Kraken.Labels] in
/-- **The sides**, over a step that leaves their weights. -/
theorem SidesOk.keep {w : List E} {beta : E} (h : SidesOk c F w beta m) (hs : Stay c L bs m m') (hc : sidesClear L = true) (hw : (F.w, 384) ∈ bs) (hcw : (F.cw, 384) ∈ bs) : SidesOk c F w beta m' := by
  simp only [sidesClear, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have hb : ∀ {o n}, 1680 ≤ o → o + n ≤ 1872 → clear L o n = true := fun h5 h6 ↦ clear_sub h3 h5 h6
  refine ⟨hs.fw h.wPtr h1 (by omega), hs.fw h.cwPtr h2 (by omega), fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · exact ⟨hs.fw (h.blocks l hl).1 (hb (by omega) (by omega)) (by omega), hs.fw (h.blocks l hl).2 (hb (by omega) (by omega)) (by omega)⟩
  · exact ⟨hs.fw (h.layout l hl).1 (hb (by omega) (by omega)) (by omega), hs.fw (h.layout l hl).2 (h4 l hl) (by omega)⟩
  · obtain ⟨g1, g2, g3, g4⟩ := h.weights l hl
    refine ⟨hs.fw g1 (hb (by omega) (by omega)) (by omega), hs.fw g2 (hb (by omega) (by omega)) (by omega), (hs.held (.inr ?_)).es g3, g4⟩
    rw [g4]
    unfold Fix.sideW
    split
    · exact ⟨_, hcw, rfl, Nat.le_refl _⟩
    · exact ⟨_, hw, rfl, Nat.le_refl _⟩
  · exact (hs.eqs (n := 24) (hb (by omega) (by omega)) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (h.betas l hl)

omit [Kraken.Labels] in
/-- **The point**, over a step that leaves its block. -/
theorem PointOk.keep {z : BitVec 64 × Nat} {zeta : List E} (h : PointOk c z zeta m) (hs : Stay c L bs m m') (hc : clear L 1392 24 = true) (hz : ∀ b ∈ vb 24 z, b ∈ bs) : PointOk c z zeta m' :=
  ⟨h.1.keep (hs.eqs hc (by omega)), (hs.held (held_vb hz h.1.le)).es h.2⟩

/-! ## The frame's bytes -/

/-- A word of the frame as a number. -/
theorem bf_nat (hE : AtEntry c) (hS : 2456 ≤ c.S) (ho : o < 2528) : (bf c.m0 o).toNat = (rspOf c.m0).toNat - 2456 + o := hE.home.slot_nat hE.args.wrap (F := 2456) hS ho

theorem bf_range (hE : AtEntry c) (hS : 2456 ≤ c.S) (ho : o + n ≤ 2528) (hq : InRange (bf c.m0 o) n q) : (rspOf c.m0).toNat - 2456 + o ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456 + o + n := by
  by_cases hn : n = 0
  · subst hn; exact absurd hq (Nat.not_lt_zero _)
  have h1 := bf_nat hE hS (o := o) (by omega)
  have h2 := hE.home.rsp
  have h3 := hE.args.wrap
  have h4 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
  omega

/-- **The body writes its frame below the pushed registers itself.** -/
theorem mine_frame (hE : AtEntry c) (hS : 2456 ≤ c.S) (ho : o + n ≤ 2408) (hq : InRange (bf c.m0 o) n q) : scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q := by
  have h1 := bf_range hE hS (by omega) hq
  have h2 := hE.home.rsp
  exact ⟨hE.home.stk.mpr (by omega), fun hx ↦ by have := (hE.home.pushes (by omega)).mp hx; omega⟩

end

#guard_axioms Words0.keep
#guard_axioms SidesOk.keep
#guard_axioms mine_frame

end

end ProverAsm.Bus.X64.Balance.CutState
