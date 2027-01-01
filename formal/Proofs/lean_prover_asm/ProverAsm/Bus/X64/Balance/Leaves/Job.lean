module

public import ProverAsm.Bus.X64.Balance.Leaves.Image
public import ProverAsm.Bus.X64.Balance.Leaves.Reads
public import ProverAsm.Bus.X64.Balance.Leaves.Code
public import ProverAsm.Bus.X64.Balance.Leaves.Written
public import ProverAsm.Bus.X64.Balance.Leaves.Run
public import ProverAsm.Bus.X64.Balance.CutRows
import ProverAsm.Bus.X64.Balance.Steps.Scan
import ProverAsm.Heavy

/-!
# The leaves' job at the cut

`jobOf` is `build_leaves`' job with the objects of the cut `AtTasks`. `jobOf_inv` gives its invariant in each memory with the bytes that the job reads, `jobOf_room` and `jobOf_filled` its premises, `jobOf_use` where its bytes are.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Whir.Rec.Kit ProverAsm.Model.Bus.Leaves
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.Bus.Callees

@[expose] public section

/-- The columns, the bytecode's sixteen after the committed ones. -/
def colsOfCall (c : Call) : List (List K) := c.a.cols ++ pubCols c.a

/-- Where their words are. -/
def colBufsOf (c : Call) : List (BitVec 64) := c.a.colBufs ++ pubBufs c

/-- The frame's objects that the job reads: the environment's word, the captures, the `Vec`s of the tasks, of the groups and of the columns, the table of the levels' buffers. -/
def frameIns (c : Call) : List (BitVec 64 × Nat) := [(bf c.m0 2080, 8), (bf c.m0 272, 32), (bf c.m0 848, 24), (bf c.m0 816, 24), (bf c.m0 872, 24), (bf c.m0 1136, 72)]

/-- The held buffers that the job reads. -/
def heldIns (c : Call) (B : Blk) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) : List (BitVec 64 × Nat) :=
  [(ts.1, 24 * (tasksM c.a s).length), (G.buf.1, 24 * (groupsM c.a s).length), (B.cols, 16 * (colsOfCall c).length)] ++
    (List.range (groupsM c.a s).length).flatMap fun g ↦ ((G.bufs g).1, 88 * ((groupsM c.a s).getD g []).length) ::
      (List.range ((groupsM c.a s).getD g []).length).map fun j ↦ ((G.terms g j).1, 48 * (((groupsM c.a s).getD g []).getD j default).terms.size)

/-- The columns' words. -/
def colIns (c : Call) : List (BitVec 64 × Nat) := (List.range (colsOfCall c).length).map fun i ↦ ((colBufsOf c).getD i 0, 8 * ((colsOfCall c).getD i []).length)

/-- The constants that the job reads. -/
def constIns [Kraken.Labels] : List (BitVec 64 × Nat) := (addrOf BalanceCallees.oneLabel, 24) :: tableRegions leavesRodata

/-- **The job of the dispatch**, at the cut's objects. -/
def jobOf [Kraken.Labels] (c : Call) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) : LeavesJob where
  tasks := tasksM c.a s
  groups := groupsM c.a s
  cols := colsOfCall c
  lens := lenOf c.a s
  data := bf c.m0 2080
  c := bf c.m0 272
  tv := bf c.m0 848
  gv := bf c.m0 816
  cv := bf c.m0 872
  pv := bf c.m0 1136
  tp := ts.1
  gp := G.buf.1
  cp := B.cols
  bps g := (G.bufs g).1
  tps g j := (G.terms g j).1
  cs := colBufsOf c
  bases l s' := V l s'
  ins := frameIns c ++ heldIns c B G ts s ++ colIns c ++ constIns

end

public section

section
variable [Kraken.Labels] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} {d : DataMem} {q : BitVec 64} {own : List (BitVec 64 × Nat)} {δ : Nat}

/-! ## The constants -/

theorem leavesRodata_sub : ∀ t ∈ leavesRodata, t ∈ balanceRodata := by
  intro t ht
  simp only [leavesRodata, productsIntoRodata, leafFillRodata, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [balanceRodata, productsRodata, gkrRodata, productsIntoRodata, ProverAsm.Contract.Bus.Callees.oneLabel, ProverAsm.Statement.Bus.oneLabel]

theorem one_sub : (ProverAsm.Contract.Bus.BalanceCallees.oneLabel, (1 : E).toBytes) ∈ balanceRodata := by
  have e : (1 : E).toBytes = ProverAsm.Statement.wordsLE [1, 0, 0] := by decide +kernel
  rw [e]
  simp [balanceRodata, productsRodata, ProverAsm.Contract.Bus.BalanceCallees.oneLabel, ProverAsm.Statement.Bus.oneLabel]

theorem const_region {t : Label × List UInt8} (ht : t ∈ balanceRodata) : (addrOf t.1, t.2.length) ∈ roRs := List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht))

/-- A constant of the function at a cut. -/
theorem const_at (hE : AtEntry c) (h : Body c σ' lines own δ m) {t : Label × List UInt8} (ht : t ∈ balanceRodata) : BytesAt m.dmem (addrOf t.1) t.2 := fun i hi ↦
  ((roAt_entry hE).now hE.home h.call ⟨_, const_region ht, inRange_lt' hi⟩).1.trans ((hE.call.inputs.tables t ht).1.1 i hi)

/-! ## Regions -/

omit [Kraken.Labels] in
theorem off_bf {m0 : MachineData} (a b : Nat) : off (bf m0 a) b = bf m0 (a + b) := by unfold off bf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem off_off (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bf_nat (hE : AtEntry c) (hS : 2456 ≤ c.S) {o : Nat} (ho : o ≤ 2456) : (bf c.m0 o).toNat = (rspOf c.m0).toNat - 2456 + o := by
  have h1 := hE.home.rsp
  have h2 : (rspOf c.m0 - 2456#64).toNat = (rspOf c.m0).toNat - 2456 := hE.home.sub hS
  rw [bf, BitVec.toNat_add, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem frame_mem {r : BitVec 64 × Nat} (h : r ∈ frameIns c) : ∃ o n, r = (bf c.m0 o, n) ∧ 272 ≤ o ∧ o + n ≤ 2408 := by
  simp only [frameIns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide, by decide⟩

/-- The bytes of a held buffer are in a held block. -/
theorem held_block {p : BitVec 64} {n : Nat} (h : Held own p n) (hq : InRange p n q) : ∃ b ∈ own, InRange b.1 b.2 q := by
  rcases h with rfl | ⟨b, hb, rfl, hn⟩
  · exact absurd hq (Nat.not_lt_zero _)
  · exact ⟨b, hb, Nat.lt_of_lt_of_le hq hn⟩

theorem held_region (h : Body c σ' lines own δ m) {p : BitVec 64} {n : Nat} (hp : Held own p n) : Mapped m.dmem p n ∧ NoWrap p n := by
  rcases hp with rfl | ⟨b, hb, rfl, hn⟩
  · exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), by unfold NoWrap; have := p.isLt; omega⟩
  · refine ⟨fun i hi ↦ (live_byte h.call.la (h.call.own.live b hb) (inRange_lt' (Nat.lt_of_lt_of_le hi hn))).1, ?_⟩
    have := (h.call.own.stack b hb).1
    unfold NoWrap at this ⊢
    omega

/-! ## The held buffers that the job reads, and the levels -/

theorem pubCols_length (hE : AtEntry c) : (pubCols c.a).length = 16 ∧ ∀ k < 16, ((pubCols c.a).getD k []).length = 2 ^ c.a.L.logBytecode := by
  obtain ⟨h1, h2⟩ := size_publicCols (bc := c.a.L.bytecode.toArray) (n := 2 ^ c.a.L.logBytecode) (by rw [List.size_toArray, hE.call.inputs.len, Nat.mul_comm])
  refine ⟨by rw [pubCols, List.length_map, Array.length_toList, h1], fun k hk ↦ ?_⟩
  have hk' : k < (publicCols c.a.L.bytecode.toArray).size := by omega
  have := h2 k hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some] at this
  rw [pubCols, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, Array.length_toList, this]

theorem cols_length (hE : AtEntry c) : (colsOfCall c).length = c.a.cols.length + 16 := by rw [colsOfCall, List.length_append, (pubCols_length hE).1]

/-- The blocks of the cut's buffers that the job reads. -/
private abbrev ReadBlocks (c : Call) (B : Blk) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) : List (BitVec 64 × Nat) := B.blocks c.a s ++ (G.blocks (groupsM c.a s) ++ vb 24 ts)

theorem group_get {g : Nat} (h : g < (groupsM c.a s).length) : (groupsM c.a s).getD g [] = (groupsM c.a s)[g] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem heldIns_held (hE : AtEntry c) (hA : AtTasks c F B V G ts s sp σ' lines m) {r : BitVec 64 × Nat} (hr : r ∈ heldIns c B G ts s) : Held (ReadBlocks c B G ts s) r.1 r.2 := by
  have inG : ∀ {x}, x ∈ G.blocks (groupsM c.a s) → x ∈ ReadBlocks c B G ts s := fun hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)
  have inL : ∀ {g}, g < (groupsM c.a s).length → ∀ {x}, x ∈ lbBlocks (G.bufs g) (G.terms g) ((groupsM c.a s).getD g []).length → x ∈ ReadBlocks c B G ts s := fun hg _ hx ↦
    inG (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hg, hx⟩))
  unfold heldIns at hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact held_vb (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ hx)) hA.tasks.1.le
    · exact held_vb (fun x hx ↦ inG (List.mem_append_left _ (List.mem_append_right _ hx))) hA.groups.groups.1.le
    · exact held_vb (b := (B.cols, c.a.cols.length + 16)) (fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) (cols_length hE).le
  · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hr
    have hg := List.mem_range.mp hg
    have hL := hA.groups.each g hg
    rcases List.mem_cons.mp hr with rfl | hr
    · refine held_vb (fun x hx ↦ inL hg (List.mem_append_left _ hx)) ?_
      rw [group_get hg]
      exact hL.1.le
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      have hj := List.mem_range.mp hj
      refine held_vb (fun x hx ↦ inL hg (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩))) ?_
      rw [group_get hg] at hj ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact (hL.2.2 j hj).2.2

omit [Kraken.Labels] in
theorem lenOf_pos (a : BalanceArgs) (s : BusState) (l : Nat) : 0 < lenOf a s l := by
  unfold lenOf sideLen
  split
  · exact Nat.one_pos
  · rename_i h
    generalize ((sidesM a s).getD l default).1 = bs at h ⊢
    match bs, h with
    | b :: bs, _ =>
      rw [List.map_cons, List.sum_cons]
      have := Nat.two_pow_pos b.kappa
      omega

omit [Kraken.Labels] in
theorem level_size (a : BalanceArgs) (s : BusState) {l : Nat} (hl : l < 3) (s' : Nat) : lenOf a s s' / 4 ^ l ≤ (levelAt (levels0 a s) l s').size ∧ 0 < (levelAt (levels0 a s) l s').size := by
  have := lenOf_pos a s s'
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> simp only [levelAt, levels0, Array.size_replicate] <;> omega

/-- A level's buffer is a held block. -/
theorem level_block (hA : AtTasks c F B V G ts s sp σ' lines m) {l s' : Nat} (hl : l < 3) (hs : s' < 3) :
    ∃ n, (V l s', n) ∈ levBlocks V (levels0 c.a s) ∧ 24 * (lenOf c.a s s' / 4 ^ l) ≤ n ∧ 0 < n := by
  have hle := (hA.levels l hl s' hs).1.le
  obtain ⟨h1, h2⟩ := level_size c.a s hl s'
  refine ⟨24 * levCap (levels0 c.a s) l s', ?_, Nat.mul_le_mul_left _ (h1.trans hle), by have : _ ≤ levCap _ _ _ := hle; omega⟩
  refine List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, List.mem_flatMap.mpr ⟨s', List.mem_range.mpr hs, ?_⟩⟩
  rw [vb, ite_eq_right (by show levCap _ _ _ ≠ 0; have : _ ≤ levCap _ _ _ := hle; omega)]
  exact List.mem_singleton_self _

/-- Two levels' blocks are not one. -/
theorem levels_apart (hA : AtTasks c F B V G ts s sp σ' lines m) {l s1 l' s2 : Nat} (hl : l < 3) (hs : s1 < 3) (hl' : l' < 3) (hs' : s2 < 3) (hne : (l, s1) ≠ (l', s2)) :
    Apart (V l s1) (24 * (lenOf c.a s s1 / 4 ^ l)) (V l' s2) (24 * (lenOf c.a s s2 / 4 ^ l')) := by
  have hp := hA.base.body.call.own.apart
  have hp : (levBlocks V (levels0 c.a s)).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hp).2.1).1).1).2.1
  have mem : ∀ l < 3, ∀ s' < 3, ∃ n, (V l s', n) ∈ vb 24 (V l s', levCap (levels0 c.a s) l s') ∧ 24 * (lenOf c.a s s' / 4 ^ l) ≤ n := fun l hl s' hs ↦ by
    have hle := (hA.levels l hl s' hs).1.le
    obtain ⟨h1, h2⟩ := level_size c.a s hl s'
    refine ⟨24 * levCap (levels0 c.a s) l s', ?_, Nat.mul_le_mul_left _ (h1.trans hle)⟩
    rw [vb, ite_eq_right (by show levCap _ _ _ ≠ 0; have : _ ≤ levCap _ _ _ := hle; omega)]
    exact List.mem_singleton_self _
  obtain ⟨n, hn, h1⟩ := mem l hl s1 hs
  obtain ⟨n', hn', h2⟩ := mem l' hl' s2 hs'
  have weak : Apart (V l s1) n (V l' s2) n' ∨ Apart (V l' s2) n' (V l s1) n := by
    obtain ⟨hp1, hp2⟩ := List.pairwise_flatMap.mp hp
    have hl2 : l = l' ∨ l < l' ∨ l' < l := by omega
    have inn : ∀ l s', s' < 3 → ∀ {x}, x ∈ vb 24 (V l s', levCap (levels0 c.a s) l s') → x ∈ (List.range 3).flatMap fun s' ↦ vb 24 (V l s', levCap (levels0 c.a s) l s') := fun l s' hs _ hx ↦
      List.mem_flatMap.mpr ⟨s', List.mem_range.mpr hs, hx⟩
    rw [List.pairwise_iff_getElem] at hp2
    rcases hl2 with rfl | h | h
    · have hp3 := (List.pairwise_flatMap.mp (hp1 l (List.mem_range.mpr hl))).2
      rw [List.pairwise_iff_getElem] at hp3
      have hs2 : s1 < s2 ∨ s2 < s1 := by
        have : s1 ≠ s2 := fun e ↦ hne (by rw [e])
        omega
      rcases hs2 with h | h
      · have := hp3 s1 s2 (by simpa using hs) (by simpa using hs') h
        simp only [List.getElem_range] at this
        exact .inl (this _ hn _ hn')
      · have := hp3 s2 s1 (by simpa using hs') (by simpa using hs) h
        simp only [List.getElem_range] at this
        exact .inr (this _ hn' _ hn)
    · have := hp2 l l' (by simpa using hl) (by simpa using hl') h
      simp only [List.getElem_range] at this
      exact .inl (this _ (inn l s1 hs hn) _ (inn l' s2 hs' hn'))
    · have := hp2 l' l (by simpa using hl') (by simpa using hl) h
      simp only [List.getElem_range] at this
      exact .inr (this _ (inn l' s2 hs' hn') _ (inn l s1 hs hn))
  unfold Apart at weak ⊢
  omega

/-! ## The columns' words -/

omit [Kraken.Labels] in
/-- **The bytes that a fact of an input names are input bytes**: the fact holds in each memory with the same inputs, so none of its bytes may change. -/
theorem in_inputs {d : DataMem} {I : BitVec 64 → Prop} {a : BitVec 64} {bs : List UInt8} (h : ∀ d', (∀ p, I p → d'.get? p = d.get? p) → BytesAt d' a bs) {i : Nat} (hi : i < bs.length) : I (a + BitVec.ofNat 64 i) := by
  by_contra hn
  have h1 := h (d.insert (a + BitVec.ofNat 64 i) (bs[i] + 1)) (fun p hp ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?, if_neg]
    intro e
    exact hn (eq_of_beq e ▸ hp)) i hi
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self, Option.some.injEq] at h1
  generalize bs[i] = x at h1
  have h2 : (1 : UInt8) = 0 := by
    have := congrArg (· - x) h1
    simpa [UInt8.add_comm, UInt8.add_sub_cancel] using this
  exact absurd h2 (by decide)

theorem ks_inputs {d : DataMem} {I : BitVec 64 → Prop} {a : BitVec 64} {xs : List K} (h : ∀ d', (∀ p, I p → d'.get? p = d.get? p) → KsAt d' a xs) {i : Nat} (hi : i < 8 * xs.length) : I (a + BitVec.ofNat 64 i) :=
  in_inputs (bs := xs.flatMap K.toBytes) (fun d' h' ↦ (h d' h').2) (by rw [length_flatMap K_length]; exact hi)

/-- **The columns' words are inputs of the call.** -/
theorem col_inputs (hE : AtEntry c) {i : Nat} (hi : i < (colsOfCall c).length) {t : Nat} (ht : t < 8 * ((colsOfCall c).getD i []).length) : c.a.inputs (off ((colBufsOf c).getD i 0) t) := by
  have hst := hE.call.inputs.stable
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := hE.call.inputs.inputsAt
  have hl : c.a.colBufs.length = c.a.cols.length := hc.2.1
  rw [cols_length hE] at hi
  by_cases h : i < c.a.cols.length
  · have e1 : (colsOfCall c).getD i [] = c.a.cols[i] := by rw [colsOfCall, List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h, Option.getD_some]
    have e2 : (colBufsOf c).getD i 0 = c.a.colBufs.getD i 0 := by rw [colBufsOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
    rw [e1] at ht
    rw [e2]
    exact ks_inputs (fun d' h' ↦ ((hst d' h').2.2.2.2.2.2.1.2.2 i h).2.2.2.2) ht
  · obtain ⟨k, rfl⟩ : ∃ k, i = c.a.cols.length + k := ⟨i - c.a.cols.length, by omega⟩
    have hk : k < 16 := by omega
    have e1 : (colsOfCall c).getD (c.a.cols.length + k) [] = (pubCols c.a).getD k [] := by
      rw [colsOfCall, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    have e2 : (colBufsOf c).getD (c.a.cols.length + k) 0 = off (BitVec.ofNat 64 (stackArg c.m0 4)) (8 * (k * 2 ^ c.a.L.logBytecode)) := by
      rw [colBufsOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, pubBufs, List.getElem?_map, List.getElem?_range (by exact hk), Option.map_some, Option.getD_some]
    rw [e1, (pubCols_length hE).2 k hk] at ht
    rw [e2, off_off]
    refine ks_inputs (fun d' h' ↦ (hst d' h').2.2.2.2.2.2.2.2.1) ?_
    have hlen := hE.call.inputs.len
    have : (k + 1) * 2 ^ c.a.L.logBytecode ≤ 16 * 2 ^ c.a.L.logBytecode := Nat.mul_le_mul_right _ hk
    have e : (k + 1) * 2 ^ c.a.L.logBytecode = k * 2 ^ c.a.L.logBytecode + 2 ^ c.a.L.logBytecode := Nat.succ_mul _ _
    have hb : 2 ^ c.a.L.logBytecode * 2 ^ busBits = 16 * 2 ^ c.a.L.logBytecode := Nat.mul_comm _ _
    omega

/-! ## Where the job's bytes are -/

/-- **A byte that the job reads**: in the frame's objects, in a held buffer, or a byte that the call only reads. -/
theorem input_cases (hE : AtEntry c) (hS : 2456 ≤ c.S) (hg : ∀ q, c.a.inputs q → GotApart q 1) (hA : AtTasks c F B V G ts s sp σ' lines m) (hq : (jobOf c B V G ts s).inputs q) :
    ((rspOf c.m0).toNat - 2456 + 272 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 48) ∨ InRegions (ReadBlocks c B G ts s) q ∨ RoByte c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 q := by
  have h1 := hE.home.rsp
  rcases inRegions_app.mp hq with hq | hq
  · rcases inRegions_app.mp hq with hq | hq
    · rcases inRegions_app.mp hq with ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩
      · obtain ⟨o, n, rfl, ho, hn⟩ := frame_mem hr
        have e := bf_nat hE hS (o := o) (by omega)
        rw [inRange_iff (by rw [e]; omega), e] at hin
        exact .inl (by omega)
      · exact .inr (.inl (held_block (heldIns_held hE hA hr) hin))
    · obtain ⟨r, hr, hin⟩ := hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      refine .inr (.inr (input_ro hE hg ?_))
      have := col_inputs hE (List.mem_range.mp hi) hin
      rwa [off, BarFix.at_off] at this
  · refine .inr (.inr (roByte_of hE.home (roAt_entry hE) ?_))
    obtain ⟨r, hr, hin⟩ := hq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, const_region one_sub, by rw [show (1 : E).toBytes.length = 24 from eBytes_length 1]; exact hin⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, const_region (leavesRodata_sub t ht), hin⟩

theorem readBlocks_own {x : BitVec 64 × Nat} (hx : x ∈ ReadBlocks c B G ts s) : x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) := by
  simp only [ReadBlocks, List.mem_append] at hx ⊢
  tauto

theorem levBlocks_own {x : BitVec 64 × Nat} (hx : x ∈ levBlocks V (levels0 c.a s)) : x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) := by
  simp only [List.mem_append]
  tauto

theorem out_block (hA : AtTasks c F B V G ts s sp σ' lines m) (hq : (jobOf c B V G ts s).Out q) : InRegions (levBlocks V (levels0 c.a s)) q := by
  obtain ⟨l, hl, s', hs, hin⟩ := hq
  obtain ⟨n, hn, hle, -⟩ := level_block hA hl hs
  exact ⟨_, hn, Nat.lt_of_lt_of_le hin hle⟩

/-- **The job writes none of the bytes that it reads.** -/
theorem out_input (hE : AtEntry c) (hS : 2456 ≤ c.S) (hg : ∀ q, c.a.inputs q → GotApart q 1) (hA : AtTasks c F B V G ts s sp σ' lines m) (ho : (jobOf c B V G ts s).Out q) : ¬ (jobOf c B V G ts s).inputs q := by
  intro hq
  obtain ⟨b, hb, hin⟩ := out_block hA ho
  have hbo := levBlocks_own (F := F) (B := B) (G := G) (ts := ts) hb
  rcases input_cases hE hS hg hA hq with h | ⟨b', hb', hin'⟩ | h
  · exact hA.base.body.call.own_stk hE.home hbo hin (hE.home.stkR.mpr (by omega))
  · have hp := (List.pairwise_append.mp hA.base.body.call.own.apart).2.1
    obtain ⟨p1, p2, p3⟩ := List.pairwise_append.mp hp
    obtain ⟨q1, q2, q3⟩ := List.pairwise_append.mp p1
    obtain ⟨r1, r2, r3⟩ := List.pairwise_append.mp q1
    have w := (hA.base.body.call.own.stack b hbo).1
    have w' := (hA.base.body.call.own.stack b' (readBlocks_own (V := V) (F := F) hb')).1
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact not_both_of_apart (r3 b' hb' b hb) w' w hin' hin
    · rcases List.mem_append.mp hb' with hb' | hb'
      · exact not_both_of_apart (q3 b (List.mem_append_right _ hb) b' hb') w w' hin hin'
      · exact not_both_of_apart (p3 b (List.mem_append_left _ (List.mem_append_right _ hb)) b' hb') w w' hin hin'
  · exact own_ro hA.base.body.call ⟨b, hbo, hin⟩ h.map h.own h.reg

/-! ## What the job reads -/

theorem jobOf_reads (hE : AtEntry c) (hS : 2456 ≤ c.S) (hA : AtTasks c F B V G ts s sp σ' lines m) (hd : ∀ r ∈ (jobOf c B V G ts s).ins, Eqs m.dmem d r.1 r.2) : (jobOf c B V G ts s).ReadsAt d := by
  have h1 := hE.home.rsp
  have b := hA.base.body
  have fr : ∀ {o n}, (bf c.m0 o, n) ∈ frameIns c → Eqs m.dmem d (bf c.m0 o) n := fun h ↦ hd _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have hl : ∀ {p n}, (p, n) ∈ heldIns c B G ts s → Eqs m.dmem d p n := fun h ↦ hd _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have wrap : ∀ {p n}, (p, n) ∈ heldIns c B G ts s → NoWrap p n := fun h ↦ by
    rcases heldIns_held hE hA h with h | ⟨x, hx, h⟩
    · have h : _ = 0 := h
      unfold NoWrap; rw [h]; exact Nat.le_of_lt (BitVec.isLt _)
    · exact (held_region b (.inr ⟨x, readBlocks_own hx, h⟩)).2
  have us : ∀ {o v : Nat}, FW c m o v → v < 2 ^ 64 → UsizeAt m.dmem (bf c.m0 o) v := fun h hv ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h hv
  have f0 : (bf c.m0 2080, 8) ∈ frameIns c := by simp [frameIns]
  have f1 : (bf c.m0 272, 32) ∈ frameIns c := by simp [frameIns]
  have f2 : (bf c.m0 848, 24) ∈ frameIns c := by simp [frameIns]
  have f3 : (bf c.m0 816, 24) ∈ frameIns c := by simp [frameIns]
  have f4 : (bf c.m0 872, 24) ∈ frameIns c := by simp [frameIns]
  have f5 : (bf c.m0 1136, 72) ∈ frameIns c := by simp [frameIns]
  have fw : ∀ {o n}, o + n ≤ 2456 → NoWrap (bf c.m0 o) n := fun {o n} ho ↦ by unfold NoWrap; rw [bf_nat hE hS (by omega)]; omega
  have t0 : (ts.1, 24 * (tasksM c.a s).length) ∈ heldIns c B G ts s := by simp [heldIns]
  have g0 : (G.buf.1, 24 * (groupsM c.a s).length) ∈ heldIns c B G ts s := by simp [heldIns]
  have c0 : (B.cols, 16 * (colsOfCall c).length) ∈ heldIns c B G ts s := by simp [heldIns]
  have gm : ∀ {g}, (hg : g < (groupsM c.a s).length) → ∀ {x}, x ∈ ((G.bufs g).1, 88 * ((groupsM c.a s).getD g []).length) ::
      (List.range ((groupsM c.a s).getD g []).length).map (fun j ↦ ((G.terms g j).1, 48 * (((groupsM c.a s).getD g []).getD j default).terms.size)) → x ∈ heldIns c B G ts s := fun hg _ hx ↦
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hg, hx⟩)
  obtain ⟨k0, k1, k2, k3⟩ := hA.captures
  obtain ⟨⟨_, -, t8, t16, -⟩, -⟩ := hA.tasks.1
  obtain ⟨⟨_, -, g8, g16, -⟩, -⟩ := hA.groups.groups.1
  obtain ⟨⟨_, -, c8, c16, -⟩, -⟩ := hA.blocks.cols
  have hcl := cols_length hE
  refine ⟨(fr f0).usize (us hA.env (BitVec.isLt _)), ((fr f1).mono (by decide)).usize (us k0 (BitVec.isLt _)), ((fr f1).sub (by decide)).usize (by rw [off_bf]; exact us k1 (BitVec.isLt _)),
    ((fr f1).sub (by decide)).usize (by rw [off_bf]; exact us k2 (BitVec.isLt _)), ((fr f1).sub (by decide)).usize (by rw [off_bf]; exact us k3 (BitVec.isLt _)),
    fw (by decide), fw (by decide), fw (by decide), fw (by decide), fw (by decide), fw (by decide), ((fr f2).sub (by decide)).usize t8, ((fr f2).sub (by decide)).usize t16, wrap t0, fun i hi ↦ ?_,
    ((fr f3).sub (by decide)).usize g8, ((fr f3).sub (by decide)).usize g16, wrap g0, fun g hg ↦ ?_, ((fr f4).sub (by decide)).usize c8,
    ((fr f4).sub (by decide)).usize (by rw [show (jobOf c B V G ts s).cols.length = c.a.cols.length + 16 from hcl]; exact c16), ?_, fun l hl' s' hs' ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hi : i < (tasksM c.a s).length := hi
    obtain ⟨a1, a2, a3⟩ := hA.tasks.2.2 i hi
    exact ⟨((hl t0).sub (by omega)).usize a1, ((hl t0).sub (by omega)).usize a2, ((hl t0).sub (by omega)).usize a3⟩
  · have hg : g < (groupsM c.a s).length := hg
    obtain ⟨⟨⟨_, -, e8, e16, -⟩, -⟩, -, hb⟩ := hA.groups.each g hg
    rw [off_off] at e8 e16
    have eg := group_get hg
    have hbuf := gm hg List.mem_cons_self
    rw [eg] at hbuf
    refine ⟨((hl g0).sub (by omega)).usize e8, ((hl g0).sub (by omega)).usize e16, wrap hbuf, fun j hj ↦ ?_⟩
    have hj : j < (groupsM c.a s)[g].length := hj
    have htm := gm hg (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by rw [eg]; exact hj), rfl⟩))
    rw [eg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at htm
    exact ProverAsm.Bus.X64.Balance.Steps.lb_agree (hb j hj).1 ((hl hbuf).sub (by omega)) (hl htm)
  · obtain ⟨n1, n2, n3⟩ := hA.blocks.colsAt
    refine ⟨n1, n2, fun i hi ↦ ?_⟩
    have hi : i < (colsOfCall c).length := hi
    obtain ⟨e1, e2, e3, e4, e5⟩ := n3 i hi
    have hr : ((colBufsOf c).getD i 0, 8 * ((colsOfCall c).getD i []).length) ∈ (jobOf c B V G ts s).ins := List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    have he := hd _ hr
    have ec : (colsOfCall c).getD i [] = (colsOfCall c)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [ec] at he
    exact ⟨((hl c0).sub (by omega)).usize e1, ((hl c0).sub (by omega)).usize e2, e3, e4, he.ks e5⟩
  · refine ((fr f5).sub (by omega)).usize ?_
    rw [off_bf, ← Nat.add_assoc]
    exact us (hA.table l hl' s' hs') (BitVec.isLt _)
  · refine (hd (addrOf BalanceCallees.oneLabel, 24) (List.mem_append_right _ List.mem_cons_self)).bytes (by rw [eBytes_length]) (const_at hE b one_sub)
  · exact (hd _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)))).bytes (Nat.le_refl _) (const_at hE b (leavesRodata_sub t ht))

/-! ## The model's facts -/

omit [Kraken.Labels] in
theorem sides_offsets (a : BalanceArgs) (s : BusState) : ∀ (l : Nat) (hl : l < (sidesM a s).length), (sidesM a s)[l].2.1.offsets = (stackOffsets (kappas (sidesM a s)[l])).1 := by
  intro l hl
  have hl3 : l < 3 := hl
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> rfl

omit [Kraken.Labels] in
theorem allCols_eq (c : Call) : allCols c.a = ((colsOfCall c).map List.toArray).toArray := by
  unfold allCols colsOfCall BalanceArgs.colsA pubCols
  apply Array.ext'
  simp [List.map_map, Function.comp_def]

/-- Each block of a group reads within the columns. -/
theorem group_reads (hE : AtEntry c) {grp : List LeafBlock} (hg : grp ∈ groupsM c.a s) : ∀ b ∈ grp, Reads (allCols c.a) (2 ^ 20) b ∧ b.side < 3 := by
  obtain ⟨sh, -, rfl⟩ := List.mem_map.mp hg
  refine reads_group (fun b hb ↦ reads_sides hE.call.honest s.w.toArray s.beta b ?_) sh
  have e : c.a.colsA.size = c.a.cols.length := by simp [BalanceArgs.colsA]
  rw [e]
  exact hb

theorem jobOf_filled : LeavesFilled (jobOf c B V G ts s) := fun grp hg ↦ buildLeaves_groupsFilled (sidesM c.a s) c.a.cols.length grp hg

theorem jobOf_apart : LeavesTasksApart (jobOf c B V G ts s) := fun t t' ht ht' hne l s' i v v' hl h h' ↦ by
  refine buildLeaves_tasksApart (sidesM c.a s) c.a.cols.length (sides_offsets c.a s) _ (fun l s' i v ↦ ?_) ht ht' hne hl h h'
  rcases (show l = 0 ∨ l = 1 ∨ 2 ≤ l by omega) with rfl | rfl | h2
  · simp only [Levels.get, noLevels, Array.getElem?_replicate]; split <;> simp
  · simp only [Levels.get, noLevels, Array.getElem?_replicate]; split <;> simp
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [Nat.add_comm]
    simp only [Levels.get, noLevels, Array.getElem?_replicate]; split <;> simp

theorem jobOf_room (hE : AtEntry c) (hA : AtTasks c F B V G ts s sp σ' lines m) : LeavesRoom (jobOf c B V G ts s) := by
  have held : ∀ {p n}, (p, n) ∈ heldIns c B G ts s → ∀ i < n, (jobOf c B V G ts s).inputs (off p i) := fun h i hi ↦ ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)), inRange_lt' hi⟩
  refine ⟨fun t ht ↦ ?_, fun grp hg blk hb ↦ ?_, fun g hg ↦ ?_, held (by simp [heldIns, jobOf]), fun i hi t ht ↦ ?_⟩
  · obtain ⟨g, hg, i, -, rfl⟩ := mem_tasks (blocks := lbsOf c.a s) ht
    exact Nat.lt_of_lt_of_eq hg (by simp [jobOf, groupsM, shapesM])
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := group_reads hE hg blk hb
    refine ⟨h4, Nat.lt_of_le_of_lt h1 (by decide), fun t ht i hi z hz ↦ ?_⟩
    have := h3 t ht i hi
    rw [allCols_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at this
    show z < ((colsOfCall c).getD i []).length
    rw [List.getD_eq_getElem?_getD]
    cases e : (colsOfCall c)[i]? with
    | none => rw [e] at this; simp at this; omega
    | some x => rw [e] at this; simp at this; simpa using Nat.lt_of_lt_of_le hz this
  · have hg : g < (groupsM c.a s).length := hg
    have eg := group_get hg
    have gm : ∀ {x}, x ∈ ((G.bufs g).1, 88 * ((groupsM c.a s).getD g []).length) ::
        (List.range ((groupsM c.a s).getD g []).length).map (fun j ↦ ((G.terms g j).1, 48 * (((groupsM c.a s).getD g []).getD j default).terms.size)) → x ∈ heldIns c B G ts s := fun hx ↦
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hg, hx⟩)
    have hbuf := gm List.mem_cons_self
    rw [eg] at hbuf
    refine ⟨held hbuf, fun j hj ↦ ?_⟩
    have hj : j < (groupsM c.a s)[g].length := hj
    have htm := gm (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by rw [eg]; exact hj), rfl⟩))
    rw [eg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at htm
    refine ⟨?_, held htm⟩
    rcases heldIns_held hE hA htm with h | ⟨x, hx, h⟩
    · have h : 48 * (groupsM c.a s)[g][j].terms.size = 0 := h
      show NoWrap (G.terms g j).1 (48 * (groupsM c.a s)[g][j].terms.size)
      unfold NoWrap; rw [h]; exact Nat.le_of_lt (BitVec.isLt _)
    · exact (held_region hA.base.body (.inr ⟨x, readBlocks_own hx, h⟩)).2
  · have hi : i < (colsOfCall c).length := hi
    refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)), inRange_lt' ?_⟩
    have ec : (colsOfCall c).getD i [] = (colsOfCall c)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [ec]
    exact ht

/-! ## The invariant -/

/-- Each region of the job's inputs does not wrap around. -/
theorem ins_wrap (hE : AtEntry c) (hS : 2456 ≤ c.S) (hA : AtTasks c F B V G ts s sp σ' lines m) : ∀ r ∈ (jobOf c B V G ts s).ins, NoWrap r.1 r.2 := by
  have h1 := hE.home.rsp
  have const : ∀ {t : Label × List UInt8}, t ∈ balanceRodata → NoWrap (addrOf t.1) t.2.length := fun ht ↦ (hE.call.inputs.tables _ ht).2.2.1
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨o, n, rfl, ho, hn⟩ := frame_mem hr
        show NoWrap (bf c.m0 o) n
        unfold NoWrap; rw [bf_nat hE hS (by omega)]; omega
      · rcases heldIns_held hE hA hr with h | ⟨x, hx, h⟩
        · unfold NoWrap; rw [h]; exact Nat.le_of_lt (BitVec.isLt _)
        · exact (held_region hA.base.body (.inr ⟨x, readBlocks_own hx, h⟩)).2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi := List.mem_range.mp hi
      have := (hA.blocks.colsAt.2.2 i hi).2.2.2.2.1
      have ec : (colsOfCall c).getD i [] = (colsOfCall c)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simp only [ec]
      exact this
  · rcases List.mem_cons.mp hr with rfl | hr
    · have := const one_sub
      rwa [show (1 : E).toBytes.length = 24 from eBytes_length 1] at this
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact const (leavesRodata_sub t ht)

/-- **The job's invariant**, in each memory with the bytes that the job reads, its own bytes data memory. -/
theorem jobOf_inv (hE : AtEntry c) (hS : 2456 ≤ c.S) (hg : ∀ q, c.a.inputs q → GotApart q 1) (hA : AtTasks c F B V G ts s sp σ' lines m) (hd : ∀ q, (jobOf c B V G ts s).inputs q → d.get? q = m.dmem.get? q)
    (hm : ∀ q, LeavesJ (jobOf c B V G ts s) q → (d.get? q).isSome) : LeavesInv (jobOf c B V G ts s) d := by
  have reads : ∀ d : DataMem, (∀ q, (jobOf c B V G ts s).inputs q → d.get? q = m.dmem.get? q) → (jobOf c B V G ts s).ReadsAt d := fun d hd ↦
    jobOf_reads hE hS hA fun r hr i hi ↦ hd _ ⟨r, hr, inRange_lt' hi⟩
  have cin : ∀ r ∈ constIns, ∀ i < r.2, (jobOf c B V G ts s).inputs (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ ⟨r, List.mem_append_right _ hr, inRange_lt' hi⟩
  have wrap := ins_wrap hE hS hA
  refine ⟨reads d hd, fun d' h' ↦ reads d' fun q hq ↦ (h' q hq).trans (hd q hq), fun r hr ↦ ⟨fun i hi ↦ hm _ (.inl ⟨r, hr, inRange_lt' hi⟩), wrap r hr⟩, fun p hp ↦ out_input hE hS hg hA hp, cin _ List.mem_cons_self,
    wrap _ (List.mem_append_right _ List.mem_cons_self), fun t ht ↦ ⟨wrap _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))), (hE.call.inputs.tables t (leavesRodata_sub t ht)).1.2, cin _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))⟩,
    buildLeaves_tasksFit (sidesM c.a s) c.a.cols.length (sides_offsets c.a s), fun grp hg' blk hb ↦ ?_, fun l hl s' hs' ↦ ?_⟩
  · have := (group_reads hE hg' blk hb).1.2.1
    omega
  · obtain ⟨⟨⟨_, -, -, -, -, -, -, h8⟩, -⟩, hw, -⟩ := hA.levels l hl s' hs'
    obtain ⟨hle, -⟩ := level_size c.a s hl s'
    refine ⟨fun i hi ↦ hm _ (.inr ⟨l, hl, s', hs', inRange_lt' hi⟩), ?_, h8, fun l' hl' s2 hs2 hne ↦ levels_apart hA hl hs' hl' hs2 hne⟩
    show NoWrap (V l s') (24 * (lenOf c.a s s' / 4 ^ l))
    unfold NoWrap at hw ⊢
    omega

/-! ## The job for the site -/

/-- **The dispatch's job and what its claims do.** -/
@[expose] def workOf (c : Call) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) : Work where
  job := leavesJob (jobOf c B V G ts s) (addrOf buildLeavesVtableLabel)
  task := leavesTask (jobOf c B V G ts s)
  Inv := LeavesInv (jobOf c B V G ts s)
  J := LeavesJ (jobOf c B V G ts s)
  R := (jobOf c B V G ts s).inputs
  W := leavesW (jobOf c B V G ts s)
  Wr := (jobOf c B V G ts s).Out

theorem jobOf_use (hE : AtEntry c) (hS : 2456 ≤ c.S) (hg : ∀ q, c.a.inputs q → GotApart q 1) (hA : AtTasks c F B V G ts s sp σ' lines m) :
    JobUse c.S 2456 c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) c.m0 site.frW
      (workOf c B V G ts s) := by
  have h1 := hE.home.rsp
  have b := hA.base.body.call
  have slot_nat : ∀ {x : Nat × Nat}, x ∈ site.frW → (slot c.m0 2456 x.1).toNat = (rspOf c.m0).toNat - 2456 + x.1 ∧ x.1 + x.2 ≤ 40 := fun {x} hx ↦ by
    have hb : x.1 + x.2 ≤ 40 := by revert x; decide
    exact ⟨bf_nat hE hS (by omega), hb⟩
  have own : ∀ {x}, x ∈ (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) → InRange x.1 x.2 q →
      Mine c.S (balancePs c.m0) (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) c.m0 q ∧
        ¬ ((rspOf c.m0).toNat - c.S ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456) ∧ ∀ x ∈ site.frW, ¬ InRange (slot c.m0 2456 x.1) x.2 q := fun {q x} hx hin ↦ by
    have hs := fun hq ↦ b.own_stk hE.home hx hin (hE.home.stkR.mpr hq)
    refine ⟨.inr (.inr ⟨x, hx, hin⟩), fun hq ↦ hs (by omega), fun y hy hq ↦ ?_⟩
    obtain ⟨e, hb⟩ := slot_nat hy
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact hs (by omega)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq
    · rcases input_cases hE hS hg hA hq with h | ⟨x, hx, hin⟩ | h
      · refine .inl ⟨.inl ⟨hE.home.stk.mpr (by omega), fun hx ↦ ?_⟩, by omega, fun y hy hx ↦ ?_⟩
        · have := (hE.home.pushes (by omega)).mp hx
          omega
        · obtain ⟨e, hb⟩ := slot_nat hy
          rw [inRange_iff (by rw [e]; omega), e] at hx
          omega
      · exact .inl (own (readBlocks_own hx) hin)
      · exact .inr h
    · obtain ⟨x, hx, hin⟩ := out_block hA hq
      exact .inl (own (levBlocks_own hx) hin)
  · obtain ⟨x, hx, hin⟩ := out_block hA hq
    exact ⟨x, levBlocks_own hx, hin⟩

theorem workOf_ok (hE : AtEntry c) (hS : 2456 ≤ c.S) (hg : ∀ q, c.a.inputs q → GotApart q 1) (hA : AtTasks c F B V G ts s sp σ' lines m) : (workOf c B V G ts s).Ok c.cell m := by
  have h1 := hE.home.rsp
  have U := jobOf_use hE hS hg hA
  have use := fun {q} (hq : (workOf c B V G ts s).J q) ↦ use_byte (Sr := 0) hE.home hA.base.body.call (by omega) (by omega) (by decide) U hq
  have hmap : ∀ q, LeavesJ (jobOf c B V G ts s) q → (m.dmem.get? q).isSome := fun q hq ↦ (use hq).1
  have inv := jobOf_inv hE hS hg hA (fun _ _ ↦ rfl) hmap
  have hf := levelsFit_of inv
  have hcell : ∀ i < 8, ¬ LeavesJ (jobOf c B V G ts s) (c.cell + BitVec.ofNat 64 i) := fun i hi hq ↦ (use hq).2.1 (.inl (.inr (.inr (.inr (.inl (inRange_lt' hi))))))
  refine ⟨?_, fun x x' hx q hw ↦ ⟨fun hw' ↦ ?_, out_input hE hS hg hA (w_out hw)⟩, fun _ hq ↦ .inl hq, fun _ _ hw ↦ ⟨.inr (w_out hw), w_out hw⟩, fun d hd hm ↦ jobOf_inv hE hS hg hA hd hm, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := leaves_confined hf (cell := c.cell) fun i hi hq ↦ hcell i hi (.inr hq)
    exact ⟨g1, fun x d d' h p hp ↦ g2 x d d' (fun p hp ↦ h p (.inr (hp.resolve_left id))) p hp, fun x i hi ↦ ⟨(g3 x i hi).1, fun hq ↦ hcell i hi (.inl hq)⟩⟩
  · have := leaves_raceFree hf jobOf_apart (fun l hl s1 hs1 l' hl' s2 hs2 hne ↦ levels_apart hA hl hs1 hl' hs2 hne) ⟨x.start, x.stop, 0⟩ ⟨x'.start, x'.stop, 1⟩ ⟨Nat.zero_ne_one, hx⟩ q hw (.inr hw')
    exact this
  · have hw := hA.tasks.2.1
    have hl := hA.tasks.1.le
    unfold NoWrap at hw
    show (tasksM c.a s).length < 2 ^ 62
    omega
where
  w_out {y : LeavesJob} {x : Claim} {q : BitVec 64} : leavesW y x q → y.Out q := fun ⟨_, _, _, h⟩ ↦ taskW_out h

end

end

#guard_axioms jobOf_room
#guard_axioms workOf_ok

end ProverAsm.Bus.X64.Balance.Leaves
