module

public import ProverAsm.Whir.X64.PcsOpen.Ladder

/-!
# `pcs::open`: the copied claims in memory

The call copies each `StackClaim` and its point. `qs` lists the copies made so far, the last one first, each its point's
buffer and its claim.

- `ptBlocks`: the points' blocks; an empty point has none. `clTxt`: the byte strings of the copies and of their points.
- `Conf`: the ghosts of the configuration and of the old out-of-domain point. `Bl` and `Tx`: all blocks that the call
  holds then, and their strings.
- `slot_bytes`: the 56 bytes that a leaf writes for one claim. `heap_slot`: the heap at such a leaf.
- `src_claim`, `src_point`, `mine_same`: what the caller's claims and the `Committed` hold, at any cut.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## Operations -/

theorem mul64 (x y : BitVec 64) : BinOp.mul.apply .W64 x y = x * y := by
  show ext .W64 (low .W64 x * low .W64 y) = _
  rw [ext64, low64, low64]

theorem eq64 {x y : BitVec 64} {b : Bool} (h : CmpOp.eq.apply .W64 x y = b) : b = true ↔ x = y := by
  rw [← h]
  show (low .W64 x == low .W64 y) = true ↔ _
  rw [low64, low64]
  exact beq_iff_eq

/-- `24 · n`, as the code computes it. -/
theorem mul24 (n : Nat) : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))
    (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * n) := by
  rw [add64, mul64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem off_off (b : BitVec 64) (x y : Nat) : off (off b x) y = off b (x + y) := by
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Bytes -/

theorem len_E (x : E) : x.toBytes.length = 24 := rfl

theorem len_Es : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, len_Es xs, len_E, List.length_cons]
    omega

theorem bytes_append {d : DataMem} {b : BitVec 64} {xs ys : List UInt8} (h : BytesAt d b xs)
    (h' : BytesAt d (off b xs.length) ys) : BytesAt d b (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hc : i < xs.length
  · rw [List.getElem_append_left hc]
    exact h i hc
  · rw [List.getElem_append_right (by omega)]
    have := h' (i - xs.length) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

theorem bytes_left {d : DataMem} {b : BitVec 64} {xs ys : List UInt8} (h : BytesAt d b (xs ++ ys)) : BytesAt d b xs :=
  fun i hi => by
    have := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this

theorem bytes_right {d : DataMem} {b : BitVec 64} {xs ys : List UInt8} (h : BytesAt d b (xs ++ ys)) :
    BytesAt d (off b xs.length) ys := fun i hi => by
  have := h (xs.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of a string are those that memory has. -/
theorem bytesOf_eq {d : DataMem} {b : BitVec 64} {xs : List UInt8} (h : BytesAt d b xs) {n : Nat}
    (hn : xs.length = n) : NativeRustcX64.bytesOf d b n = xs := by
  subst hn
  refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 => ?_
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

/-! ## The copies -/

/-- A copy: its point's buffer and its claim. -/
abbrev Copy : Type := BitVec 64 × StackPoint

/-- The block of a copy's point. -/
def ptBlk (q : Copy) : List (BitVec 64 × Nat) :=
  if q.2.lowPoint.length = 0 then [] else [(q.1, 24 * q.2.lowPoint.length)]

/-- The points' blocks. -/
def ptBlocks (qs : List Copy) : List (BitVec 64 × Nat) := qs.flatMap ptBlk

/-- The 56 bytes of a copied `StackClaim`: its capacity is its point's length. -/
def clBytes (q : Copy) : List UInt8 :=
  wordsLE [q.2.lowPoint.length, q.1.toNat, q.2.lowPoint.length, q.2.offset] ++ q.2.value.toBytes

theorem len_cl (q : Copy) : (clBytes q).length = 56 := by
  unfold clBytes
  rw [List.length_append, ProverAsm.Bus.X64.Balance.length_wordsLE, len_E]
  rfl

/-- The byte strings of the copies in the buffer at `C`. -/
def clTxt (C : BitVec 64) : List Copy → List (BitVec 64 × List UInt8)
  | [] => []
  | q :: qs => (off C (56 * qs.length), clBytes q) ::
      ((ptBlk q).map fun b => (b.1, q.2.lowPoint.flatMap E.toBytes)) ++ clTxt C qs

/-- The strings in the copies: a claim, or a point. -/
theorem mem_clTxt {C : BitVec 64} : ∀ {qs : List Copy} {t : BitVec 64 × List UInt8}, t ∈ clTxt C qs →
    (∃ j < qs.length, ∃ q, t = (off C (56 * j), clBytes q)) ∨
      ∃ q ∈ qs, q.2.lowPoint.length ≠ 0 ∧ t = (q.1, q.2.lowPoint.flatMap E.toBytes)
  | [], _, h => by cases h
  | q :: qs, t, h => by
    unfold clTxt at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨qs.length, Nat.lt_succ_self _, q, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        unfold ptBlk at hb
        split at hb
        · cases hb
        · rename_i h0
          rw [List.mem_singleton.mp hb]
          exact .inr ⟨q, List.mem_cons_self, h0, rfl⟩
    · rcases mem_clTxt h with ⟨j, hj, h⟩ | ⟨q', hq, h⟩
      · exact .inl ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · exact .inr ⟨q', List.mem_cons_of_mem _ hq, h⟩

theorem mem_ptBlocks {qs : List Copy} {q : Copy} (hq : q ∈ qs) (h0 : q.2.lowPoint.length ≠ 0) :
    (q.1, 24 * q.2.lowPoint.length) ∈ ptBlocks qs :=
  List.mem_flatMap.mpr ⟨q, hq, by unfold ptBlk; rw [ite_eq_right h0]; exact List.mem_singleton_self _⟩

/-! ## The configuration's ghosts -/

/-- The largest number of claims whose copies, with one more, have a size that `isize` holds. -/
def maxClaims : Nat := 164703072086692424

/-- The block of the copied claims. -/
def CB (a : PcsOpenArgs) (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 45, 56 * (a.rest.length + 1))

/-- The rates' and the folds' blocks. -/
def RB (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 40, 8 * (g 43).toNat)
def FB (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 41, 8 * (g 44).toNat)

/-- The levels' strings. -/
def cfgTxt (a : PcsOpenArgs) (g : Nat → BitVec 64) : List (BitVec 64 × List UInt8) :=
  [(g 40, wordsLE ((Whir.ladderShape a.μ a.ρ).map (·.2))), (g 41, wordsLE ((Whir.ladderShape a.μ a.ρ).map (·.1)))]

/-- The levels. -/
structure Lad [Kraken.Labels] (a : PcsOpenArgs) (g : Nat → BitVec 64) : Prop where
  cfg : Cfg a g
  ral : (g 40).toNat % 8 = 0
  fal : (g 41).toNat % 8 = 0
  len : g 42 = BitVec.ofNat 64 (Whir.ladderShape a.μ a.ρ).length
  rcap : 0 < (g 43).toNat ∧ (g 43).toNat ≤ 8 ∧ (Whir.ladderShape a.μ a.ρ).length ≤ (g 43).toNat
  fcap : g 44 = g 43

/-- The ghosts from the claims' buffer on. -/
structure Conf [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  lad : Lad a g
  cal : (g 45).toNat % 8 = 0
  n1 : g 46 = BitVec.ofNat 64 (a.rest.length + 1)
  few : a.rest.length ≤ maxClaims
  zcap : g 47 = BitVec.ofNat 64 (wordOf m0.dmem (off a.committed proverDataBytes) 8)
  zbuf : g 48 = a.zBuf
  zlen : g 49 = BitVec.ofNat 64 a.μ
  zoff : g 50 = 0

theorem Lad.congr [Kraken.Labels] {a : PcsOpenArgs} {g g' : Nat → BitVec 64} (h : Lad a g)
    (hg : ∀ j < 45, g' j = g j) : Lad a g' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hg _ (by decide : 21 < 45), hg _ (by decide : 22 < 45),
    hg _ (by decide : 23 < 45), hg _ (by decide : 24 < 45), hg _ (by decide : 40 < 45), hg _ (by decide : 41 < 45),
    hg _ (by decide : 42 < 45), hg _ (by decide : 43 < 45), hg _ (by decide : 44 < 45)] <;> assumption

theorem Conf.congr [Kraken.Labels] {a : PcsOpenArgs} {m0 : MachineData} {g g' : Nat → BitVec 64} (h : Conf a m0 g)
    (hg : ∀ j < 51, g' j = g j) : Conf a m0 g' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h0.congr fun j hj => hg j (by omega), ?_, ?_, h3, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg _ (by decide : 45 < 51), hg _ (by decide : 46 < 51), hg _ (by decide : 47 < 51),
      hg _ (by decide : 48 < 51), hg _ (by decide : 49 < 51), hg _ (by decide : 50 < 51)] <;> assumption

/-- The blocks that the call holds with the copies `qs`. -/
def Bl (a : PcsOpenArgs) (g : Nat → BitVec 64) (qs : List Copy) : List (BitVec 64 × Nat) :=
  ptBlocks qs ++ [CB a g, RB g, FB g]

/-- Their strings. -/
def Tx (a : PcsOpenArgs) (g : Nat → BitVec 64) (qs : List Copy) : List (BitVec 64 × List UInt8) :=
  clTxt (g 45) qs ++ cfgTxt a g

theorem Bl_congr {a : PcsOpenArgs} {g g' : Nat → BitVec 64} (hg : ∀ j < 51, g' j = g j) (qs : List Copy) :
    Bl a g' qs = Bl a g qs := by
  unfold Bl CB RB FB
  rw [hg 45 (by decide), hg 40 (by decide), hg 41 (by decide), hg 43 (by decide), hg 44 (by decide)]

theorem Tx_congr {a : PcsOpenArgs} {g g' : Nat → BitVec 64} (hg : ∀ j < 51, g' j = g j) (qs : List Copy) :
    Tx a g' qs = Tx a g qs := by
  unfold Tx cfgTxt
  rw [hg 45 (by decide), hg 40 (by decide), hg 41 (by decide)]

theorem mem_CB {a : PcsOpenArgs} {g : Nat → BitVec 64} {qs : List Copy} : CB a g ∈ Bl a g qs :=
  List.mem_append_right _ List.mem_cons_self

/-- **Each string of the copies lies in a block.** -/
theorem Tx_in [Kraken.Labels] {a : PcsOpenArgs} {g : Nat → BitVec 64} (hL : Lad a g) {qs : List Copy}
    (hN : qs.length ≤ a.rest.length + 1) : ∀ t ∈ Tx a g qs, ∃ x ∈ Bl a g qs, TxtIn t x := fun t ht => by
  have hr := hL.rcap
  rcases List.mem_append.mp ht with ht | ht
  · rcases mem_clTxt ht with ⟨j, hj, q, rfl⟩ | ⟨q, hq', h0', rfl⟩
    · exact ⟨_, mem_CB, 56 * j, rfl, by rw [len_cl]; show _ ≤ 56 * (a.rest.length + 1); omega⟩
    · exact ⟨_, List.mem_append_left _ (mem_ptBlocks hq' h0'),
        TxtIn.self (q.1, 24 * q.2.lowPoint.length) _ (Nat.le_of_eq (len_Es _))⟩
  · unfold cfgTxt at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨RB g, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), TxtIn.self (RB g) _ ?_⟩
      rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map]
      exact Nat.mul_le_mul_left _ hr.2.2
    · refine ⟨FB g, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        TxtIn.self (FB g) _ ?_⟩
      rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map]
      unfold FB
      rw [hL.fcap]
      exact Nat.mul_le_mul_left _ hr.2.2

/-- The ghosts below `n` that `σ` leaves. -/
theorem gOf_lt [Kraken.Labels] {n : Nat} {σ : List (Nat × Sym)} (hσ : σ.all (fun q => decide (n ≤ q.1)) = true)
    {env : Env} {j : Nat} (hj : j < n) : gOf σ env j = env.vars j := by
  have : sv σ j = .var j := by
    unfold sv
    have hn : σ.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := List.all_eq_true.mp hσ q hq
      simp only [decide_eq_true_eq] at this
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [hn]
    rfl
  unfold gOf
  rw [this]
  rfl

theorem gC_lt [Kraken.Labels] {n : Nat} {σ : List (Nat × Sym)} (hσ : σ.all (fun q => decide (n ≤ q.1)) = true)
    {res : List (Reg64 × Nat)} (hx : (exOf res []).all (fun j => decide (n ≤ j)) = true) {env : Env} {d : MachineData}
    {j : Nat} (hj : j < n) : gC σ res [] env d j = env.vars j := by
  refine (gC_gok σ res [] env d j ?_).trans (gOf_lt hσ hj)
  rw [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hm
  have := List.all_eq_true.mp hx j hm
  simp only [decide_eq_true_eq] at this
  omega

/-! ## A claim's slot -/

/-- The words of a slot in region `r`: the length twice, the buffer and the offset, and the value's three words from
region `s` at `o`. -/
def slotCk (r s o : Nat) (vl vp vo : Sym) (Sy : SState) : Bool :=
  foundAll r [vl, vp, vl, vo] Sy && found r 32 (.load s o 8) Sy && found r 40 (.load s (o + 8) 8) Sy &&
    found r 48 (.load s (o + 16) 8) Sy

theorem slot_bytes [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r s o : Nat}
    {b bs : BitVec 64} {ns : Nat} (hb : env.regions[r]? = some (b, 56)) (hs : env.regions[s]? = some (bs, ns))
    {vl vp vo : Sym} (hf : slotCk r s o vl vp vo Sy = true) {q : Copy}
    (hl : vl.eval env = BitVec.ofNat 64 q.2.lowPoint.length) (hl64 : q.2.lowPoint.length < 2 ^ 64)
    (hp : vp.eval env = q.1) (ho : vo.eval env = BitVec.ofNat 64 q.2.offset) (ho64 : q.2.offset < 2 ^ 64)
    (hv : BytesAt env.mem0 (off bs o) q.2.value.toBytes) : BytesAt d.dmem b (clBytes q) := by
  simp only [slotCk, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  refine bytes_append (us_bytes (us_at hm hb (by show 8 * 4 ≤ 56; decide) h1 ?_ ?_)) ?_
  · show [vl.eval env, vp.eval env, vl.eval env, vo.eval env] = [_, _, _, _]
    rw [hl, hp, ho, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hl64
    · exact BitVec.isLt _
    · exact hl64
    · exact ho64
  · have key : ∀ j < 3, found r (32 + 8 * j) (.load s (o + 8 * j) 8) Sy = true := fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact h2
      · exact h3
      · exact h4
    intro i hi
    have hi24 : i < 24 := hi
    rw [ProverAsm.Bus.X64.Balance.length_wordsLE]
    show d.dmem.get? (off b 32 + BitVec.ofNat 64 i) = _
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.withKnownMemory.mem r b 56 hb (32 + i) (by omega)]
    unfold memByte
    have h := beq_iff_eq.mp (List.all_eq_true.mp (key (i / 8) (by omega)) (i % 8) (List.mem_range.mpr (by omega)))
    rw [show 32 + 8 * (i / 8) + i % 8 = 32 + i by omega] at h
    rw [h]
    show some (byteOf (env.load s (o + 8 * (i / 8)) 8) (i % 8)) = _
    rw [byteOf_load (by omega) le_rfl, Env.base_eq hs, show o + 8 * (i / 8) + i % 8 = o + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    have := hv i hi
    rw [off] at this
    rw [this]
    rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)}

/-- **The heap at a leaf that writes one string** in the region `r`, which lies in a block: the others miss it. -/
theorem heap_slot (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    (hA : AtC a m0 k A P g st) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {r n : Nat} {b : BitVec 64}
    (hr : (A.regions g)[r]? = some (b, n))
    (hck : (writesWithin Sy [dF, (r, 0, n)] && cutOk A && limOk A [dF, (r, 0, n)]) = true) (hb : BornIn A g new)
    (hH : HeapAt rt S σ0 m0 old new txt st.data)
    (hoff : ∀ t ∈ txt, ∀ i < t.2.length, ¬InRange b n (t.1 + BitVec.ofNat 64 i)) {t : BitVec 64 × List UInt8}
    (hin : ∃ x ∈ new, TxtIn t x) (hby : BytesAt st1.data.dmem t.1 t.2) :
    HeapAt rt S σ0 m0 old new (t :: txt) st1.data := by
  simp only [Bool.and_eq_true] at hck
  refine heap_leaf hE hS ho hA hm hck.1.1 (rangeOk_of hA hck.1.2 hb hck.2) hH fun u hu => ?_
  rcases List.mem_cons.mp hu with rfl | hu
  · exact .inr ⟨hin, hby⟩
  refine .inl ⟨hu, fun i hi hl => ?_⟩
  obtain ⟨⟨τ, h⟩, -, -⟩ := hH
  obtain ⟨⟨x, hx, hux⟩, -⟩ := h.txt u hu
  obtain ⟨p, hp, b', n', hb', h1, h2⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine h.st_off (stOk hE ho) hx (hux.byte hi) ((range_ok (k := k) (d := st.data) (new := []) hE hS hA.fixed
      (lim := [dF]) (fun p hp => ?_) ⟨dF, List.mem_singleton_self _, b', n', hb', h1, h2⟩).elim id
        fun ⟨_, h, _⟩ => by cases h)
    rw [List.mem_singleton.mp hp]
    exact .inl ⟨rs_low (cutOk_spec hck.1.2).1 (by decide), by decide⟩
  · have hb'' : (A.regions g)[r]? = some (b', n') := hb'
    rw [hr, Option.some.injEq, Prod.mk.injEq] at hb''
    obtain ⟨rfl, rfl⟩ := hb''
    have hnw := hA.wf.noWrap r b n hr
    exact hoff u hu i hi ((inRange_iff hnw).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩)

/-- **The heap at a leaf that writes in the frame only.** -/
theorem frame_heap (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    (hA : AtC a m0 k A P g st) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {lim : List (Nat × Nat × Nat)}
    (hck : (writesWithin Sy lim && cutOk A && lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 344)) = true)
    (hH : HeapAt rt S σ0 m0 old new txt st.data) : HeapAt rt S σ0 m0 old new txt st1.data := by
  simp only [Bool.and_eq_true] at hck
  have hl : ∀ {nw : List (BitVec 64 × Nat)}, ∀ q ∈ lim, RangeOk A g nw q := fun q hq => by
    have h := List.all_eq_true.mp hck.2 q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact .inl ⟨by rw [h.1]; exact rs_low (cutOk_spec hck.1.2).1 (by decide), h.2⟩
  refine heap_leaf hE hS ho hA hm hck.1.1 hl hH fun t ht => .inl ⟨ht, fun j hj hq => ?_⟩
  obtain ⟨⟨τ, h⟩, -, -⟩ := hH
  obtain ⟨⟨x, hx, hux⟩, -⟩ := h.txt t ht
  exact h.st_off (stOk hE ho) hx (hux.byte hj) ((range_ok (new := []) hE hS hA.fixed hl hq).elim id
    fun ⟨_, h, _⟩ => by cases h)

omit [Host] in
/-- A string in a block apart from another. -/
theorem HeapAt.off_apart [Kraken.Labels] {d : MachineData} (hH : HeapAt rt S σ0 m0 old new txt d)
    {x y : BitVec 64 × Nat} (hx : x ∈ new) (hy : y ∈ new) (hxy : Apart x.1 x.2 y.1 y.2) {t : BitVec 64 × List UInt8} (ht
        : TxtIn t x) {i : Nat}
    (hi : i < t.2.length) : ¬InRange y.1 y.2 (t.1 + BitVec.ofNat 64 i) := fun h => by
  obtain ⟨⟨τ, hh⟩, -, -⟩ := hH
  exact not_both_of_apart hxy (hh.rtAt.2.1.2.2 _ (hh.mem_live hx)).2.1 (hh.rtAt.2.1.2.2 _ (hh.mem_live hy)).2.1
    (ht.byte hi) h

omit [Host] in
/-- Slot `i` of the copies' block, and the block. -/
theorem slot_in {C : BitVec 64} {N i : Nat} (hi : i < N) (hnw : NoWrap C (56 * N)) {q : BitVec 64}
    (h : InRange (off C (56 * i)) 56 q) : InRange C (56 * N) q ∧ C.toNat + 56 * i ≤ q.toNat ∧
      q.toNat < C.toNat + 56 * i + 56 := by
  unfold NoWrap at hnw
  have e : (off C (56 * i)).toNat = C.toNat + 56 * i := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at h
  exact ⟨(inRange_iff hnw).mpr (by omega), h⟩

omit [Host] in
/-- **The strings of the copies made so far miss slot `i`.** -/
theorem loop_off [Kraken.Labels] {d : MachineData} {pre : List (BitVec 64 × Nat)} {tx : List (BitVec 64 × List UInt8)}
    {qs : List Copy} (hL : Lad a g) (hH : HeapAt rt S σ0 m0 old (pre ++ Bl a g qs) tx d)
    (hN : qs.length < a.rest.length + 1) : ∀ t ∈ Tx a g qs, ∀ i < t.2.length,
      ¬InRange (off (g 45) (56 * qs.length)) 56 (t.1 + BitVec.ofNat 64 i) := by
  have hpw := hH.2.2
  have hCm : CB a g ∈ pre ++ Bl a g qs := List.mem_append_right _ mem_CB
  have hnw : NoWrap (g 45) (56 * (a.rest.length + 1)) := by
    obtain ⟨⟨τ, hh⟩, -, -⟩ := hH
    exact (hh.rtAt.2.1.2.2 _ (hh.mem_live hCm)).2.1
  have hpw2 := (List.pairwise_append.mp hpw).2.1
  unfold Bl at hpw2
  obtain ⟨-, hp3, hp4⟩ := List.pairwise_append.mp hpw2
  have hp5 := List.pairwise_cons.mp hp3
  have other : ∀ {x t}, x ∈ pre ++ Bl a g qs → Apart x.1 x.2 (CB a g).1 (CB a g).2 → TxtIn t x → ∀ i < t.2.length,
      ¬InRange (off (g 45) (56 * qs.length)) 56 (t.1 + BitVec.ofNat 64 i) := fun hx hap ht i hi h =>
    hH.off_apart hx hCm hap ht hi (slot_in hN hnw h).1
  have mem3 : ∀ {x}, x ∈ [CB a g, RB g, FB g] → x ∈ pre ++ Bl a g qs := fun h =>
    List.mem_append_right _ (List.mem_append_right _ h)
  intro t ht i hi h
  rcases List.mem_append.mp ht with ht | ht
  · rcases mem_clTxt ht with ⟨j, hj, q, rfl⟩ | ⟨q, hq, h0, rfl⟩
    · obtain ⟨-, h1, -⟩ := slot_in hN hnw h
      have hi' : i < 56 := by
        rw [len_cl] at hi
        exact hi
      unfold NoWrap at hnw
      rw [show (off (g 45) (56 * j), clBytes q).1 + BitVec.ofNat 64 i = g 45 + BitVec.ofNat 64 (56 * j + i) by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc], toNat_add_ofNat _ _ (by omega)] at h1
      omega
    · exact other (List.mem_append_right _ (List.mem_append_left _ (mem_ptBlocks hq h0)))
        (hp4 _ (mem_ptBlocks hq h0) _ List.mem_cons_self)
        (TxtIn.self (q.1, 24 * q.2.lowPoint.length) _ (Nat.le_of_eq (len_Es _))) i hi h
  · unfold cfgTxt at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have hr := hL.rcap
    have hf := hL.fcap
    rcases ht with rfl | rfl
    · refine other (mem3 (List.mem_cons_of_mem _ List.mem_cons_self)) (flip (hp5.1 _ List.mem_cons_self))
        (TxtIn.self (RB g) _ ?_) i hi h
      rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map]
      exact Nat.mul_le_mul_left _ hr.2.2
    · refine other (mem3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (flip (hp5.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))) (TxtIn.self (FB g) _ ?_) i hi h
      rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map]
      unfold FB
      rw [hf]
      exact Nat.mul_le_mul_left _ hr.2.2

/-! ## The caller's memory -/

omit [Host] in
/-- **The caller's regions that the code reads** are as at the entry. -/
theorem mine_same [Kraken.Labels] (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    {d : MachineData} (hH : HeapAt rt S σ0 m0 old new txt d) {r : BitVec 64 × Nat}
    (hr : r ∈ [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)])
    {i : Nat} (hi : i < r.2) : d.dmem.get? (off r.1 i) = m0.dmem.get? (off r.1 i) := by
  obtain ⟨⟨τ, h⟩, -, -⟩ := hH
  refine h.mem (mine_base hE hS ho ⟨r, ?_, inRange_lt hi⟩) fun hq => ?_
  · unfold mineRs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl <;> simp
  · have hst := stk hE
    refine not_both_of_apart (read_facts hE hr).1.2 (read_facts hE hr).1.1 (?_ : NoWrap _ _) (inRange_lt hi) hq
    unfold NoWrap
    rw [rsp_sub hE le_rfl]
    omega

omit [Host] in
/-- A `usize` in such a region. -/
theorem mine_usize [Kraken.Labels] (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    {d : MachineData} (hH : HeapAt rt S σ0 m0 old new txt d) {r : BitVec 64 × Nat}
    (hr : r ∈ [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)])
    {o v : Nat} (hi : o + 8 ≤ r.2) (h : UsizeAt m0.dmem (off r.1 o) v) : UsizeAt d.dmem (off r.1 o) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq h fun t ht => by
    have := mine_same hE hS ho hH hr (i := o + t) (by omega)
    rwa [← off_off] at this

omit [Host] in
/-- Claim `i` of the caller. -/
theorem src_claim [Kraken.Labels] (hE : Entry rt S σ0 a m0) {i : Nat} (hi : i < a.rest.length) :
    ∃ p, a.claimPtrs[i]? = some p ∧
      StackClaimAt m0.dmem (off a.claims (56 * i)) p (pointOf a.μ a.rest[i]) := by
  obtain ⟨-, hl, h⟩ := hE.cls
  rw [List.length_map] at hl
  have hi' : i < a.claimPtrs.length := by omega
  refine ⟨a.claimPtrs[i], List.getElem?_eq_getElem hi', ?_⟩
  have := h i (by simpa using hi) hi'
  simpa only [List.getElem_map] using this

omit [Host] in
/-- The caller's claims end below `2 ^ 64`. -/
theorem claims_noWrap [Kraken.Labels] (hE : Entry rt S σ0 a m0) : a.claims.toNat + 56 * a.rest.length ≤ 2 ^ 64 := by
  have := hE.cls.1
  rwa [List.length_map] at this

omit [Host] in
/-- What `memcpy` asks of a range of a region of the caller's, or of the old point's block. -/
theorem src_ok [Kraken.Labels] (hE : Entry rt S σ0 a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ a.regions ∨ r = a.oodBlock m0.dmem) {n : Nat} (hn : n ≤ r.2) (hm : Mapped m0.dmem r.1 n) :
    ∀ i < n, ¬HeapBase σ0 m0 [] (r.1 + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (r.1 + BitVec.ofNat 64 i) := by
  have h := hE.regs.1 r (by
    rcases hr with hr | rfl
    · simp [hr]
    · simp)
  have hst := stk hE
  refine fun i hi => ⟨?_, fun hq => ?_⟩
  · rintro (h1 | h1 | ⟨b, hb, -⟩)
    · exact h.2.1 i (by omega) h1
    · exact not_none_of_some (hm i hi) h1
    · cases hb
  · refine not_both_of_apart h.1.2 h.1.1 (?_ : NoWrap _ _) (inRange_lt (by omega)) hq
    unfold NoWrap
    rw [rsp_sub hE le_rfl]
    omega

omit [Host] in
/-- The point of claim `i` is a region of the caller's. -/
theorem point_region {i : Nat} (hi : i < a.rest.length) {p : BitVec 64} (hp : a.claimPtrs[i]? = some p) :
    (p, 24 * (pointOf a.μ a.rest[i]).lowPoint.length) ∈ a.regions := by
  unfold PcsOpenArgs.regions
  refine List.mem_append_right _ (List.mem_map.mpr ⟨(p, a.rest[i]), ?_, rfl⟩)
  refine List.mem_of_getElem? (i := i) ?_
  rw [List.getElem?_zip_eq_some]
  exact ⟨hp, List.getElem?_eq_getElem hi⟩

omit [Host] in
theorem es_mapped {d : DataMem} {p : BitVec 64} {xs : List E} (h : EsAt d p xs) : Mapped d p (24 * xs.length) :=
  fun i hi => by
    rw [h.2 i (by rw [len_Es]; exact hi)]
    rfl

end

end

end ProverAsm.Whir.X64.PcsOpen
