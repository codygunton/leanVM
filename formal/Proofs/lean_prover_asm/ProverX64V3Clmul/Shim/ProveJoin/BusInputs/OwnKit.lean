import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Freed
import ProverAsm.Heavy

/-!
# The owners of a side: one block

For each of the 167 sources the code writes the owner of the block, 24 bytes. `own_push`: a turn of the loop of the push side; `own_side`: of the other two.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape Buf)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- The first columns of the tables. -/
def bases : List Nat := [6, 21, 36, 44, 59, 73]
def basesB : List UInt8 := bases.flatMap fun b ↦ [b.toUInt8, 0, 0, 0, 0, 0, 0, 0]

theorem bases_word : ∀ t < 6, bases.getD t 0 < 256 ^ 8 ∧ ∀ i < 8, basesB[8 * t + i]? = some (UInt8.ofNat (bases.getD t 0 / 256 ^ i)) := by decide +kernel

theorem srcAll_small : ∀ j < 167, srcAll.getD j 0 < 8 := by decide

/-- **The owner of a block with the source `v`** at `a`: none for the framework's sources `0` and `1`, table `v - 2` and its first column for the others. -/
def OwnAt (d : DataMem) (a : BitVec 64) (v : Nat) : Prop := WordAt d a 8 (if v < 2 then 0 else 1) ∧ (2 ≤ v → WordAt d (a + BitVec.ofNat 64 8) 8 (v - 2) ∧ WordAt d (a + BitVec.ofNat 64 16) 8 (bases.getD (v - 2) 0))

/-- The first `n` owners in the buffer `q`, for the sources from `o` on. -/
def OwnL (d : DataMem) (q : BitVec 64) (o n : Nat) : Prop := ∀ j < n, OwnAt d (q + BitVec.ofNat 64 (24 * j)) (srcAll.getD (o + j) 0)

theorem OwnAt.keep {d d' : DataMem} {a : BitVec 64} {v : Nat} (h : OwnAt d a v) (hs : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : OwnAt d' a v := by
  refine ⟨word_move h.1 fun i hi ↦ hs i (by omega), fun hv ↦ ⟨word_move (h.2 hv).1 fun i hi ↦ ?_, word_move (h.2 hv).2 fun i hi ↦ ?_⟩⟩ <;> rw [BitVec.add_assoc, ← BitVec.ofNat_add] <;> exact hs _ (by omega)

theorem OwnL.keep {d d' : DataMem} {q : BitVec 64} {o n z : Nat} (h : OwnL d q o n) (hz : 24 * n ≤ z) (hs : ∀ p, InRange q z p → d'.get? p = d.get? p) : OwnL d' q o n := fun j hj ↦
  (h j hj).keep fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (inRange_lt' (by omega))

/-- A word of a constant's bytes. -/
theorem table_word {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o v : Nat} (hv : v < 256 ^ 8) (hb : ∀ i < 8, bs[o + i]? = some (UInt8.ofNat (v / 256 ^ i))) : WordAt d (a + BitVec.ofNat 64 o) 8 v := by
  refine ProverAsm.Runtime.wordAt_of_digits hv fun i hi ↦ ?_
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (hb i hi)
  have := h (o + i) hlt
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, he] at this
  exact this

/-- What a walk writes for the source `v`. -/
theorem own_words [Host] {m0 : MachineData} {d : DataMem} {E : Env} {v : Nat} {a : BitVec 64} (hv : v < 8) (hb : E.base 1 = a) (h : AllOf (fun w ↦ WordAt d (place m0 E w) 8 (w.v.eval E).toNat) (ownW v)) : OwnAt d a v := by
  have e0 : ∀ x, WordAt d (E.base 1 + BitVec.ofNat 64 0) 8 x → WordAt d a 8 x := fun x h ↦ by rw [hb] at h; exact word_zero.mp h
  have hb6 : ∀ t < 6, [6, 21, 36, 44, 59, 73].getD t 0 < 2 ^ 64 := by decide
  by_cases h2 : v < 2
  · rw [show ownW v = [⟨1, 0, 8, BusInputs.L 0⟩] from ite_eq_left h2] at h
    exact ⟨by rw [ite_eq_left h2]; exact e0 _ h.1, fun h ↦ absurd h (by omega)⟩
  · rw [show ownW v = [⟨1, 0, 8, BusInputs.L 1⟩, ⟨1, 8, 8, BusInputs.L (v - 2)⟩, ⟨1, 16, 8, BusInputs.L ([6, 21, 36, 44, 59, 73].getD (v - 2) 0)⟩] from ite_eq_right h2] at h
    obtain ⟨h0, h1, h2', -⟩ := h
    refine ⟨by rw [ite_eq_right h2]; exact e0 _ h0, fun _ ↦ ⟨?_, ?_⟩⟩ <;> rw [← hb]
    · exact word_lit (by omega) h1
    · exact word_lit (hb6 _ (by omega)) h2'

section
variable [Host] {dx : DataMem} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A read-only byte is in no held block.** -/
theorem ro_own {f : Nat} {ts : List (BitVec 64 × Nat)} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 ts) {q : BitVec 64} (hq : InRegions ts q) {b : BitVec 64 × Nat} (hb : b ∈ own) : ¬ InRange b.1 b.2 q := fun hx ↦ by
  obtain ⟨h1, h2, -, -⟩ := Ro.free q hq
  obtain ⟨r, hr, hin⟩ := hq
  have hm := mapped_in (Ro.map r hr) hin
  rcases h.own_src hb hx with (hx | hx | ⟨_, hi, hx⟩) | ⟨c, hc, hx⟩
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some hm hx
  · exact h2 (let ⟨c, hc, hx⟩ := line_region hi hx; ⟨c, List.mem_append_left _ hc, hx⟩)
  · exact h2 ⟨c, List.mem_append_right _ (List.mem_append_right _ hc), hx⟩

/-- A read-only region is a region of a template, apart from a part of a held block. -/
theorem ro_seen {f : Nat} {ts : List (BitVec 64 × Nat)} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 ts) {r : BitVec 64 × Nat} (hr : r ∈ ts) (h0 : 0 < r.2) :
    Seen S m0 st.data.dmem r ∧ ∀ c : BitVec 64 × Nat, ∀ b ∈ own, Seen S m0 st.data.dmem c → (∀ q, InRange c.1 c.2 q → InRange b.1 b.2 q) → Apart c.1 c.2 r.1 r.2 :=
  ⟨⟨h0, (Ro.off r hr).1, fun _ hi ↦ (Ro.now H h ⟨r, hr, inRange_lt' hi⟩).2.1, fun _ hq ↦ (Ro.now H h ⟨r, hr, hq⟩).2.2.2.2.2⟩,
    fun _ _ hb hc hs ↦ ProverAsm.Runtime.Fragment.apart_of_disjoint hc.pos h0 hc.noWrap (Ro.off r hr).1 fun q h1 h2 ↦ ro_own H h Ro ⟨r, hr, h2⟩ hb (hs q h1)⟩

omit H in
/-- Parts of two held blocks are apart. -/
theorem parts_apart {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {b b' r r' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hne : b ≠ b') (s : Seen S m0 st.data.dmem r) (s' : Seen S m0 st.data.dmem r')
    (i : ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q) (i' : ∀ q, InRange r'.1 r'.2 q → InRange b'.1 b'.2 q) : Apart r.1 r.2 r'.1 r'.2 :=
  ProverAsm.Runtime.Fragment.apart_of_disjoint s.pos s'.pos s.noWrap s'.noWrap fun q h1 h2 ↦ hne (own_eq h hb hb' (i q h1) (i' q h2))

/-- **The regions of a turn**: the owner `j` in the block `q` of `z` bytes, the source `i` in the block `bp`, and the first columns. -/
theorem own_regions {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) {q bp : BitVec 64} {z i j : Nat} (hq : (q, z) ∈ own) (hb : (bp, 2672) ∈ own) (hne : (q, z) ≠ (bp, 2672)) (hj : 24 * j + 24 ≤ z) (hi : i < 167) :
    (∀ r ∈ [(q + BitVec.ofNat 64 (24 * j), 24), (bp + BitVec.ofNat 64 (16 * i), 16), (addrOf basesL, 48)], Seen S m0 st.data.dmem r) ∧
      [(q + BitVec.ofNat 64 (24 * j), 24), (bp + BitVec.ofNat 64 (16 * i), 16), (addrOf basesL, 48)].Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧ ∀ p, InRange (q + BitVec.ofNat 64 (24 * j)) 24 p → InRange q z p := by
  have s1 := mid_seen H h (u := 24 * j) (n := 24) hq hj (by omega)
  have s2 := mid_seen H h (u := 16 * i) (n := 16) hb (by omega) (by omega)
  obtain ⟨s3, a3⟩ := ro_seen H h Ro (List.mem_singleton_self _) (show 0 < 48 by decide)
  have i1 := (inRange_part (own_live h hq).2.1 (show 24 * j + 24 ≤ _ from hj) (by omega)).2
  have i2 := (inRange_part (own_live h hb).2.1 (show 16 * i + 16 ≤ _ by simp only; omega) (by omega)).2
  refine ⟨fun r hr ↦ ?_, ?_, i1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact s1
    · exact s2
    · exact s3
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact parts_apart h hq hb hne s1 s2 i1 i2
      · exact a3 _ _ hq s1 i1
    · rw [List.mem_singleton.mp hr]
      exact a3 _ _ hb s2 i2

/-- The words of the first columns now. -/
theorem base_words {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) : ∀ t < 6, WordAt st.data.dmem (addrOf basesL + BitVec.ofNat 64 (8 * t)) 8 (BitVec.ofNat 64 (bases.getD t 0)).toNat := fun t ht ↦
  word_ofNat (Ro.word H h (List.mem_singleton_self _) (by simp only; omega) (table_word hB (bases_word t ht).1 (bases_word t ht).2))

/-- **The owners while they are written**: `n` of them in the buffer `q` of `z` bytes, from the source `o` on. -/
structure Ows (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (dx : DataMem) (Xs : List (BitVec 64 × Nat)) (bp q : BitVec 64) (o z n f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (st : MachineState) : Prop where
  now : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f ((q, z) :: (bp, 2672) :: Xs) σ' own st
  all : PList st.data.dmem (allV bp) 167 srcAll
  mine : OwnL st.data.dmem q o n
  ws : Ws m0 st.data.dmem ws
  same : ∀ b ∈ Xs, ∀ p, InRange b.1 b.2 p → st.data.dmem.get? p = dx.get? p

local notation "Ow" => Ows rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

/-- A turn's writes. -/
theorem Ows.step {bp q : BitVec 64} {o z n : Nat} (h : Ow dx Xs bp q o z n 2936 σ' own ws st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st') (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st'.data)
    (hr : rs[0]? = some (q + BitVec.ofNat 64 (24 * n), 24)) (hb : E.base 1 = q + BitVec.ofNat 64 (24 * n)) (hn : 24 * n + 24 ≤ z) (ho : o + n < 167) (hl : e.lim = [(1, 0, 24)]) (hw : AllOf (fun w ↦ WordAt st'.data.dmem (place m0 E w) 8 (w.v.eval E).toNat) (ownW (srcAll.getD (o + n) 0)))
    (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true) : Ow dx Xs bp q o z (n + 1) f σ' own ws st' := by
  have hne : (bp, 2672) ≠ (q, z) := fun e ↦ (List.nodup_cons.mp h.now.nd).1 (by rw [← e]; simp)
  obtain ⟨N1, o1, o2⟩ := h.now.write H (b := (q, z)) (a := q + BitVec.ofNat 64 (24 * n)) (z := 24) (lo := 0) (hi := 24) (u := 24 * n) G hk (by simp) hr rfl hn (by rw [hl]; rfl) (by rw [hl]; rfl)
  refine ⟨N1, h.all.keep fun b hb' ↦ ?_, fun j hj ↦ ?_, h.ws.keep (L := []) (G.frame.mono (by rw [hl]; rfl)) hc, fun b hb' p hp ↦ (o1 b (by simp [hb']) (fun e ↦ (List.nodup_cons.mp h.now.nd).1 (by rw [← e]; simp [hb'])) p hp).trans (h.same b hb' p hp)⟩
  · rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb'
    rw [List.mem_singleton.mp hb']
    exact o1 _ (by simp) hne
  · by_cases hx : j < n
    · exact (h.mine j hx).keep fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact o2 (24 * j + i) (by simp only; omega) (.inl (by omega))
    · obtain rfl : j = n := by omega
      exact own_words (srcAll_small _ ho) hb hw

/-- **The code at the owner `j`** of the push side. -/
structure AtPush (dx : DataMem) (Xs : List (BitVec 64 × Nat)) (bp q : BitVec 64) (σ' : RtState) (own : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (j : Nat) (st : MachineState) : Prop where
  ow : Ow dx Xs bp q 0 1416 j 2936 σ' own ws st
  rax : reg st.data .rax = q
  rcx : reg st.data .rcx = q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  r9 : reg st.data .r9 = 59#64
  r10 : reg st.data .r10 = 8#64
  r12 : reg st.data .r12 = 167#64
  r13 : reg st.data .r13 = bp + BitVec.ofNat 64 2672
  r14 : reg st.data .r14 = bp + BitVec.ofNat 64 (16 * j)
  r15 : reg st.data .r15 = 59#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2672 - 16 * j)

/-- The number of a side's blocks, the first of its sources, and the places of its loop. -/
abbrev sideN (s : Nat) : Nat := if s = 1 then 59 else 49
abbrev sideO (s : Nat) : Nat := if s = 1 then 59 else 118
abbrev sideI (s : Nat) : Nat := if s = 1 then 4465 else 4534
abbrev sideE (s : Nat) : Nat := if s = 1 then 4482 else 4547

/-- **The code at the owner `j`** of the pull side (`s` is 1) or of the count side. -/
structure AtSide (s : Nat) (dx : DataMem) (Xs : List (BitVec 64 × Nat)) (bp q : BitVec 64) (σ' : RtState) (own : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (j : Nat) (st : MachineState) : Prop where
  ow : Ow dx Xs bp q (sideO s) (24 * sideN s) j 2936 σ' own ws st
  rax : reg st.data .rax = q
  rdx : reg st.data .rdx = q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = 59#64
  r12 : reg st.data .r12 = 49#64
  r13 : reg st.data .r13 = bp + BitVec.ofNat 64 2672
  r14 : reg st.data .r14 = bp + BitVec.ofNat 64 (16 * (sideO s + j))
  r15 : reg st.data .r15 = BitVec.ofNat 64 (sideN s)

end

#guard_axioms Ows.step

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
