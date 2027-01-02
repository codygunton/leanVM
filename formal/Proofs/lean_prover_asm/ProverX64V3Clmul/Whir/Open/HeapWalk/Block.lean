module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps

/-!
# The walk of a function that allocates: a list of numbers in one of its blocks

The function holds the block of `8 * N` bytes at `p`, the numbers `F` in it.

- `Has.keep`: a step that writes none of the block. `noW`, `offW`: a range of another block's region is none of it.
- `Has.push`: a step that writes the next number. `readN`: a number that a leaf read.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt byteOf

public section

section
variable [Kraken.Labels] {x : Fx} {new kp : List (BitVec 64 × Nat)} {d d' : MachineData} {p : BitVec 64} {N n : Nat} {F : Nat → Nat} {W : BitVec 64 → Prop}

omit [Kraken.Labels] in
/-- **The numbers after a step that writes none of their block.** -/
theorem _root_.ProverX64V3Clmul.Whir.Open.Has.keep (h : Has n F p d) (hs : Same x new d.dmem d'.dmem W) (hc : (p, 8 * N) ∈ new) (hn : n ≤ N) (hW : ∀ q, InRange p (8 * N) q → ¬ W q) : Has n F p d' :=
  h.same fun i hi ↦ hs _ (.inr (.inr ⟨_, hc, inRange_lt (a := p) (by show i < 8 * N; omega)⟩)) (hW _ (inRange_lt (by omega)))

omit [Kraken.Labels] in
theorem add16 (b : BitVec 64) : b + BitVec.ofNat 64 8 + 8#64 = b + BitVec.ofNat 64 16 := shift_add b 8 8

omit [Kraken.Labels] in
/-- A number moved. -/
theorem word_moved {d d' : DataMem} {a b : BitVec 64} (h : ∀ i < 8, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordOf d' b 8 = wordOf d a 8 := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

omit [Kraken.Labels] in
/-- A word in memory, as a load reads it. -/
theorem word_at {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) : word d a = v := ProverAsm.Commit.X64.word_of_bytes fun _ hi ↦ ChunkWalk.byte_of_word h rfl hi

omit [Kraken.Labels] in
/-- No range is written. -/
theorem noW {env : Env} {q : BitVec 64} : ¬ InLim env [] q := fun ⟨_, h, _⟩ ↦ by cases h

/-- Two blocks have no byte in common. -/
theorem Hp.off (h : Hp x new d) {c c' : BitVec 64 × Nat} (hc : c ∈ new) (hc' : c' ∈ new) (hne : c ≠ c') {q : BitVec 64} (hq : InRange c.1 c.2 q) : ¬ InRange c'.1 c'.2 q := fun hq' ↦ by
  obtain ⟨⟨σ, hh⟩, -⟩ := h
  exact live_not_both hh.rtAt.2.1 (hh.mem_live hc) (hh.mem_live hc') hne hq hq'

/-- A range of a region that is a part of another block. -/
theorem offW (h : Hp x new d) {c c' : BitVec 64 × Nat} (hc : c ∈ new) (hc' : c' ∈ new) (hne : c ≠ c') {env : Env} {r lo hi sz : Nat} {b : BitVec 64} (hr : env.regions[r]? = some (b, sz))
    (hp : Part c' b sz) (hsz : hi ≤ sz) : ∀ q, InRange c.1 c.2 q → ¬ InLim env [(r, lo, hi)] q := fun q hq hl ↦ by
  obtain ⟨i, -, h2, rfl⟩ := inLim_win hl hr (hp.noWrap (h.noWrap hc')) hsz
  exact h.off hc hc' hne hq (hp.in_ (by omega))

/-- A range of a region that the caller gave. -/
theorem offWr (hx : Ok x) (h : Hp x new d) {c : BitVec 64 × Nat} (hc : c ∈ new) {env : Env} {r lo hi sz : Nat} {b : BitVec 64} (hr : env.regions[r]? = some (b, sz))
    (hp : In x.Wr b sz) (hsz : hi ≤ sz) : ∀ q, InRange c.1 c.2 q → ¬ InLim env [(r, lo, hi)] q := fun q hq hl ↦ by
  obtain ⟨i, -, h2, rfl⟩ := inLim_win hl hr hp.1 hsz
  exact (hx.base_off (h.byte hc hq).2).1 (.inr (hp.2.2 i (by omega)))

end

section
variable [Host] {x : Fx} {k : Nat} {A : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
  {p : BitVec 64} {N n : Nat} {F : Nat → Nat}

omit [Host] in
theorem _root_.ProverX64V3Clmul.Whir.Open.Has.lt {d : MachineData} (h : Has n F p d) {i : Nat} (hi : i < n) : F i < 2 ^ 64 := by rw [← h i hi]; exact word_lt _ _

/-- **A number that a leaf read.** -/
theorem readN {r sz i : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 p i) (h : Has n F p st.data) (hin : i < n) :
    (Sym.load r 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (F i) := by
  rw [← h i hin]
  refine (load_reg hb).trans ?_
  rw [hj, BitVec.add_zero]

/-- **The next number is written.** -/
theorem _root_.ProverX64V3Clmul.Whir.Open.Has.push (h : Has n F p st.data) (hp : Hp x new st.data) (hc : (p, 8 * N) ∈ new) (hn : n < N) (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat} {b : BitVec 64}
    (hb : (A.regions g)[r]? = some (b, 8)) (hj : b = at8 p n) (hs : Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(r, 0, 8)])) {u : Sym}
    (hf : ∀ i < 8, findWrite r (0 + i) S.mem = some (u, i)) (hu : u.eval (A.envAt k g st.data) = BitVec.ofNat 64 (F n)) (hy : F n < 2 ^ 64) : Has (n + 1) F p st'.data := by
  have hw := hp.noWrap hc
  have hsz := (hp.size hc).2.2.2
  simp only at hsz
  refine Has.upd (w := n) (k := 1) (W := InLim (A.envAt k g st.data) [(r, 0, 8)]) (by unfold NoWrap at hw ⊢; simp only at hw; omega) (by omega)
    (fun i hi hW ↦ hs _ (.inr (.inr ⟨_, hc, inRange_lt (a := p) (by show i < 8 * N; omega)⟩)) hW) (fun q hq ↦ ?_) (fun j hj hn ↦ h j (by omega)) fun j hj' ↦ ?_
  · obtain ⟨i, -, h2, rfl⟩ := inLim_win hq hb (by unfold NoWrap; rw [hj, toNat_add_ofNat _ _ (by omega)]; omega) (Nat.le_refl _)
    exact ⟨i, by omega, by rw [hj, shift_add]⟩
  · obtain rfl : j = 0 := by omega
    have := (HAt.wroteW hm hb (by decide) hf).2
    rwa [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, hj, BitVec.add_zero] at this

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
