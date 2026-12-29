module

public import ProverAsm.Whir.X64.EvalSk.Facts
public import ProverAsm.Whir.X64.EvalSk.Words

/-!
# `eval_sk_at_vks`: the facts at the cuts

`One`: the machine with `sks_vks`' block, `8 N + 8` bytes; `Two`: with the layer's too, `8 N` bytes, apart from it.
The edges' shared side conditions: a frame write (`wr_frame`, `cov_frame`), a write in a block (`wr_blk`), the regions
of a cut in the blocks (`fresh_blk`), a call's RSP (`call_rsp`).
-/

namespace ProverAsm.Whir.X64.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Whir.X64.HeapFn

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N : Nat)

/-- `sks_vks`' block. -/
def Blk1 (σ : RtState) (d : MachineData) (p : BitVec 64) : Prop :=
  NewBlk σ0 m0 σ d p (8 * N + 8) ∧ p ≠ 0 ∧ p.toNat % 8 = 0

/-- The machine with `sks_vks`' block, the only new live one. -/
def One (σ : RtState) (p : BitVec 64) (d : MachineData) : Prop :=
  Run rt σ0 m0 σ d ∧ Blk1 σ0 m0 N σ d p ∧ σ.live = (p, 8 * N + 8) :: σ0.live

/-- The machine with both blocks. -/
def Two (σ : RtState) (p q : BitVec 64) (d : MachineData) : Prop :=
  Run rt σ0 m0 σ d ∧ Blk1 σ0 m0 N σ d p ∧ NewBlk σ0 m0 σ d q (8 * N) ∧ q ≠ 0 ∧ Apart p (8 * N + 8) q (8 * N) ∧
    σ.live = (q, 8 * N) :: (p, 8 * N + 8) :: σ0.live

/-- After the first `malloc`. -/
def PA1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ, Run rt σ0 m0 σ d ∧ (g 30 = 0 ∨ One rt σ0 m0 N σ (g 30) d)

/-- `log_n = 0`. -/
def PB1 (g : Nat → BitVec 64) (d : MachineData) : Prop := N = 0 ∧ ∃ σ, One rt σ0 m0 N σ (g 30) d

/-- Before `memset`. -/
def PB2 (g : Nat → BitVec 64) (d : MachineData) : Prop := N ≠ 0 ∧ ∃ σ, One rt σ0 m0 N σ (g 30) d

/-- After `memset`: `sks_vks` is zero but for its last word. -/
def PA2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  N ≠ 0 ∧ g 31 = g 30 + BitVec.ofNat 64 (8 * N) ∧ (∃ σ, One rt σ0 m0 N σ (g 30) d) ∧
    ∀ i < 8 * N, d.dmem.get? (g 30 + BitVec.ofNat 64 i) = some 0

/-- After the second `malloc`: `sks_vks` is as the model's first. -/
def PA3 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  N ≠ 0 ∧ Arr d.dmem (g 30) (N + 1) (bitsOf (init N).1) ∧
    (g 32 = 0 ∨ ∃ σ, Two rt σ0 m0 N σ (g 30) (g 32) d)

/-- Along the fill: `sks_vks`, and the layer's first `k` words. -/
def Fill (g : Nat → BitVec 64) (d : MachineData) (k : Nat) : Prop :=
  N ≠ 0 ∧ Arr d.dmem (g 30) (N + 1) (bitsOf (init N).1) ∧ (∃ σ, Two rt σ0 m0 N σ (g 30) (g 32) d) ∧
    (g 33).toNat = k ∧ k < N ∧ Arr d.dmem (g 32) k (bitsOf (init N).2)

/-- The fill by sixteens. -/
def PV16 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k, Fill rt σ0 m0 N g d k ∧ (g 34).toNat = (N - 1) / 16 * 16 ∧ (g 43).toNat = (N - 1) / 16 * 16 + 1 ∧
    k % 16 = 0 ∧ k + 16 ≤ (N - 1) / 16 * 16 ∧ g 35 = g 32 + BitVec.ofNat 64 (8 * k) ∧
    ∀ j < 4, (g (44 + j)).toNat = k + 1 + j

/-- Before the fill by fours. -/
def PE4 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k, Fill rt σ0 m0 N g d k ∧ (g 43).toNat = k + 1 ∧ k % 4 = 0 ∧ k + 4 ≤ N - 1

/-- The fill by fours. -/
def PV4 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k, Fill rt σ0 m0 N g d k ∧ (g 34).toNat = (N - 1) / 4 * 4 ∧ (g 43).toNat = (N - 1) / 4 * 4 + 1 ∧
    k % 4 = 0 ∧ k + 4 ≤ (N - 1) / 4 * 4 ∧ g 35 = g 32 + BitVec.ofNat 64 (8 * k) ∧
    ∀ j < 4, (g (44 + j)).toNat = k + 1 + j

/-- The fill one by one. -/
def PF1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k, Fill rt σ0 m0 N g d k ∧ (g 43).toNat = k + 1 ∧ k + 1 < N ∧ g 35 = g 32 + BitVec.ofNat 64 (8 * k)

/-- The layer's last word. -/
def PLw (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Fill rt σ0 m0 N g d (N - 1) ∧ g 35 = g 32 + BitVec.ofNat 64 (8 * (N - 1))

/-- **Along the passes**: both arrays hold the model's state `st`, whose run from pass `i` on is the result. -/
def Loop (g : Nat → BitVec 64) (d : MachineData) (st : Array K × Array K) : Prop :=
  N ≠ 0 ∧ (g 33).toNat = N - 1 ∧ (g 48).toNat = N ∧ (∃ σ, Two rt σ0 m0 N σ (g 30) (g 32) d) ∧
    st.1.size = N + 1 ∧ st.2.size = N ∧ Arr d.dmem (g 30) (N + 1) (bitsOf st.1) ∧ Arr d.dmem (g 32) N (bitsOf st.2)

/-- A pass's head. -/
def PPh (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i st, i < N ∧ Loop rt σ0 m0 N g d st ∧ runFrom N i st = runFrom N 0 (init N) ∧ (g 36).toNat = i ∧
    (g 37).toNat = N - i ∧ g 38 = g 30 + BitVec.ofNat 64 (8 * i)

/-- A pass's end. -/
def PPe (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i st, i < N ∧ Loop rt σ0 m0 N g d st ∧ runFrom N (i + 1) st = runFrom N 0 (init N) ∧ (g 36).toNat = i + 1 ∧
    (g 37).toNat = N - i

/-- A pass's step `j + 1`. -/
def PPs (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j st, i < N ∧ j + 1 < N - i ∧ Loop rt σ0 m0 N g d st ∧
    runFrom N (i + 1) (skPass i (N - i) (j + 1) st) = runFrom N 0 (init N) ∧ (g 36).toNat = i + 1 ∧
    (g 37).toNat = N - i ∧ (g 40).toNat = N - i - 1 ∧ (g 39).toNat = j ∧ g 41 = bitsOf st.1 i ∧
    g 42 = g 32 + BitVec.ofNat 64 (8 * j)

end

end

public section

/-! ## The blocks -/

section
variable [Kraken.Labels] {rt : Runtime} {S N : Nat} {σ0 σ : RtState} {m0 : MachineData} {p q : BitVec 64}
  {d d' : MachineData}

/-- A block's state across writes in it and elsewhere that keep data memory. -/
theorem One.step (h : One rt σ0 m0 N σ p d) (hr : Run rt σ0 m0 σ d') (hk : Kept d.dmem d'.dmem) :
    One rt σ0 m0 N σ p d' :=
  ⟨hr, ⟨h.2.1.1.kept hk, h.2.1.2⟩, h.2.2⟩

theorem Two.step (h : Two rt σ0 m0 N σ p q d) (hr : Run rt σ0 m0 σ d') (hk : Kept d.dmem d'.dmem) :
    Two rt σ0 m0 N σ p q d' :=
  ⟨hr, ⟨h.2.1.1.kept hk, h.2.1.2⟩, h.2.2.1.kept hk, h.2.2.2⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S N : Nat} {σ0 σ : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-- `log_n` as the code holds it. -/
theorem n_ghost (hpre : EvalSkPre rt S σ0 N m0) (hA : AtS k m0 σ0 S c P g st) : (g 4).toNat = N := by
  rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]
  exact hpre.2.2.2.1

/-- A call's RSP, at the frame's base. -/
theorem call_rsp (hA : AtS k m0 σ0 S c P g st) (hc : Std c = true) (hm : Match (c.envAt k g st.data) Sy st'.data)
    (h : Sy.reg .rsp = some (.ptr 0 0)) : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [show rspOf st'.data = _ from hm.regs .rsp _ h]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (c.envAt k g st.data).regions[0]? = _ from frame_reg (gb_of hA hc) hc)]
  exact BitVec.add_zero _

/-- The function may write its frame. -/
theorem wr_frame (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) (hA : AtS k m0 σ0 S c P g st) (hc : Std c = true)
    {d : MachineData} (hr : RtAt rt σ0 m0 σ d) {a : BitVec 64} (h : InLim (c.envAt k g st.data) [(0, 0, 64)] a) :
    Wr σ a := by
  rcases inLim_cases (show (c.envAt k g st.data).regions[0]? = _ from frame_reg (gb_of hA hc) hc) h with h | h
  · exact .stack hpre.1 hr (frame_byte hpre.1 hS (by decide) h)
  · exact (inLim_nil h).elim

/-- An edge that writes only the frame. -/
theorem cov_frame {B : Cut2} {d d' : MachineData} (hc : Std c = true) (hB : Std B = true) (hg : g' 17 = g 17) :
    ∀ a, InLim (c.envAt k g d) (c.dirty ++ [(0, 0, 64)]) a ∨ Hb σ0 m0 a →
      InLim (B.envAt k g' d') B.dirty a ∨ Hb σ0 m0 a :=
  cov_heap (std_frame hc) (std_frame hB) hg (std_dirty hB) (std_dirty hc) fun _ h => .inl h

/-- A cut's regions after the first fourteen. -/
theorem tail_reg {l : List (Nat × Nat)} (hl : c.rs.drop 14 = l) {r : Nat} (hr : 14 ≤ r) :
    (c.regions g)[r]? = (l[r - 14]?).map fun q => (g q.1, q.2) := by
  rw [Cut.regions_get, ← hl, List.getElem?_drop, show 14 + (r - 14) = r by omega]

/-- **The regions of a cut in the blocks**: `l` gives them, each in heap bytes, mapped, apart from the others. -/
theorem fresh_blk (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) (hg : GB m0 g') {B : Cut2} (hB : Std B = true)
    {l : List (Nat × Nat)} (hl : B.rs.drop 14 = l) (hborn : B.born = (List.range l.length).map (14 + ·))
    {d : MachineData}
    (hmem : ∀ q ∈ l, 0 < q.2 ∧ NoWrap (g' q.1) q.2 ∧ Mapped d.dmem (g' q.1) q.2 ∧
      ∀ i < q.2, Hb σ0 m0 (g' q.1 + BitVec.ofNat 64 i))
    (hap : l.Pairwise fun q q' => Apart (g' q.1) q.2 (g' q'.1) q'.2) :
    Fresh2 m0 d (OutH σ0 S 64 m0) B g' 14 := by
  have hlen : B.rs.length ≤ 14 + l.length := by rw [← hl, List.length_drop]; omega
  refine fresh_heap (fun r hr b n h => std_nb hpre hS hg hB hr h) (fun r hr b n h => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne h h2 => ?_) fun r hr hr' => ?_
  · rw [tail_reg hl hr] at h
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact hmem q (List.mem_of_getElem? hq)
  · rw [tail_reg hl hr] at h
    rw [tail_reg hl hr2] at h2
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q2, hq2, h2⟩ := Option.map_eq_some_iff.mp h2
    cases h
    cases h2
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hq2
    rcases Nat.lt_or_ge (r - 14) (r2 - 14) with h | h
    · exact List.pairwise_iff_getElem.mp hap _ _ hi hj h
    · exact ProverAsm.Commit.X64.Apart.symm (List.pairwise_iff_getElem.mp hap _ _ hj hi (by omega))
  · rw [hborn, List.mem_map]
    exact ⟨r - 14, List.mem_range.mpr (by omega), by omega⟩

/-- The regions of a cut with none in the blocks. -/
theorem regk_std (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) (hg : GB m0 g) (hc : Std c = true)
    (hl : c.rs.drop 14 = []) {r : Nat} {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    r < 14 ∧ RegK σ0 S m0 64 σ b n := by
  rcases Nat.lt_or_ge r 14 with hr | hr
  · obtain ⟨-, -, h1⟩ := std_reg hpre hS hg hc hr h
    exact ⟨hr, h1.imp id .inl⟩
  · rw [tail_reg hl hr] at h
    cases h

/-- A part of a block, as `fresh_blk` asks it. -/
theorem blk_part {d d' : MachineData} {p b : BitVec 64} {n o m : Nat} (h : NewBlk σ0 m0 σ d p n)
    (hk : Kept d.dmem d'.dmem) (hb : b = p + BitVec.ofNat 64 o) (hm : 0 < m) (hle : o + m ≤ n) :
    0 < m ∧ NoWrap b m ∧ Mapped d'.dmem b m ∧ ∀ i < m, Hb σ0 m0 (b + BitVec.ofNat 64 i) := by
  subst hb
  obtain ⟨h1, h2, h3⟩ := (h.kept hk).sub hle hm
  exact ⟨hm, h2, h1, fun i hi => (h3 i hi).1⟩

/-- A byte of a range in a block. -/
theorem blk_byte {d : MachineData} {p : BitVec 64} {n o m : Nat} (h : NewBlk σ0 m0 σ d p n) (hle : o + m ≤ n)
    {a : BitVec 64} (h1 : p.toNat + o ≤ a.toNat) (h2 : a.toNat < p.toNat + o + m) : Hb σ0 m0 a ∧ ¬σ.own a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := p) (a := a) (n := n) (by omega) (by omega)
  exact h.2.2 i hi

/-- The address of a word of a block, as a number. -/
theorem blk_addr {d : MachineData} {p : BitVec 64} {n o : Nat} (h : NewBlk σ0 m0 σ d p n) (ho : o < n) :
    (p + BitVec.ofNat 64 o).toNat = p.toNat + o := by
  have := h.2.1
  unfold NoWrap at this
  exact toNat_add_ofNat _ _ (by omega)

/-- A block's byte is not on the frame. -/
theorem not_frame (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S) (hA : AtS k m0 σ0 S c P g st) (hc : Std c = true)
    {a : BitVec 64} (hh : Hb σ0 m0 a) : ¬InLim (c.envAt k g st.data) [(0, 0, 64)] a := fun h => by
  rcases inLim_cases (show (c.envAt k g st.data).regions[0]? = _ from frame_reg (gb_of hA hc) hc) h with h | h
  · exact Hb.not_nb hh (stack_nb hpre.1 (frame_byte hpre.1 hS (by decide) h))
  · exact inLim_nil h

end

end

end ProverAsm.Whir.X64.EvalSk
