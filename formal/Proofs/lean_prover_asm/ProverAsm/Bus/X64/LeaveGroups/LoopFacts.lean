module

public import ProverAsm.Bus.X64.LeaveGroups.Edges
public import ProverAsm.Bus.X64.Products.Closure.KitCovered

/-!
# `leave_groups`' group loop: what its cuts carry

Group `gi` (`InGroup`: `Base`, `Loop`, the rows below `64 gi` written). The search for the run covering the
group's rows `16 gi ..` (`KitCovered`'s `BsInv` over the `ones`): at a step (`PBs`), at its last test (`PB6`), at
the covering run's end (`PB8`). The copy `j` of a written group (`PCp`), the identity's rows (`POn`).

A byte the function only reads is as at the entry at a cut that writes only its frame (`Inp.kept_frame`); the
runs' words, loaded (`Inp.run_load`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (pp BsInv)
open ProverAsm.Commit.X64.Absorb (usizeAt_unique)

set_option Elab.async false

@[expose] public section

/-- At group `gi`: `Base`, its ghosts, the rows below `64 gi` written. -/
def InGroup [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (gi : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ0 m0 ly b g d ∧ gi < nG ly ∧ Loop b gi g ∧ RowsBelow ly d.dmem (g 26) (64 * gi)

/-- A step of the search, from `base` over `size > 1` runs: the half, the middle, its run (region 6). -/
def PBs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ gi base size, InGroup rt σ0 m0 ly b gi g d ∧ g 36 = BitVec.ofNat 64 (16 * gi) ∧
    BsInv ly.ones (16 * gi) base size ∧ 1 < size ∧ g 37 = BitVec.ofNat 64 base ∧
    g 38 = BitVec.ofNat 64 size ∧ g 40 = BitVec.ofNat 64 (size / 2) ∧
    g 41 = BitVec.ofNat 64 (base + size / 2) ∧ g 42 = BitVec.ofNat 64 (16 * (base + size / 2)) ∧
    g 39 = b.op + g 42

/-- The search's last test: one run left at `base` (region 6). -/
def PB6 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ gi base, InGroup rt σ0 m0 ly b gi g d ∧ g 36 = BitVec.ofNat 64 (16 * gi) ∧ BsInv ly.ones (16 * gi) base 1 ∧
    g 41 = BitVec.ofNat 64 base ∧ g 42 = BitVec.ofNat 64 (16 * base) ∧ g 39 = b.op + g 42

/-- The covering run's end: the index `pp > 0`, the run before it (region 6). -/
def PB8 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ gi, InGroup rt σ0 m0 ly b gi g d ∧ 0 < pp ly.ones (16 * gi) ∧
    g 36 = BitVec.ofNat 64 (16 * gi) ∧ g 44 = BitVec.ofNat 64 (16 * gi + 16) ∧
    g 43 = BitVec.ofNat 64 (16 * pp ly.ones (16 * gi)) ∧ g 39 = b.op + BitVec.ofNat 64 (16 * (pp ly.ones (16 * gi) - 1))

/-- Copy `j` of a written group `gi`, not covered: the rows `64 gi + j' + 8 p`, `j' < j`, written. -/
def PCp [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ gi j grp, InGroup rt σ0 m0 ly b gi g d ∧ j < 8 ∧ ly.groups[gi]? = some (some grp) ∧
    ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false ∧
    g 50 = BitVec.ofNat 64 (184 + 192 * j) ∧ g 51 = BitVec.ofNat 64 (64 * gi + j) ∧
    g 52 = g 26 + BitVec.ofNat 64 (1536 * gi + 24 * j) ∧ g 53 = b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j) ∧
    ∀ j' < j, ∀ p < 8, RowAt ly d.dmem (g 26) (64 * gi + j' + 8 * p)

/-- The identity rows of a covered group `gi`, four at a time: the rows below `64 gi + 4 q` written. -/
def POn [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ gi q, InGroup rt σ0 m0 ly b gi g d ∧ q < 16 ∧
    ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = true ∧
    g 54 = BitVec.ofNat 64 (96 * q) ∧ g 55 = g 34 + BitVec.ofNat 64 (96 * q) ∧
    RowsBelow ly d.dmem (g 26) (64 * gi + 4 * q)

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The runs' `Vec` and the runs at the entry. -/
theorem Inp.ones_vec : VecAt m0.dmem (off (reg m0 .rdi) 72) b.op ly.ones.length ∧ RangesAt m0.dmem b.op ly.ones := by
  obtain ⟨-, -, -, ⟨op, hov, hr⟩, -⟩ := I.lay
  have hop : op = b.op := by
    have := usizeAt_unique (by have := hov.choose_spec.2.1; rwa [show off (off (reg m0 .rdi) 72) 8 =
      off (reg m0 .rdi) 80 from addr_add _ 72 8] at this) I.bufs.2.2.2.2.2.2
    exact BitVec.eq_of_toNat_eq this
  exact hop ▸ ⟨hov, hr⟩

/-- The runs at the entry. -/
theorem Inp.ones_at : RangesAt m0.dmem b.op ly.ones := I.ones_vec.2

/-- **A byte the function only reads** is as at the entry, at a cut whose dirty ranges are on the stack. -/
theorem Inp.kept_frame (hA : AtL k S σ0 m0 c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → scratchRet m0 S a) {a : BitVec 64}
    (hm : (m0.dmem.get? a).isSome) (hn : ¬σ0.own a) (hs : ¬scratchRet m0 S a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h ↦ ?_
  have hu : ¬Unm m0 a := fun h ↦ by unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases h with h | h | h | h
  · exact hs (hd a h)
  · exact h.elim hn hu
  · exact I.not_out hn hs h
  · exact hu h

/-- A byte of the runs: data memory at the entry, not the runtime's, not the stack's. -/
theorem Inp.ones_facts {i : Nat} (hi : i < 16 * ly.ones.length) :
    (m0.dmem.get? (b.op + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b.op + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (b.op + BitVec.ofNat 64 i) := by
  obtain ⟨hn, hs, -⟩ := I.reg_facts (ones_mem m0 b (by omega)) hi
  obtain ⟨-, hr⟩ := I.ones_at
  refine ⟨?_, hn, hs⟩
  obtain ⟨h1, h2⟩ := hr (i / 16) (by omega)
  rcases Nat.lt_or_ge (i % 16) 8 with h8 | h8
  · have := bytes_of_usizeAt h1 (i % 16) h8
    rw [off, addr_add, show 16 * (i / 16) + i % 16 = i by omega] at this
    rw [this]; rfl
  · have := bytes_of_usizeAt h2 (i % 16 - 8) (by omega)
    rw [off, addr_add, show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this
    rw [this]; rfl

/-- **Run `j`'s words**, loaded from region `r` at the run's address, at a cut whose dirty ranges are on the
stack. -/
theorem Inp.run_load (hA : AtL k S σ0 m0 c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → scratchRet m0 S a) {r j : Nat} {n : Nat}
    (hj : j < ly.ones.length) {o : Nat} (ho : o + 16 ≤ 16 * j + 16)
    (hb : (c.envAt k g st.data).regions[r]? = some (b.op + BitVec.ofNat 64 (16 * j - o), n)) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 (ly.ones[j]'hj).1 ∧
      (c.envAt k g st.data).load r (o + 8) 8 = BitVec.ofNat 64 (ly.ones[j]'hj).2 := by
  obtain ⟨-, hr⟩ := I.ones_at
  obtain ⟨h1, h2⟩ := hr j hj
  have hk : ∀ t < 16, st.data.dmem.get? (b.op + BitVec.ofNat 64 (16 * j + t)) =
      m0.dmem.get? (b.op + BitVec.ofNat 64 (16 * j + t)) := fun t ht ↦ by
    obtain ⟨hm, hn, hs⟩ := I.ones_facts (i := 16 * j + t) (by omega)
    exact I.kept_frame hA hd hm hn hs
  have he : ∀ u, b.op + BitVec.ofNat 64 (16 * j - o) + BitVec.ofNat 64 (o + u) = b.op + BitVec.ofNat 64 (16 * j + u) :=
    fun u ↦ by rw [addr_add]; congr 2; omega
  have hbase := Env.base_eq hb
  have w : ∀ u, u ≤ 8 → ∀ {v}, UsizeAt m0.dmem (b.op + BitVec.ofNat 64 (16 * j + u)) v →
      (c.envAt k g st.data).load r (o + u) 8 = BitVec.ofNat 64 v := fun u hu {v} hv ↦ by
    have hv' : UsizeAt st.data.dmem (b.op + BitVec.ofNat 64 (16 * j + u)) v :=
      UsizeAt.of_eq hv fun t ht ↦ by rw [addr_add, Nat.add_assoc]; exact hk (u + t) (by omega)
    rw [load_word (fun t ht ↦ ?_), hbase, he]
    · exact word_of_usizeAt hv'
    · show (st.data.dmem.get? _).isSome = true
      rw [hbase, he, bytes_of_usizeAt hv' t ht]
      rfl
  exact ⟨by simpa using w 0 (by omega) (by simpa [off] using h1), w 8 le_rfl (by simpa [off] using h2)⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
