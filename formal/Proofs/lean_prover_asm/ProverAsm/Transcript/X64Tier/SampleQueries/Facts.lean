module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Frame

/-!
# `sample_queries_ordered`'s facts at its cuts

- `Cst`: the block and the loop's constants (the bits `D`, the mask, the positions a challenge).
- `Outer`: at the outer head, `out` positions out, and the model's loop from them on the present sponge gives what the
  whole loop gives on the entry's.
- `Inner`: at the inner head, `out` before the challenge `c`, `j` of its `take` positions out.
- `PO`, `PD`, `PI`: the facts at the outer head, after the challenge, at the inner head.
- `Done`: the return as `CallPost` (`done_of`).
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Whir (driveSS)
open ProverAsm.Model.Whir.Recursive (window sampleLoop sampleQueriesOrdered)
open LeanVM.Protocol.Compile LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The block and the loop's constants. -/
structure Cst [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (D : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  lab : NewVec.Labs g
  mal : MalQ rt Sm N σ m0 (g 21) d
  ne : g 21 ≠ 0
  bits : g 42 = BitVec.ofNat 64 D
  mask : g 43 = BitVec.ofNat 64 (2 ^ D - 1)
  per : g 44 = BitVec.ofNat 64 (192 / D)

/-- The model's loop with `f` passes left, from `out` on the sponge `s`, is the whole loop on the entry's sponge. -/
def Drives (sp : Sponge) (pf : List UInt8) (D n f : Nat) (out : List Nat) (s : Sponge) : Prop :=
  driveSS (sampleLoop (2 ^ D) D (192 / D) n f out) s pf = driveSS (sampleQueriesOrdered (2 ^ D) n) sp pf

/-- **At the outer head**: `out` positions out. -/
structure Outer (sp : Sponge) (pf : List UInt8) (D : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData)
    (f : Nat) (out : List Nat) (s : Sponge) : Prop where
  len : out.length = (g 28).toNat
  lt : out.length < nOf m0
  fuel : nOf m0 ≤ out.length + f
  small : ∀ q ∈ out, q < 2 ^ D
  el : Elems d.dmem (g 21) out
  drv : Drives sp pf D (nOf m0) f out s

/-- The positions of a challenge. -/
abbrev wins (D : Nat) (c : E) (j : Nat) : List Nat := (List.range j).map (window c D (2 ^ D))

/-- **At the inner head**: `out` before the challenge `c`, `j` of its `take` positions out. -/
structure Inner (sp : Sponge) (pf : List UInt8) (D : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData)
    (f : Nat) (out : List Nat) (c : E) (s : Sponge) (j take : Nat) : Prop where
  takeEq : take = min (192 / D) (nOf m0 - out.length)
  lt : out.length < nOf m0
  jlt : j < take
  len : out.length + j = (g 28).toNat
  bit : g 32 = BitVec.ofNat 64 (j * D)
  idx : g 33 = BitVec.ofNat 64 j
  lim : g 34 = BitVec.ofNat 64 take
  fuel : nOf m0 ≤ out.length + take + f
  small : ∀ q ∈ out, q < 2 ^ D
  el : Elems d.dmem (g 21) (out ++ wins D c j)
  drv : Drives sp pf D (nOf m0) f (out ++ wins D c take) s

/-- At the outer head. -/
def PO [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (D : Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cst rt Sm N σ D m0 g d ∧ ∃ f out s, Outer sp pf D m0 g d f out s ∧ FsAt d.dmem (reg m0 .rsi) s

/-- After the challenge, in the frame at `40`. -/
def PD [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (D : Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cst rt Sm N σ D m0 g d ∧ ∃ f out s, Outer sp pf D m0 g d f out s ∧ FsAt d.dmem (reg m0 .rsi) (sampled s).2 ∧
    BytesAt d.dmem (g 17 + BitVec.ofNat 64 40) (sampled s).1.toBytes

/-- At the inner head: the block's next word at region 4, the challenge's limbs in the frame at `40`. -/
def PI [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (D : Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cst rt Sm N σ D m0 g d ∧ g 30 = g 21 + BitVec.ofNat 64 (8 * (g 28).toNat) ∧ ∃ f out c s j take,
    Inner sp pf D m0 g d f out c s j take ∧ FsAt d.dmem (reg m0 .rsi) s ∧
      Limbs d.dmem (g 17 + BitVec.ofNat 64 40) c

/-- The return. -/
def Done [Kraken.Labels] (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8)
    (os : List (List UInt8)) (ph : PsHeap) (D : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CallPost rt N σ sp pf os ph D m0 st.data

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {Sm N D : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **The constants after a step** that writes `Low` bytes and the block's word `c`. -/
theorem Cst.step (h : Cst rt Sm N σ D m0 g d) (hl : QNums N m0 g) (hN : frameSize ≤ N) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) {V : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem V) {c : Nat} (hc : c < nOf m0)
    (hV : ∀ a, V a → Low N m0 a ∨ El (g 21) c a) (hg : ∀ j ∈ [18, 21, 42, 43, 44], g' j = g j) :
    Cst rt Sm N σ D m0 g' d' := by
  have h18 := hg 18 (by decide)
  have h21 := hg 21 (by decide)
  have h42 := hg 42 (by decide)
  have h43 := hg 43 (by decide)
  have h44 := hg 44 (by decide)
  refine ⟨by unfold NewVec.Labs; rw [h18]; exact h.lab, ?_, by rw [h21]; exact h.ne, by rw [h42]; exact h.bits,
    by rw [h43]; exact h.mask, by rw [h44]; exact h.per⟩
  rw [h21]
  exact h.mal.step hk hdf hs fun a ha ↦ (hV a ha).elim (W_of_low hl hN) (W_of_el hl hc)

omit [Kraken.Labels] in
/-- A position is left. -/
theorem Inner.pos {f : Nat} {out : List Nat} {c : E} {s : Sponge} {j take : Nat}
    (h : Inner sp pf D m0 g d f out c s j take) : (g 28).toNat < nOf m0 := by
  have h1 := h.takeEq
  have h2 := h.jlt
  have h3 := h.len
  have h4 := h.lt
  omega

omit [Kraken.Labels] in
/-- The position's bits lie in the challenge. -/
theorem Inner.bits_lt {f : Nat} {out : List Nat} {c : E} {s : Sponge} {j take : Nat}
    (h : Inner sp pf D m0 g d f out c s j take) (h0 : 0 < D) : j * D + D ≤ 192 := by
  have h1 := h.takeEq
  have h2 := h.jlt
  have h3 := (Nat.le_div_iff_mul_le h0).mp (show j + 1 ≤ 192 / D by omega)
  rwa [Nat.succ_mul] at h3

omit [Kraken.Labels] in
theorem length_wins (D : Nat) (c : E) (j : Nat) : (wins D c j).length = j := by
  rw [List.length_map, List.length_range]

omit [Kraken.Labels] in
theorem wins_succ (D : Nat) (c : E) (out : List Nat) (j : Nat) :
    out ++ wins D c (j + 1) = (out ++ wins D c j) ++ [window c D (2 ^ D) j] := by
  rw [wins, List.range_succ, List.map_append, ← List.append_assoc]
  rfl

omit [Kraken.Labels] in
theorem small_wins {out : List Nat} (h : ∀ q ∈ out, q < 2 ^ D) (c : E) (j : Nat) :
    ∀ q ∈ out ++ wins D c j, q < 2 ^ D := fun q hq ↦ by
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    exact window_lt c D i

/-- **The return**: `count` positions in the block, the `Vec`'s words at the result, the sponge after them in the
transcript. -/
theorem done_of (h : CallPre rt N σ sp pf os ph D m0) (hSm : Sm + frameSize ≤ N) {buf : BitVec 64}
    {st : MachineState} (hpc : st.pc = retOf m0) (hsp : rspOf st.data = rspOf m0 + 8#64)
    (hsv : SavedOff (fun p ↦ σ.own p ∨ False) m0 st.data) (hmal : MalQ rt Sm N σ m0 buf st.data) (hne : buf ≠ 0)
    {f : Nat} {out : List Nat} {s : Sponge} (hlen : out.length = nOf m0) (hsm : ∀ q ∈ out, q < 2 ^ D)
    (hel : Elems st.data.dmem buf out) (hdr : Drives sp pf D (nOf m0) f out s)
    (hfs : FsAt st.data.dmem (reg m0 .rsi) s) (h0 : UsizeAt st.data.dmem (reg m0 .rdi) (nOf m0))
    (h8 : UsizeAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) buf.toNat)
    (h16 : UsizeAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 16) (nOf m0)) :
    Done rt N σ sp pf os ph D m0 st := by
  obtain ⟨σ', hrt, hng, hlive, hps, hbo, hho⟩ := NewVec.newVec_post h.base hSm hmal hne hsv hfs
  have hal : buf.toNat % 8 = 0 := by
    obtain ⟨-, -, m1, m2, σ1, -, -, -, -, ⟨-, hc, -⟩, -⟩ := hmal
    rcases hc with ⟨h0, -⟩ | ⟨-, -, hal, -⟩
    · exact absurd h0 hne
    exact hal 3 (by decide) (by have := h.n1; unfold nOf; omega)
  have hnw := (hmal.handed hne).1
  have hn60 := h.n60
  refine ⟨hpc, hsp, σ', out, s, buf, ?_, hlen, hsm, hrt, hng, hmal.df, hps, ⟨⟨nOf m0, h0, h8, ?_, ?_, ?_, hne, hal⟩,
    ?_, fun i hi ↦ hel i hi⟩, h0, hlive, hbo, hho⟩
  · rw [← hdr, drive_done (by omega)]
  · rw [hlen]
    exact h16
  · omega
  · unfold nOf
    omega
  · rw [hlen]
    exact hnw

end

end

end ProverAsm.Transcript.X64Tier.SampleQueries
