module

public import ProverAsm.Commit.X64.Rows.Pre
public import ProverAsm.Commit.X64.Rows.WholeCuts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc
public import ProverAsm.Commit.X64.RunLayers.Layout
public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.RegionsRo
public import ProverX64V3Clmul.Runtime.StopIn

/-!
# `rows` of a codeword that holds words: the entry and the regions of the cuts

`ArmPre` is what the two arms for a codeword that holds words read of `RowsPre` and `RowsMore` (`ArmPre.of_pre`): the
table's dimension, the codeword's words, the positions, and five regions (`objs`) that the function only reads
(`ArmPre.mine`), with the result. `Whole` is the arm for tag 0 (`Whole.of_pre`), and `Before` the arm for tag 1
(`Before.of_pre`).

Every cut of the arm for tag 0 has the six regions `rs0`, and `arg` and `lp` have the seventh (`Std`). Each is a
standard cut with `N = 7` and `W = [1]` (`std_cut`), if its seventh region, if it has one, is memory that the function
only reads. `arg_at` is the
entry with the stack argument.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The words of the whole codeword, row by row. -/
def codeWords (N start n : Nat) (lane : Nat → Array K) : List K :=
  List.ofFn (n := 2 ^ N * n) fun i ↦ codewordAt N start lane (i.val / n) (i.val % n)

/-- The regions that the arm reads or writes off its stack: the result, the table, the codeword, the positions, the
codeword's words. -/
def objs (ps : List Nat) (len : Nat) (w : BitVec 64) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (reg m .rsi, 48), (reg m .rdx, 72), (reg m .r9, 8 * ps.length), (w, 8 * len)]

/-- **What every arm reads of its precondition.** `w` and `xs` are the codeword's words, if it keeps any. -/
structure ArmPre [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (N n : Nat) (ps : List Nat) (xs : List K)
    (w : BitVec 64) (m0 : MachineData) : Prop where
  rtPre : RtPre rt S σ0 m0
  df : m0.df = false
  al : (rspOf m0).toNat % 16 = 8
  dim : UsizeAt m0.dmem (off (reg m0 .rsi) 40) N
  cwN : UsizeAt m0.dmem (off (reg m0 .rdx) 8) N
  cwn : UsizeAt m0.dmem (off (reg m0 .rdx) 16) n
  cnt : WordAt m0.dmem (off (rspOf m0) 8) 8 ps.length
  pos : ∀ i (h : i < ps.length), UsizeAt m0.dmem (off (reg m0 .r9) (8 * i)) ps[i]
  lt : ∀ q ∈ ps, q < 2 ^ N
  n0 : 0 < n
  ps0 : 0 < ps.length
  mapped : ∀ r ∈ objs ps xs.length w m0, Mapped m0.dmem r.1 r.2
  apart : ∀ r ∈ objs ps xs.length w m0, OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ0.own (off r.1 i)) ∧ GotApart r.1 r.2
  res : ∀ r ∈ (objs ps xs.length w m0).tail, Apart (reg m0 .rdi) 24 r.1 r.2
  arg : OffStack m0 S (off (rspOf m0) 8) 8 ∧ (∀ i < 8, ¬ σ0.own (off (off (rspOf m0) 8) i)) ∧
    Apart (off (rspOf m0) 8) 8 (reg m0 .rdi) 24
  size : 8 * (n * ps.length) < 2 ^ 63
  few : ps.length < 2 ^ 51

/-- **The codeword keeps words**: `xs`, at `w`. -/
structure WordsPre [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (N n : Nat) (ps : List Nat) (xs : List K)
    (w : BitVec 64) (m0 : MachineData) : Prop extends ArmPre rt S σ0 N n ps xs w m0 where
  cwPtr : UsizeAt m0.dmem (off (reg m0 .rdx) 56) w.toNat
  cwLen : UsizeAt m0.dmem (off (reg m0 .rdx) 64) xs.length
  words : KsAt m0.dmem w xs

/-- **The codeword is kept whole**: tag 0, and the words are its rows. -/
structure Whole [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (N n : Nat) (ps : List Nat) (xs : List K)
    (w : BitVec 64) (m0 : MachineData) : Prop extends WordsPre rt S σ0 N n ps xs w m0 where
  tag : UsizeAt m0.dmem (reg m0 .rdx) 0
  len : xs.length = 2 ^ N * n

/-- **The codeword is kept before its deep layers**: tag 1, and the words, repeated, are its rows before the layers
from `deep` on. They are `2^e` rows, no fewer than a sub-block's. -/
structure Before [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (N start deep n : Nat) (lane : Nat → Array K)
    (ps : List Nat) (xs : List K) (w : BitVec 64) (m0 : MachineData) : Prop
    extends WordsPre rt S σ0 N n ps xs w m0 where
  tag : UsizeAt m0.dmem (reg m0 .rdx) 1
  deepAt : UsizeAt m0.dmem (off (reg m0 .rdx) 32) deep
  start_le : start ≤ deep
  deep_le : deep ≤ N
  N_le : N ≤ 63
  xs0 : 0 < xs.length
  rows : ∀ r < 2 ^ N, ∀ l < n, xs.getD ((r * n + l) % xs.length) 0 = beforeDeepAt N start deep lane r l
  dim0 : 0 < N
  fits : n * 2 ^ N ≤ 2 ^ 61
  sub : ∃ e, N - deep ≤ e ∧ xs.length = n * 2 ^ e
  small : n * 2 ^ (N - deep) ≤ 2 ^ 55

/-- Words back to back, from the first. -/
theorem mapped_words {d : DataMem} {a : BitVec 64} : ∀ c : Nat,
    (∀ i < c, ∃ v, UsizeAt d (off a (8 * i)) v) → Mapped d a (8 * c) := fun c h i hi => by
  obtain ⟨v, hv⟩ := h (i / 8) (by omega)
  exact RunLayers.usize_mapped hv (by omega) (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S N start n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {w : BitVec 64} {m0 : MachineData}

omit [Host] in
/-- **The arm's regions are the call's**, the result first. -/
theorem objs_regions {msgLen : Nat} {ev tb : BitVec 64} {len : Nat}
    (hbuf : CodewordBuf m0.dmem (reg m0 .rdx) = some (w, 8 * len)) :
    ∃ rs, rowsRegions m0 msgLen ps.length ev tb N = (reg m0 .rdi, 24) :: rs ∧
      ∀ r ∈ (objs ps len w m0).tail, r ∈ rs := by
  refine ⟨[(reg m0 .rdx, codewordBytes), (reg m0 .rcx, 8 * msgLen), (reg m0 .r9, 8 * ps.length)] ++
    (CodewordBuf m0.dmem (reg m0 .rdx)).toList ++ nttRegions (reg m0 .rsi) ev tb N,
    by rw [rowsRegions, List.cons_append, List.cons_append], fun r hr => ?_⟩
  simp only [objs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact List.mem_append_left _ (List.mem_append_right _ (by rw [hbuf]; exact List.mem_cons_self))

omit [Host] in
/-- The 72 bytes of a codeword that holds a vector. -/
theorem cw_mapped {d : DataMem} {p : BitVec 64} {c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat} (h0 : UsizeAt d p c0)
    (h1 : UsizeAt d (off p 8) c1) (h2 : UsizeAt d (off p 16) c2) (h3 : UsizeAt d (off p 24) c3)
    (h4 : UsizeAt d (off p 32) c4) (h5 : UsizeAt d (off p 40) c5) (h6 : UsizeAt d (off p 48) c6)
    (h7 : UsizeAt d (off p 56) c7) (h8 : UsizeAt d (off p 64) c8) : Mapped d p 72 :=
  mapped_words 9 fun i hi => by
    match i, hi with
    | 0, _ => exact ⟨c0, by rw [off, BitVec.add_zero]; exact h0⟩
    | 1, _ => exact ⟨c1, h1⟩
    | 2, _ => exact ⟨c2, h2⟩
    | 3, _ => exact ⟨c3, h3⟩
    | 4, _ => exact ⟨c4, h4⟩
    | 5, _ => exact ⟨c5, h5⟩
    | 6, _ => exact ⟨c6, h6⟩
    | 7, _ => exact ⟨c7, h7⟩
    | 8, _ => exact ⟨c8, h8⟩

/-- **The facts of both arms, from the preconditions**, for a codeword that holds the words `xs`. -/
theorem WordsPre.of_pre {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K}
    {v : Nat} (h : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hm : RowsMore S σ0 T pool wp sc N n ps m0) (h0 : UsizeAt m0.dmem (reg m0 .rdx) v) (hv2 : v ≠ 2)
    (hv : VecKAt m0.dmem (off (reg m0 .rdx) 48) w xs) : WordsPre rt S σ0 N n ps xs w m0 := by
  obtain ⟨hdf, hal, hrt, -, ev, tb, hntt, ⟨hN, hn, hst, deep, maxG, hdeep, hmax, -, -, -⟩, -, -, hcnt, hps0, hpos, -,
    hlt, hn0, -, hres, harg, -, -, -, hreg, -⟩ := h
  have hw0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2
  obtain ⟨⟨cap, h48, h56, h64, -⟩, hks⟩ := hv
  have h56 : UsizeAt m0.dmem (off (reg m0 .rdx) 56) w.toNat := by simpa only [off, addr_add] using h56
  have h64 : UsizeAt m0.dmem (off (reg m0 .rdx) 64) xs.length := by simpa only [off, addr_add] using h64
  have hbuf : CodewordBuf m0.dmem (reg m0 .rdx) = some (w, 8 * xs.length) := by
    unfold CodewordBuf
    rw [hw0, (ProverAsm.Bus.X64.wordAt_of_usizeAt h56).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h64).2]
    simp [hv2]
  have hdim : UsizeAt m0.dmem (off (reg m0 .rsi) 40) N := by
    obtain ⟨-, ⟨_, -, -, h40, -⟩, -⟩ := hntt
    simpa only [off, addr_add] using h40
  obtain ⟨rs, hrs, hsub⟩ := objs_regions (msgLen := msg.length) (ps := ps) (N := N) (ev := ev) (tb := tb) hbuf
  replace hreg := hreg.regions
  rw [hrs] at hreg
  obtain ⟨hreg1, hreg2⟩ := hreg
  have hres1 := (List.pairwise_cons.mp hreg2).1
  have hapart : ∀ r ∈ objs ps xs.length w m0,
      OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ0.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun r hr => by
    refine hreg1 r ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub r hr)
  have hwords : Mapped m0.dmem w (8 * xs.length) := fun i hi => by
    rw [hks.2 i (by rw [Twiddle.length_flatMap_toBytes]; exact hi)]
    rfl
  have hmapped : ∀ r ∈ objs ps xs.length w m0, Mapped m0.dmem r.1 r.2 := fun r hr => by
    simp only [objs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hres
    · exact RunLayers.ntt_mapped hntt
    · exact cw_mapped h0 hN hn hst hdeep hmax h48 h56 h64
    · exact mapped_words _ fun i hi => ⟨_, hpos i hi⟩
    · exact hwords
  have hsize : 8 * (n * ps.length) < 2 ^ 63 := by rw [Nat.mul_comm n]; exact hm.size
  exact {
    rtPre := hrt, df := hdf, al := hal, dim := hdim, cwN := hN, cwn := hn, cwPtr := h56, cwLen := h64, words := hks
    cnt := ⟨harg, hcnt⟩, pos := hpos, lt := hlt, n0 := hn0, ps0 := hps0, mapped := hmapped
    apart := hapart, res := fun r hr => hres1 r (hsub r hr), arg := hm.arg, size := hsize, few := hm.few }

/-- **The facts of the arm for a codeword kept whole.** -/
theorem Whole.of_pre {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K}
    (h : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hm : RowsMore S σ0 T pool wp sc N n ps m0)
    (h0 : UsizeAt m0.dmem (reg m0 .rdx) 0) : ∃ w, Whole rt S σ0 N n ps (codeWords N start n lane) w m0 := by
  have hcw := h.2.2.2.2
  obtain ⟨ev, tb, -, ⟨-, -, -, deep, maxG, -, -, -, -, harm⟩, -⟩ := hcw
  have hw0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2
  rcases harm with ⟨-, w, hv⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨w, WordsPre.of_pre h hm h0 (by decide) hv, h0, by rw [codeWords, List.length_ofFn]⟩
  · exact absurd (hw0.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2) (by decide)
  · exact absurd (hw0.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2) (by decide)

/-- **The facts of the arm for a codeword kept before its deep layers.** -/
theorem Before.of_pre {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K}
    (h : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hm : RowsMore S σ0 T pool wp sc N n ps m0)
    (h1 : UsizeAt m0.dmem (reg m0 .rdx) 1) :
    ∃ deep xs w, Before rt S σ0 N start deep n lane ps xs w m0 := by
  have hcw := h.2.2.2.2
  obtain ⟨ev, tb, -, ⟨-, -, -, deep, maxG, hdeep, -, hsd, hdN, harm⟩, -, -, -, -, -, -, -, -, hN63, -⟩ := hcw
  have hw1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2
  rcases harm with ⟨h0, -⟩ | ⟨-, w, xs, hv, hxs0, -, hrows⟩ | ⟨h0, -⟩
  · exact absurd (hw1.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2) (by decide)
  · have hA := WordsPre.of_pre h hm h1 (by decide) hv
    refine ⟨deep, xs, w, hA, h1, hdeep, hsd, hdN, hN63, hxs0, hrows, hm.dim, by have := hm.fits; omega, ?_, (hm.subBlocks h1 deep hdeep).1⟩
    have := (hm.subBlocks h1 deep hdeep).2
    rwa [(ProverAsm.Bus.X64.wordAt_of_usizeAt hA.cwLen).2] at this
  · exact absurd (hw1.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2) (by decide)

namespace ArmPre
variable (hW : ArmPre rt S σ0 N n ps xs w m0)
include hW

/-- The frame's context. -/
theorem ctx (hS : 608 ≤ S) : Ctx 608 S [] σ0 m0 :=
  Ctx.of_pre hW.rtPre hS fun _ h => absurd h not_inRegions_nil

/-- **Each region is the function's to read.** -/
theorem mine (hS : 608 ≤ S) {x : BitVec 64 × Nat} (hx : x ∈ objs ps xs.length w m0) {i : Nat} (hi : i < x.2) :
    Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 i) :=
  mine_of_region (hW.ctx hS) (hW.mapped x hx) (hW.apart x hx).1 (hW.apart x hx).2.1 (fun _ _ => not_inRegions_nil) hi

/-- The stack argument is the function's to read. -/
theorem arg_mine (hS : 608 ≤ S) {i : Nat} (hi : i < 8) : Mine [] σ0 S m0 (off (rspOf m0) 8 + BitVec.ofNat 64 i) :=
  mine_of_region (hW.ctx hS) hW.cnt.1 hW.arg.1 hW.arg.2.1 (fun _ _ => not_inRegions_nil) hi

/-- The positions' bytes are fewer than `2^64`: they are apart from the stack. -/
theorem cnt_lt : 8 * ps.length < 2 ^ 64 := by
  obtain ⟨hnw, hap⟩ := (hW.apart (reg m0 .r9, 8 * ps.length) (by simp [objs])).1
  have h1 := hW.rtPre.1.1
  have h2 := hW.rtPre.1.2.1
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hnw hap
  rw [rsp_sub h1] at hap
  omega

/-- A `usize` in one of the regions, at a cut. -/
theorem usize_at (hS : 608 ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hc : DirtyOk 608 c = true) {x : BitVec 64 × Nat} (hx : x ∈ objs ps xs.length w m0) {o v : Nat} (ho : o + 8 ≤ x.2)
    (h : UsizeAt m0.dmem (off x.1 o) v) : UsizeAt st.data.dmem (off x.1 o) v :=
  UsizeAt.of_eq h fun i hi => by
    rw [off, addr_add]
    exact mine_kept (hW.ctx hS) hA hc (hW.mine hS hx (by omega))

end ArmPre

end

/-! ## The regions of a cut -/

/-- A cut of the arm: the regions `rs0`, and perhaps the seventh. -/
def Std (c : Cut2) : Bool := (c.rs == rs0 || c.rs == rs0 ++ [(20, 8)]) && c.labels == labs && DirtyOk 608 c

section
variable [Host] {k : Nat} {rt : Runtime} {S N n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {w : BitVec 64} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
theorem std_dirty (hc : Std c = true) : DirtyOk 608 c = true := by
  simp only [Std, Bool.and_eq_true] at hc
  exact hc.2

omit [Host] in
theorem region_get (hc : Std c = true) {i : Nat} (hi : i < 6) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  simp only [Std, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get]
  rcases hc.1.1 with h | h
  · rw [h]
  · rw [h, List.getElem?_append_left (by simpa [rs0] using hi)]

omit [Host] in
/-- A region past the six is the seventh, at ghost 20. -/
theorem region_last (hc : Std c = true) {i : Nat} (hi : 6 ≤ i) {b : BitVec 64} {z : Nat}
    (h : (c.regions g)[i]? = some (b, z)) : i = 6 ∧ b = g 20 ∧ z = 8 := by
  simp only [Std, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get] at h
  rcases hc.1.1 with hr | hr
  · rw [hr, List.getElem?_eq_none (by simpa [rs0] using hi)] at h
    cases h
  · have hl : i < 7 := by
      rcases Nat.lt_or_ge i 7 with hl | hl
      · exact hl
      · rw [hr, List.getElem?_eq_none (by simpa [rs0] using hl)] at h
        cases h
    obtain rfl : i = 6 := by omega
    rw [hr] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- **The addresses of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 608 ∧ g 5 = reg m0 .rdi ∧ g 4 = reg m0 .rsi ∧ g 3 = reg m0 .rdx ∧
      g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" := by
  have hl : c.labels = labs := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have h4 := hA.m.labels (gotLabel "malloc") 4 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  have h5 := hA.m.labels (gotLabel "memcpy") 5 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (env := c.envAt k g st.data) (region_get hc (by decide))] at h4 h5
  exact ⟨base17 hA, hA.fixed.regs .rdi, hA.fixed.regs .rsi, hA.fixed.regs .rdx, h4, h5⟩

/-- **The six regions**, each with its address. -/
theorem region_eq (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true)
    {i : Nat} (hi : i < 6) : (c.regions g)[i]? = [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24),
      (reg m0 .rsi, 48), (reg m0 .rdx, 72), (gotAddr "malloc", 8), (gotAddr "memcpy", 8)][i]? := by
  obtain ⟨h17, h5, h4, h3, h18, h19⟩ := base0 hA hc
  rw [region_get hc hi, ← h17, ← h5, ← h4, ← h3, ← h18, ← h19]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- **The GOT slot of `l` is the function's to read.** -/
theorem got_mine (hrt : RtPre rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hgs := hrt.2.2.2.2.1
  exact ⟨by rw [GotSlots.byte hgs hl hi]; rfl, (hgs.1 _ hl).2.2 i hi, hrt.2.2.2.2.2 _ hl i hi, not_inRegions_nil⟩

/-- **A cut of the arm is a standard cut**: `N = 7`, and the result apart from the GOT slots. The seventh region, if
the cut has one, must be memory that the function only reads. -/
theorem std_cut (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true)
    (h6 : 6 < c.rs.length → NoWrap (g 20) 8 ∧ ∀ i < 8, Mine [] σ0 S m0 (g 20 + BitVec.ofNat 64 i)) :
    StdCut 608 7 [1] [] σ0 S m0 c g := by
  have hO : ∀ x ∈ objs ps xs.length w m0, 0 < x.2 → 0 < x.2 ∧ NoWrap x.1 x.2 ∧
      ∀ j < x.2, Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 j) :=
    fun x hx h0 => ⟨h0, (hW.apart x hx).1.1, fun j hj => hW.mine hS hx hj⟩
  have hG : ∀ l ∈ runtimeSyms, 0 < 8 ∧ NoWrap (gotAddr l) 8 ∧
      ∀ j < 8, Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 j) :=
    fun l hl => ⟨by decide, (hW.rtPre.2.2.2.2.1.1 l hl).2.1, fun j hj => got_mine hW.rtPre hl hj⟩
  refine ⟨by rw [region_eq hA hc (by decide)]; rfl, fun i b z hi0 hi hb => ?_, fun i hi b z hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rcases Nat.lt_or_ge i 6 with h | h
    · rw [region_eq hA hc h] at hb
      match i, hi0, h with
      | 1, _, _ => cases hb; exact hO (reg m0 .rdi, 24) (by simp [objs]) (by simp)
      | 2, _, _ => cases hb; exact hO (reg m0 .rsi, 48) (by simp [objs]) (by simp)
      | 3, _, _ => cases hb; exact hO (reg m0 .rdx, 72) (by simp [objs]) (by simp)
      | 4, _, _ => cases hb; exact hG "malloc" (by simp [runtimeSyms])
      | 5, _, _ => cases hb; exact hG "memcpy" (by simp [runtimeSyms])
    · have hl := regions_lt (B := c.toCut) hb
      obtain ⟨rfl, rfl, rfl⟩ := region_last hc h hb
      exact ⟨by decide, h6 hl⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region_eq hA hc (by decide)] at hb
    cases hb
    exact (hW.apart (reg m0 .rdi, 24) (by simp [objs])).2.2

omit [Host] in
/-- A word of 8 bytes that the function only reads, as a cut's new seventh region. -/
theorem fresh_word [Host] (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} (hB : Std B = true) (hro : B.ro = [2, 3, 4, 5, 6]) (hbn : B.born = [])
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 608) (h5 : g' 5 = reg m0 .rdi) (hnw : NoWrap (g' 20) 8)
    (hm : ∀ i < 8, Mine [] σ0 S m0 (g' 20 + BitVec.ofNat 64 i)) (hres : Apart (g' 20) 8 (reg m0 .rdi) 24)
    (hd : ∀ i < 8, d.dmem.get? (g' 20 + BitVec.ofNat 64 i) = m0.dmem.get? (g' 20 + BitVec.ofNat 64 i)) :
    Fresh2 m0 d (Out 608 [] σ0 S m0) B g' 6 := by
  intro r hr b z hb
  obtain ⟨rfl, rfl, rfl⟩ := region_last hB hr hb
  refine ⟨fun i hi => by rw [hd i hi]; exact (hm i hi).1, hnw, fun r2 b2 z2 hne hb2 hrw => ?_,
    fun _ i hi => (hm i hi).not_out (hW.ctx hS), fun h => by rw [hbn] at h; cases h⟩
  have h2 : r2 ∉ [2, 3, 4, 5, 6] := by
    rcases hrw with h | h
    · rw [hro] at h; exact absurd (by decide) h
    · rwa [hro] at h
  rcases Nat.lt_or_ge r2 6 with h6 | h6
  · rw [region_get hB h6] at hb2
    match r2, h6 with
    | 0, _ =>
      cases hb2
      rw [h17]
      refine apart_of_sep (Q := fun a => ¬scratchRet m0 S a) (by decide) (by decide) (fun i hi => (hm i hi).2.2.1)
        fun i hi hn => hn ?_
      have := frame_in (hW.ctx hS) (j := i) hi
      exact frame_stack (hW.ctx hS) this.1 this.2
    | 1, _ => cases hb2; rw [h5]; exact hres
    | 2, _ | 3, _ | 4, _ | 5, _ => simp at h2
  · exact absurd (region_last hB h6 hb2).1 hne

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 608 (gotLabs syms)

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} : (entry.envAt k (g0 m0) d).regions =
    [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24), (reg m0 .rsi, 48), (reg m0 .rdx, 72),
      (gotAddr "malloc", 8), (gotAddr "memcpy", 8)] := by
  show [(g0 m0 17, 616), (g0 m0 5, 24), (g0 m0 4, 48), (g0 m0 3, 72), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 608 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 608 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 608 .rsi
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 608 .rdx
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "memcpy" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl
  rw [h17, h5, h4, h3, h18, h19]

/-- **The entry's environment is well formed**: only the frame and the result are written. -/
theorem entry_wf (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have hC := hW.ctx hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hgs := hW.rtPre.2.2.2.2.1
  have hgo := hW.rtPre.2.2.2.2.2
  have hG : ∀ l ∈ runtimeSyms, Apart (gotAddr l) 8 (rspOf m0 - BitVec.ofNat 64 608) 616 := fun l hl =>
    apart_frame hC (apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo l hl i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj))
  have m1 : (reg m0 .rdi, 24) ∈ objs ps xs.length w m0 := by simp [objs]
  have m2 : (reg m0 .rsi, 48) ∈ objs ps xs.length w m0 := by simp [objs]
  have m3 : (reg m0 .rdx, 72) ∈ objs ps xs.length w m0 := by simp [objs]
  have hgR : ∀ l ∈ runtimeSyms, Apart (gotAddr l) 8 (reg m0 .rdi) 24 := fun l hl =>
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got (hW.apart _ m1).2.2 (by norm_num) hj hl hi he.symm
  have hlo := rsp_sub (x := rspOf m0) (n := 608) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 608) 616 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 608) 616 := fun i hi =>
    (frame_ok hC (frame_in hC (j := i) (by omega)).1 (frame_in hC (by omega)).2).1
  have f1 := apart_frame hC (hW.apart _ m1).1.2
  have f2 := apart_frame hC (hW.apart _ m2).1.2
  have f3 := apart_frame hC (hW.apart _ m3).1.2
  have hmal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hcpy : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  have f4 := hG _ hmal
  have f5 := hG _ hcpy
  have r2 : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 48 := hW.res (reg m0 .rsi, 48) (by simp [objs])
  have r3 : Apart (reg m0 .rdi) 24 (reg m0 .rdx) 72 := hW.res (reg m0 .rdx, 72) (by simp [objs])
  have r4 := hgR _ hmal
  have r5 := hgR _ hcpy
  refine ⟨fun r b z hb => ?_, fun r b z hb => ?_, fun r r' b b' z z' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact (hW.apart _ m1).1.1
    | 2, hb => cases hb; exact (hW.apart _ m2).1.1
    | 3, hb => cases hb; exact (hW.apart _ m3).1.1
    | 4, hb => cases hb; exact (hgs.1 _ hmal).2.1
    | 5, hb => cases hb; exact (hgs.1 _ hcpy).2.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hW.mapped _ m1
    | 2, hb => cases hb; exact hW.mapped _ m2
    | 3, hb => cases hb; exact hW.mapped _ m3
    | 4, hb => cases hb; exact (hgs.1 _ hmal).1.1
    | 5, hb => cases hb; exact (hgs.1 _ hcpy).1.1
  · have hro' : r ∉ [2, 3, 4, 5] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at f1 f2 f3 f4 f5 r2 r3 r4 r5
    dsimp only at f1 f2 f3 f4 f5 r2 r3 r4 r5
    match r, r', hb, hb' with
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' | 0, 2, hb, hb' | 0, 3, hb, hb' | 0, 4, hb, hb' | 0, 5, hb, hb' | 1, 0, hb, hb' | 1, 2, hb, hb'
    | 1, 3, hb, hb' | 1, 4, hb, hb' | 1, 5, hb, hb' =>
      cases hb; cases hb'; omega
    | 2, _, _, _ | 3, _, _, _ | 4, _, _, _ | 5, _, _, _ => simp at hro'

/-- **At the entry**, no block allocated. -/
theorem entry_at (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) entry (Allocd rt σ0 m0 [] [] []) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hC := hW.ctx hS
  have hrt0 := hW.rtPre
  refine At2.entry2 (entry_wf hW hS) (fun wr hw i hi => ?_) (fun r b z hr i hi => ?_)
    ⟨hW.df, fun _ _ => rfl, nofun, σ0,
      ⟨⟨hrt0.2.1, hrt0.2.2.1, hrt0.2.2.2.2.1⟩, fun a h => .inl h, HoleKept.refl m0, rfl, rfl⟩, rfl,
          fun _ hb => by cases hb⟩
  · simp only [gotWords, syms, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only at hi ⊢
      have hb : ((Cut2.entry 608 [(5, 24), (4, 48), (3, 72)] (gotLabs syms) (gotWords 3 syms) 79 [2, 3, 4, 5]).envAt k
          (entryG m0 608 (gotLabs syms)) m0).base (1 + 3 + 0) = gotAddr "malloc" :=
        entry_label_base (j := 0) (by decide)
      rw [show 1 + 3 + 0 = 1 + 3 from rfl] at hb
      rw [show (0 + 1 + 3 : Nat) = 1 + 3 from rfl, hb, Nat.zero_add]
      exact GotSlots.byte hrt0.2.2.2.2.1 (by simp [runtimeSyms]) hi
    · simp only at hi ⊢
      have hb : ((Cut2.entry 608 [(5, 24), (4, 48), (3, 72)] (gotLabs syms) (gotWords 3 syms) 79 [2, 3, 4, 5]).envAt k
          (entryG m0 608 (gotLabs syms)) m0).base (1 + 3 + 1) = gotAddr "memcpy" :=
        entry_label_base (j := 1) (by decide)
      rw [hb, Nat.zero_add]
      exact GotSlots.byte hrt0.2.2.2.2.1 (by simp [runtimeSyms]) hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, z) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | 1, hr => cases hr; exact (hW.mine hS (x := (reg m0 .rdi, 24)) (by simp [objs]) hi).not_out hC
    | 2, hr => cases hr; exact (hW.mine hS (x := (reg m0 .rsi, 48)) (by simp [objs]) hi).not_out hC
    | 3, hr => cases hr; exact (hW.mine hS (x := (reg m0 .rdx, 72)) (by simp [objs]) hi).not_out hC
    | 4, hr => cases hr; exact (got_mine hrt0 (by simp [runtimeSyms]) hi).not_out hC
    | 5, hr => cases hr; exact (got_mine hrt0 (by simp [runtimeSyms]) hi).not_out hC

/-- The entry's ghosts, with the stack argument's address. -/
abbrev gA (k : Nat) (m0 : MachineData) : Nat → BitVec 64 := gOf [(20, .ptr 0 616)] (entry.envAt k (g0 m0) m0)

theorem gA_arg (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) : gA k m0 20 = off (rspOf m0) 8 := by
  have hb : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 608 :=
    Env.base_eq (n := 616) (by rw [entry_regions]; rfl)
  show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 616 = _
  obtain ⟨h0, -⟩ := (hW.ctx hS).stack
  rw [hb, show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- **At the entry, with the stack argument** as the seventh region. -/
theorem arg_at (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) arg (Allocd rt σ0 m0 [] [] []) (gA k m0) ⟨m0, Host.addrOf k⟩
      (rtRel σ0.own) := by
  have hE := entry_at (k := k) hW hS
  obtain ⟨hdf, hkx, -, σ, hrt, hlive, -⟩ := hE.p
  have h20 := gA_arg (k := k) hW hS
  have h17 : gA k m0 17 = rspOf m0 - BitVec.ofNat 64 608 := show g0 m0 17 = _ from base17 hE
  have h5 : gA k m0 5 = reg m0 .rdi := hE.fixed.regs .rdi
  have hnw : NoWrap (gA k m0 20) 8 := by rw [h20]; exact hW.arg.1.1
  have hmine : ∀ i < 8, Mine [] σ0 S m0 (gA k m0 20 + BitVec.ofNat 64 i) := by
    rw [h20]; exact fun i hi => hW.arg_mine hS hi
  have hres : Apart (gA k m0 20) 8 (reg m0 .rdi) 24 := by rw [h20]; exact hW.arg.2.2
  refine (hE.next_out (B := arg) hE.m hE.pc (σ := [(20, .ptr 0 616)]) (p := 6) (lim := []) (by decide +kernel)
    (fresh_word hW hS (by decide +kernel) rfl rfl h17 h5 hnw hmine hres fun _ _ => rfl)
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      fun h => .inr (.inl h))
    ⟨hdf, hkx, nofun, σ, hrt, hlive, nofun⟩).toRel
  obtain rfl := List.mem_singleton.mp hq
  show gA k m0 17 + BitVec.ofInt 64 616 = gA k m0 20 + BitVec.ofInt 64 0
  rw [h17, h20]
  show rspOf m0 - BitVec.ofNat 64 608 + (BitVec.ofNat 64 608 + BitVec.ofNat 64 8) = off (rspOf m0) 8 + BitVec.ofNat 64 0
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_zero]

end

end

end ProverAsm.Commit.X64.Rows
