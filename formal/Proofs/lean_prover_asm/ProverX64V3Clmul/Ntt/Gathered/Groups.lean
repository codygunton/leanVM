module

public import ProverX64V3Clmul.Ntt.Gathered.Place
public import ProverX64V3Clmul.Ntt.Gathered.PieceLoop

/-!
# `GatheredPass::run`'s task closure: the group a loop copies

- `Geo`: a group of `2^g` rows of `K` pieces of `pc` words, as the code counts it (`base`, the rows' stride, the pieces'
  `ps`): `geoU`, whole rows; `geoS`, the `64` lanes of a staged group.
- `du_step`, `ds_step`: a block's group and the cells done before it are the cells done after it.
- `GrpU.at`, `GrpS.at`: a buffer's words by their index; `grpU_of` back.
- `Bf.lt`: a buffer in the lines holds fewer than `2^64` bytes.
- `Ok.fok`: the hypotheses of a loop of `memcpy` calls (`FOk`) between the window and a buffer.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)

@[expose] public section

/-- **A group of the window as the code counts it**: `2^g` rows of `K` pieces of `pc` words, from word `base` of the
window, the rows `step · num_ntts` words apart, the pieces `ps`. -/
structure Geo (gp : Gathered) (row lane : Nat → Nat) (K pc ps base : Nat) : Prop where
  kPos : 0 < K
  pcPos : 0 < pc
  pl : Placing gp (2 ^ gp.g * K * pc) row lane
  pos : ∀ t, posOf base (K * pc) (gp.step * gp.numNtts) pc ps t = ixOf gp row lane t

end

public section

section
variable {gp : Gathered}

theorem Geo.runs {row lane : Nat → Nat} {K pc ps base : Nat} (h : Geo gp row lane K pc ps base) :
    Runs gp row lane pc (2 ^ gp.g * K) := runs_of_pos rfl h.pos

/-- Piece `j` of row `i`, where the code puts it. -/
theorem Geo.dst {row lane : Nat → Nat} {K pc ps base : Nat} (h : Geo gp row lane K pc ps base) {w : BitVec 64}
    {i j : Nat} (hj : j < K) : winPiece gp row lane w pc (i * K + j) =
      w + BitVec.ofNat 64 (8 * base) + BitVec.ofNat 64 (8 * (i * (gp.step * gp.numNtts) + j * ps)) := by
  rw [winPiece_pos rfl h.pcPos hj h.pos, NativeRustcX64.Sym.addr_add, ← Nat.mul_add, Nat.add_assoc]

/-- **Whole rows**: residue `t` of block `b`. -/
theorem geoU (hok : gp.Ok) {K pc b t : Nat} (hn : K * pc = gp.numNtts) (hK : 0 < K) (hpc : 0 < pc)
    (hb : b ∈ gp.blocks) (ht : t < gp.step) :
    Geo gp (rowR gp b t) (· % gp.numNtts) K pc pc ((b * gp.B + t - gp.firstRow) * gp.numNtts) := by
  refine ⟨hK, hpc, ?_, fun x ↦ ?_⟩
  · rw [Nat.mul_assoc, hn]
    exact placing_rows hok (hn ▸ Nat.mul_pos hK hpc) hb ht
  · rw [hn]
    exact posOf_rows hok hb (Dvd.intro_left K hn) x

/-- **A staged group**: batch `q` of block `b`, octet `o`. -/
theorem geoS (hok : gp.Ok) (h8 : 3 ≤ gp.logStep) {b q o : Nat} (hb : b ∈ gp.blocks) (hq : q < gp.step / 8)
    (ho : 8 * o + 8 ≤ gp.numNtts) :
    Geo gp (rowS gp b q) (fun x ↦ 8 * o + x % 8) 8 8 gp.numNtts
      ((b * gp.B + 8 * q - gp.firstRow) * gp.numNtts + 8 * o) := by
  refine ⟨by decide, by decide, ?_, posOf_lanes hok hb⟩
  rw [Nat.mul_assoc]
  exact placing_lanes hok h8 hb hq ho

end

namespace GCtx

section
variable {x : GCtx}

/-- **A block's cells done**, whole rows. -/
theorem du_step (hok : x.gp.Ok) {b t : Nat} (ht : t < x.gp.step) (hs : x.c.start ≤ t) {p j : Nat} (hj : j < x.n) :
    x.DU t b p j ↔ x.DU t (b + 1) p j ∨ ∃ y < 2 ^ x.gp.g * x.n, rowR x.gp b t y = p ∧ y % x.n = j := by
  obtain ⟨hd, hi⟩ := x.gp.row_decomp hok.layer_g p
  unfold DU
  constructor
  · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact .inl ⟨h1, .inl h2⟩
    · rcases Nat.lt_or_eq_of_le h3 with h4 | h4
      · exact .inl ⟨h1, .inr ⟨h2, h4⟩⟩
      · refine .inr ⟨p % x.gp.B / x.gp.step * x.n + j, mul_add_lt hi hj, ?_⟩
        have e := div_mod_of_lt (a := p % x.gp.B / x.gp.step) hj
        unfold rowR
        rw [e.1, e.2, ← h2, h4]
        exact ⟨hd.symm, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨y, hy, rfl, -⟩)
    · exact ⟨h1, h2.imp_right fun ⟨a, b⟩ ↦ ⟨a, Nat.le_of_succ_le b⟩⟩
    · have hg := x.gp.group_row hok.layer_g b t _ ht (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy))
      unfold rowR
      rw [hg.1, hg.2.1]
      exact ⟨hs, .inr ⟨rfl, Nat.le_refl _⟩⟩

/-- **A block's cells done**, a staged group. -/
theorem ds_step (hok : x.gp.Ok) (h8 : 3 ≤ x.gp.logStep) {b q o : Nat} (hq : q < x.gp.step / 8) (hs : x.c.start ≤ q)
    (hs' : q < x.c.stop) {p j : Nat} : x.DS o q b p j ↔ x.DS o q (b + 1) p j ∨
      ∃ y < 2 ^ x.gp.g * 64, rowS x.gp b q y = p ∧ 8 * o + y % 8 = j := by
  obtain ⟨hd, hi⟩ := x.gp.row_decomp hok.layer_g p
  unfold DS
  constructor
  · rintro ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
    · exact .inl ⟨h1, .inl h2⟩
    · exact .inl ⟨h1, .inr ⟨h2, .inl h3⟩⟩
    · rcases Nat.lt_or_eq_of_le h4 with h5 | h5
      · exact .inl ⟨h1, .inr ⟨h2, .inr ⟨h3, h5⟩⟩⟩
      · have hj : p % x.gp.step % 8 * 8 + j % 8 < 64 := by omega
        refine .inr ⟨p % x.gp.B / x.gp.step * 64 + (p % x.gp.step % 8 * 8 + j % 8), mul_add_lt hi hj, ?_, by omega⟩
        unfold rowS
        rw [show (p % x.gp.B / x.gp.step * 64 + (p % x.gp.step % 8 * 8 + j % 8)) / 8 % 8 = p % x.gp.step % 8 by omega,
          show (p % x.gp.B / x.gp.step * 64 + (p % x.gp.step % 8 * 8 + j % 8)) / 64 = p % x.gp.B / x.gp.step by omega,
          ← h3, Nat.div_add_mod, h5]
        exact hd.symm
  · rintro (⟨h1, h2⟩ | ⟨y, hy, rfl, rfl⟩)
    · exact ⟨h1, h2.imp_right fun ⟨a, b⟩ ↦ ⟨a, b.imp_right fun ⟨c, d⟩ ↦ ⟨c, Nat.le_of_succ_le d⟩⟩⟩
    · have hg := x.gp.group_row hok.layer_g b _ _ (residue_lt (x := y) h8 hq)
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy))
      unfold rowS
      rw [hg.1, hg.2.1]
      have e : (8 * q + y / 8 % 8) / 8 = q := by omega
      rw [e]
      exact ⟨⟨hs, hs'⟩, .inr ⟨by omega, .inr ⟨rfl, Nat.le_refl _⟩⟩⟩

/-- A group of whole rows by its words' index. -/
theorem GrpU.at {F : ProverAsm.Model.Ntt.Buf} {b t : Nat} {a : BitVec 64} {d : DataMem} (h : x.GrpU F b t a d) :
    ∀ y < 2 ^ x.gp.g * x.n, BytesAt d (Commit.off a (8 * y)) (F (rowR x.gp b t y) (y % x.n)).toBytes := fun y hy ↦ by
  have hn : 0 < x.n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hy; omega
  have := h _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)) _ (Nat.mod_lt y hn)
  rwa [Nat.div_add_mod'] at this

/-- A staged group by its words' index. -/
theorem GrpS.at {F : ProverAsm.Model.Ntt.Buf} {b q o : Nat} {a : BitVec 64} {d : DataMem} (h : x.GrpS F b q o a d) :
    ∀ y < 2 ^ x.gp.g * 64, BytesAt d (Commit.off a (8 * y)) (F (rowS x.gp b q y) (8 * o + y % 8)).toBytes :=
  fun y hy ↦ by
    have := h _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)) _ (Nat.mod_lt y (show 0 < 64 by decide))
    rwa [Nat.div_add_mod', show y % 64 / 8 = y / 8 % 8 by omega, show y % 64 % 8 = y % 8 by omega] at this

/-- A group of whole rows from its words by index. -/
theorem grpU_of {F G : ProverAsm.Model.Ntt.Buf} {b t : Nat} {a : BitVec 64} {d : DataMem}
    (h : ∀ y < 2 ^ x.gp.g * x.n, BytesAt d (Commit.off a (8 * y)) (F (rowR x.gp b t y) (y % x.n)).toBytes)
    (hG : ∀ i < 2 ^ x.gp.g, ∀ j, F (x.rowU b t i) j = G (x.rowU b t i) j) : x.GrpU G b t a d := fun i hi j hj ↦ by
  have := h _ (mul_add_lt hi hj)
  have e := div_mod_of_lt (a := i) hj
  unfold rowR at this
  rw [e.1, e.2] at this
  rw [← hG i hi j]
  exact this

end

section
variable [Host] {x : GCtx} (hx : x.Ok) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat}
include hx

/-- A buffer in the lines misses the claim's stack: fewer than `2^64` bytes. -/
theorem Ok.bf_lt {d : MachineData} (h : RtIn x.scr d l len f) {a : BitVec 64} {N : Nat} (hb : Bf l d.dmem a N) :
    8 * N < 2 ^ 64 := Nat.lt_of_not_le fun hc ↦ by
  have hlt : (x.fb - a).toNat < 8 * N := Nat.lt_of_lt_of_le (x.fb - a).isLt hc
  have hin := hb.line _ hlt
  rw [show a + BitVec.ofNat 64 (x.fb - a).toNat = x.fb by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at hin
  have hf := (hx.frameByte (i := 0) (by decide)).2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hf
  exact hx.line_scratch h hin hf

/-- The window's pieces do not wrap around. -/
theorem Ok.winPiece_nw {row lane : Nat → Nat} {pc N : Nat} (hpl : Placing x.gp (N * pc) row lane)
    (hR : Runs x.gp row lane pc N) (hpc : 0 < pc) {q : Nat} (hq : q < N) :
    NoWrap (winPiece x.gp row lane x.w pc q) (8 * pc) := by
  have hnw : x.w.toNat + 8 * (x.gp.held * x.gp.numNtts) ≤ 2 ^ 64 := hx.win_nw
  have h1 := hpl.ix_lt (piece_lt hq (show pc - 1 < pc by omega))
  rw [hR q hq _ (by omega)] at h1
  unfold winPiece NoWrap
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] hx in
/-- The buffer's. -/
theorem _root_.ProverX64V3Clmul.Ntt.Gathered.Bf.piece_nw {d : DataMem} {a : BitVec 64} {pc N : Nat}
    (hb : Bf l d a (N * pc)) (hpc : 0 < pc) {q : Nat} (hq : q < N) :
    NoWrap (bufPiece a pc q) (8 * pc) := by
  have hnw := hb.nw
  have h1 := piece_lt hq (show pc - 1 < pc by omega)
  unfold NoWrap at hnw
  unfold bufPiece NoWrap
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The hypotheses of a loop of `memcpy` calls** between the window and the lines, at a cut. -/
theorem Ok.fok {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g)
    (hw : ⟨2, 0, 8, .label "memcpy"⟩ ∈ A.words) (hrun : x.RunG D l len f st.data) {y : PArgs} (hF : y.F = x.F)
    (hSc : y.Sc = x.Sc) (hd0 : y.d0 = st.data.dmem) {sl rd : List Nat} (hsl : ∀ s ∈ sl, s + 64 ≤ 560)
    (hP : Pieces y.dst y.src (8 * y.pc) (y.R * y.K) (y.Stk sl)) (hpc : 0 < y.pc)
    (hlt : 8 * (y.R * y.K * y.pc) < 2 ^ 64) (hN : 0 < y.R * y.K)
    (hdst : ∀ q < y.R * y.K, ∀ i < 8 * y.pc, InRange (lineBlock l).1 (lineBlock l).2 (y.dst q + BitVec.ofNat 64 i) ∨
      InRange x.w (8 * x.len) (y.dst q + BitVec.ofNat 64 i))
    (hsrc : ∀ q < y.R * y.K, ∀ i < 8 * y.pc, InRange (lineBlock l).1 (lineBlock l).2 (y.src q + BitVec.ofNat 64 i) ∨
      InRange x.w (8 * x.len) (y.src q + BitVec.ofNat 64 i))
    (hdn : ∀ q < y.R * y.K, NoWrap (y.dst q) (8 * y.pc)) (hsn : ∀ q < y.R * y.K, NoWrap (y.src q) (8 * y.pc))
    (hrd : ∀ o ∈ rd, Wd st.data.dmem (x.F + BitVec.ofNat 64 o) (y.rw o)) : FOk y sl rd := by
  obtain ⟨F, Sc, D0, B0, RS, ps, pc, K, R, d0, dst, src, r0, rw⟩ := y
  dsimp only at hF hSc hd0 hP hpc hlt hN hdst hsrc hdn hsn hrd
  subst hF hSc hd0
  have hS := hx.S_le; have hr := hx.rsp_lt; have hsc := hx.sc; have hFn := hx.F_toNat
  have hmap : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.w (8 * x.len) p →
      (st.data.dmem.get? p).isSome := fun p h ↦
    h.elim (fun h ↦ (hx.line_rt hrun.rtIn h).2.1) fun h ↦ hrun.kept _ (hx.win_map h)
  have hstm : ∀ p, scratchRet x.m0 x.S p → (st.data.dmem.get? p).isSome := fun p h ↦ hrun.kept _ (hx.stack_mapped h)
  have hoff : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.w (8 * x.len) p → ¬ scratchRet x.m0 x.S p :=
    fun p h ↦ h.elim (hx.line_scratch hrun.rtIn) hx.win_stack
  have e8 : x.F - 8#64 = x.fb + BitVec.ofNat 64 48 := by
    unfold F
    rw [BitVec.sub_eq_iff_eq_add, NativeRustcX64.Sym.addr_add x.fb 48 8]
  have hfr : ∀ i < frN, x.F - 8#64 + BitVec.ofNat 64 i = x.fb + BitVec.ofNat 64 (48 + i) := fun i _ ↦ by
    rw [e8, NativeRustcX64.Sym.addr_add]
  have hfs : ∀ i < frN, scratchRet x.m0 x.S (x.F - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hfr i hi]; exact (hx.frameByte (by unfold frN at hi; omega)).2
  have hpl : pc ≤ R * K * pc := Nat.le_mul_of_pos_left _ hN
  have hgot := hx.got.1 "memcpy" memcpy_mem
  refine ⟨hP, ⟨by show x.Sc + 8 ≤ x.F.toNat; omega, fun p h ↦ .inl h,
    fun p h ↦ hstm p (hx.scratch_ret (hx.stkB (sl := []) (fun _ h ↦ absurd h List.not_mem_nil) (.inl h))),
    by show 0 < 8 * pc; omega, by show 8 * pc < 2 ^ 64; omega, fun q hq i hi ↦ hmap _ (hdst q hq i hi),
    fun q hq i hi ↦ hmap _ (hsrc q hq i hi), hdn, hsn⟩, hlt,
    fun i hi ↦ hstm _ (hfs i hi), by show x.F.toNat + frN ≤ 2 ^ 64; unfold frN; omega, gotWord hA hAr hg hw, hgot.2.1,
    ?_, fun i hi ↦ ⟨fun h ↦ ?_, fun q hq h ↦ ?_⟩, hrd, fun i hi q hq h ↦ ?_⟩
  · refine apart_of_ne (by unfold frN; decide) (by decide) fun a ha b hb e ↦ ?_
    exact hx.stack_got (hfs a ha) memcpy_mem hb e.symm
  · exact hx.stack_got (hx.scratch_ret (hx.stkB hsl h)) memcpy_mem hi rfl
  · obtain ⟨e, ht⟩ := inRange_base h
    rcases hdst q hq _ ht with h' | h' <;> rw [e] at h'
    · exact hx.line_got hrun.rtIn hi h'
    · exact hx.rs_got (win_rs h') memcpy_mem hi rfl
  · obtain ⟨e, ht⟩ := inRange_base h
    have h' := hdst q hq _ ht
    rw [e] at h'
    refine hoff _ h' ?_
    have := hfs (i + 8) (by unfold frN; omega)
    rwa [fr_add] at this

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
