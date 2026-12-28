module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Run
public import ProverX64V3Clmul.KeccakGkr.Skip.SymRunGroup
public import ProverX64V3Clmul.KeccakGkr.Skip.XorEq
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Run
public meta import ProverX64V3Clmul.KeccakGkr.Skip.SymRunGroup
public meta import ProverX64V3Clmul.KeccakGkr.Skip.XorEq

/-!
# `run_group`'s machine run is the model's (x86-64)

`runGroup_model`: from `b90` at `T90 half`, the machine reaches `b124` with every word of the
`SkipBlock` (`R15`, 3752 words) the word of `SkipBlock.runGroup` of the block as it was (`blockV`,
the variables) with the row's weights (`wV`). The check `tendOk`: each block word of `Tend half`
`xeq`s the word of `runGroupSY` on the symbolic block `sbV`, whose value is `runGroup`'s
(`runGroupSY_eval`). The jumps through the tables (`JtOk`) follow from the tables' entries in
memory (`JtAt`, `jtOk_of`).

The block's layout (`skip_clmul.rs`'s `SkipBlock`): `acc[p][k]` at byte `128 p + 32 k`, `packs[x][p]`
at `16640 + 1024 x + 32 p`, `cofactors[c][k][q]` at `21760 + 2048 c + 512 k + 32 q`, `factors[i]`
at `25856 + 64 i` (`e[2]`, then `e[4]`); a `ymm`'s lane `s` 8 s bytes further.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-- The block at the prologue, symbolic: each word its variable. -/
def sbV : SBS where
  acc p k s := .var (boxVar (128 * p + 32 * k + 8 * s))
  packs x p s := .var (boxVar (16640 + 1024 * x + 32 * p + 8 * s))
  cofactors c k q s := .var (boxVar (21760 + 2048 * c + 512 * k + 32 * q + 8 * s))
  factors i := (fun s ↦ .var (boxVar (25856 + 64 * i + 8 * s)),
    fun s ↦ .var (boxVar (25888 + 64 * i + 8 * s)))

/-- The block at the prologue as the variables give it, without weights. -/
def blockV (V : Nat → BitVec 64) : SkipBlock where
  acc p k s := V (boxVar (128 * p + 32 * k + 8 * s))
  packs x p s := V (boxVar (16640 + 1024 * x + 32 * p + 8 * s))
  cofactors c k q s := V (boxVar (21760 + 2048 * c + 512 * k + 32 * q + 8 * s))
  factors i := (fun s ↦ V (boxVar (25856 + 64 * i + 8 * s)),
    fun s ↦ V (boxVar (25888 + 64 * i + 8 * s)))
  weights _ := #[]

/-- The lane of the word at byte `o`. -/
def laneOf (o : Nat) : Fin 4 := ⟨o / 8 % 4, Nat.mod_lt _ (by decide)⟩

/-- The block's word at byte `o` (a multiple of 8, below 30016), symbolic. -/
def SBS.word (sb : SBS) (o : Nat) : Sym :=
  if o < 16640 then sb.acc (o / 128) (o / 32 % 4) (laneOf o)
  else if o < 21760 then sb.packs ((o - 16640) / 1024) ((o - 16640) / 32 % 32) (o / 8 % 4)
  else if o < 25856 then
    sb.cofactors ((o - 21760) / 2048) ((o - 21760) / 512 % 4) ((o - 21760) / 32 % 16) (laneOf o)
  else if o / 32 % 2 = 0 then (sb.factors ((o - 25856) / 64)).1 (laneOf o)
  else (sb.factors ((o - 25856) / 64)).2 (laneOf o)

/-- **The block's word at byte `o`** (a multiple of 8, below 30016). -/
def _root_.ProverAsm.Model.KeccakGkr.Clmul.SkipBlock.word (sb : SkipBlock) (o : Nat) : BitVec 64 :=
  if o < 16640 then sb.acc (o / 128) (o / 32 % 4) (laneOf o)
  else if o < 21760 then sb.packs ((o - 16640) / 1024) ((o - 16640) / 32 % 32) (o / 8 % 4)
  else if o < 25856 then
    sb.cofactors ((o - 21760) / 2048) ((o - 21760) / 512 % 4) ((o - 21760) / 32 % 16) (laneOf o)
  else if o / 32 % 2 = 0 then (sb.factors ((o - 25856) / 64)).1 (laneOf o)
  else (sb.factors ((o - 25856) / 64)).2 (laneOf o)

/-- Table `t`'s address. -/
def jtAddr [Kraken.Labels] (t : Nat) : BitVec 64 := (Kraken.Labels.label! (jtLabel t)).toBitVec

/-- **The jump tables in `d`**: entry `j` of table `t`, the `i32` at `.LJTI236_<t> + 4 j`, is the
offset of its target block from the table. -/
def JtAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ t < 2, ∀ j < 4, ∃ v : BitVec 32, WordAt d (jtAddr t + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
    jtAddr t + v.signExtend 64 = (Kraken.Labels.label! (blk ((jtTargets t).getD j 0))).toBitVec

/-- The XOR depth `xeq` matches `run_group`'s words to. -/
def tendDepth : Nat := 8

/-- **The check of `Tend half` against the model**: its words in the block are the 3752 words, in
order, each `xeq` to `runGroupSY`'s on `sbV`. -/
def tendOk (half : Nat) : Bool :=
  let rg := runGroupSY sbV half wSY
  let ws := (Tend half).words.filter (·.r == 1)
  ws.length == 3752 && ws.zipIdx.all fun p ↦
    p.1.off == 8 * p.2 && p.1.n == 8 && xeq tendDepth p.1.v (rg.word (8 * p.2))

end

public section

theorem tendOk_all : tendOk 0 = true ∧ tendOk 1 = true := by
  heavy_decide

/-- Word `i` of the block in `Tend half`, `xeq` to `runGroupSY`'s. -/
theorem tend_word {half : Nat} (hh : half < 2) {i : Nat} (hi : i < 3752) :
    ∃ v, (⟨1, 8 * i, 8, v⟩ : Write) ∈ (Tend half).words ∧
      xeq tendDepth v ((runGroupSY sbV half wSY).word (8 * i)) = true := by
  have h : tendOk half = true := by
    interval_cases half
    exacts [tendOk_all.1, tendOk_all.2]
  simp only [tendOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hi' : i < ((Tend half).words.filter (·.r == 1)).length := hlen ▸ hi
  have hmem := List.getElem_mem hi'
  obtain ⟨⟨hoff, hn⟩, hx⟩ := hall (_, i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi'))
  refine ⟨_, ?_, hx⟩
  obtain ⟨hw, hr⟩ := List.mem_filter.mp hmem
  generalize ((Tend half).words.filter (·.r == 1))[i] = w at hw hr hoff hn
  obtain ⟨r, off, n, v⟩ := w
  simp only [beq_iff_eq] at hr hoff hn
  subst hr hoff hn
  exact hw

section
variable [Kraken.Labels]

theorem SBS.word_eval (env : Env) (sb : SBS) (ws : ℕ → Array (BitVec 64)) (o : Nat) :
    (sb.word o).eval env = (sb.eval env ws).word o := by
  unfold SBS.word SkipBlock.word
  split_ifs <;> rfl

end

/-- **The jumps go where the tables say**, the tables' entries read at `b90`. -/
theorem jtOk_of [Kraken.Labels] {V : Nat → BitVec 64} {half : Nat} {m : MachineData} (hA : AtCut lay (T90 half) V m)
    (hJ : JtAt m.dmem) : JtOk V := by
  intro t ht j hj env hv
  obtain ⟨v, hw, he⟩ := hJ t ht j hj
  have hmem : (⟨2 + t, 4 * j, 4, .var (jtVar t j)⟩ : Write) ∈ (T90 half).words := by
    interval_cases t <;> simp [T90, jtVar] <;> omega
  have hbase : (lay.env m V).base (2 + t) = jtAddr t := by
    interval_cases t <;> rfl
  have hw' : WordAt m.dmem (jtAddr t + BitVec.ofNat 64 (4 * j)) 4 ((V (jtVar t j)).toNat % 2 ^ 32) := by
    refine ProverAsm.Runtime.wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
    have h := hA.word hmem hi
    rw [hbase, ← addr_add] at h
    rw [h, ProverAsm.Runtime.LibcWitness.byteOf_eq]
    simp only [Sym.eval, lay_vars]
    congr 1
    apply UInt8.toNat.inj
    simp
    interval_cases i <;> omega
  have hv' := hw.2.symm.trans hw'.2
  have hlow : (Sym.bytesOf (V (jtVar t j)) 0 4).setWidth 32 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.bytesOf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv']
    omega
  have hval : (jtSym t j).eval env = jtAddr t + v.signExtend 64 := by
    simp only [jtSym, Sym.eval, hv, BinOp.apply, UnOp.apply, ext, low, Width.bits, hlow, jtAddr,
      BitVec.setWidth_eq]
  rw [hval, he]
  rfl

section
variable [Host] {V : Nat → BitVec 64} {half k : Nat}

/-- **`run_group`'s machine run is `SkipBlock.runGroup`**: from `b90` at `T90 half`, the machine
reaches `b124` at `Tend half`, the regions where they were and the memory outside them kept, and
each word of the block (at `R15`) `runGroup`'s of the block at `b90` (`blockV V`) with the row's
weights (`wV V`). The jump tables are read at `b90` (`JtAt`). -/
theorem runGroup_model (hp : Placed code k) (hh : half < 2) (st : MachineState)
    (hJ : JtAt st.data.dmem) (hpc : st.pc = Host.addrOf (k + b90Offset)) (hA : AtCut lay (T90 half) V st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b124Offset) ∧
      AtCut lay (Tend half) V st'.data ∧ Keeps lay V st.data st'.data ∧
      ∀ i < 3752, WordAt st'.data.dmem (reg st'.data .r15 + BitVec.ofNat 64 (8 * i)) 8
        (((blockV V).runGroup half (wV V)).word (8 * i)).toNat) st := by
  refine (runGroup_run hp hh (jtOk_of hA hJ) st hpc hA).mono
    fun st' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun i hi ↦ ?_⟩
  obtain ⟨v, hv, hx⟩ := tend_word hh hi
  have hw := h2.wordAt hv
  rwa [xeq_sound _ _ _ hx, SBS.word_eval _ _ (fun _ ↦ #[]), runGroupSY_eval] at hw

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
