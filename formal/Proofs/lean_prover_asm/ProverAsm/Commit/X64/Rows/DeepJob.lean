module

public import ProverAsm.Commit.X64.Rows.PartsFirst
public import ProverAsm.Contract.Commit.Equiv
public import ProverX64V3Clmul.Ntt.BuiltRows.Wrap

/-!
# `rows` of a codeword kept before its deep layers: the job, and the rows that its tasks write

`deepJob` is the job of the dispatch at 1386, as the claims' proof describes it (`BuiltRows.BrArgs`): task `i` is part
`i`, one run of positions in one sub-block.

- `finished_row`: a sub-block's rows after the deep layers are the codeword's.
- `deepJob_row`: the row that a task writes for a position is the codeword's row of that position.
- `deepJob_shape`: the job's shape.
- `deepJob_rows`: if every task's rows are in the output, the output is the rows of all the positions, in order.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs Part)
open ProverX64V3Clmul.Ntt.GatheredRun (lanesOf)
open NativeRustcX64.Sym (addr_add toNat_add_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## The runs -/

/-- Each part is a run. -/
theorem RunsTo.mem {ps : List Nat} {ls i : Nat} {parts : List (Nat × Nat)} (h : RunsTo ps ls i parts) :
    ∀ p ∈ parts, MaxRun ps ls p.1 p.2 := by
  induction h with
  | nil => exact fun p hp => by cases hp
  | snoc _ hr ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · rw [List.mem_singleton.mp hp]; exact hr

/-- Each position is in a part. -/
theorem RunsTo.cover {ps : List Nat} {ls i : Nat} {parts : List (Nat × Nat)} (h : RunsTo ps ls i parts) :
    ∀ t < i, ∃ u, ∃ hu : u < parts.length, ∃ j < parts[u].2, t = parts[u].1 + j := by
  induction h with
  | nil => exact fun t ht => absurd ht (Nat.not_lt_zero t)
  | @snoc i r parts _ hr ih =>
    intro t ht
    rcases Nat.lt_or_ge t i with h1 | h1
    · obtain ⟨u, hu, j, hj, he⟩ := ih t h1
      refine ⟨u, by rw [List.length_append]; omega, j, ?_⟩
      rw [List.getElem_append_left hu]
      exact ⟨hj, he⟩
    · refine ⟨parts.length, by simp, t - i, ?_⟩
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      omega

/-! ## A sub-block's rows -/

/-- **The rows of sub-block `blk` after the deep layers are the codeword's**, where `ys` are the sub-block's words of
the kept words `xs`, which are `2 ^ e` rows. -/
theorem finished_row {N start deep n e blk r l : Nat} {lane : Nat → Array K} {xs ys : List K} (hs : start ≤ deep)
    (hd : deep ≤ N) (hN : N ≤ 63)
    (hrows : ∀ r < 2 ^ N, ∀ l < n, xs.getD ((r * n + l) % xs.length) 0 = beforeDeepAt N start deep lane r l)
    (he : N - deep ≤ e) (hlen : xs.length = n * 2 ^ e)
    (hys : ∀ j < n * 2 ^ (N - deep), ys.getD j 0 = xs.getD (blk * (n * 2 ^ (N - deep)) % xs.length + j) 0)
    (hb : blk < 2 ^ deep) (hr : r < 2 ^ (N - deep)) (hl : l < n) :
    layers (AdditiveNtt.standard N).twiddle N deep (N - deep)
      (fun q l => lanesOf n ys (q - blk * 2 ^ (N - deep)) l) (blk * 2 ^ (N - deep) + r) l =
      codewordAt N start lane (blk * 2 ^ (N - deep) + r) l := by
  have hpow : 2 ^ deep * 2 ^ (N - deep) = 2 ^ N := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : ∀ i < 2 ^ (N - deep), blk * 2 ^ (N - deep) + i < 2 ^ N := fun i hi => by
    have h1 : (blk + 1) * 2 ^ (N - deep) ≤ 2 ^ deep * 2 ^ (N - deep) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hn : 0 < n := by omega
  have hdvd : n * 2 ^ (N - deep) ∣ xs.length := by
    rw [hlen]; exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 he)
  have hL : 0 < xs.length := by rw [hlen]; exact Nat.mul_pos hn (Nat.two_pow_pos _)
  have hsplit : ∀ F, layers (AdditiveNtt.standard N).twiddle N start (N - start) F =
      layers (AdditiveNtt.standard N).twiddle N deep (N - deep)
        (layers (AdditiveNtt.standard N).twiddle N start (deep - start) F) := fun F => by
    have h := layers_add (AdditiveNtt.standard N).twiddle N (deep - start) (N - deep) start F
    rwa [show deep - start + (N - deep) = N - start by omega, show start + (deep - start) = deep by omega] at h
  rw [ProverAsm.Contract.Commit.Equiv.codewordAt_eq N start (by omega) hN lane _ l (hlt r hr),
    hsplit]
  refine layers_congr _ N _ deep _ _ _ l (by omega) fun q hq => ?_
  -- a row of the sub-block
  obtain ⟨i, hi, rfl⟩ : ∃ i < 2 ^ (N - deep), q = blk * 2 ^ (N - deep) + i := by
    unfold SameBlock at hq
    have e1 : (blk * 2 ^ (N - deep) + r) / 2 ^ (N - deep) = blk := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [e1] at hq
    refine ⟨q % 2 ^ (N - deep), Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rw [← hq, Nat.mul_comm]
    exact (Nat.div_add_mod q _).symm
  have hin : i * n + l < n * 2 ^ (N - deep) := by
    have h1 : (i + 1) * n ≤ 2 ^ (N - deep) * n := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm n]
    omega
  have hfit := ProverX64V3Clmul.Ntt.BuiltRows.wrap_fits (b := blk) hdvd hL
  have key := hrows _ (hlt i hi) l hl
  rw [ProverAsm.Contract.Commit.Equiv.beforeDeepAt_eq N start deep hs hd hN lane _ l (hlt i hi)] at key
  refine Eq.trans ?_ key
  rw [lanesOf, ite_eq_left hl, Nat.add_sub_cancel_left, hys _ hin]
  congr 1
  rw [Nat.add_mul, Nat.add_assoc, show blk * 2 ^ (N - deep) * n = blk * (n * 2 ^ (N - deep)) by
    rw [Nat.mul_assoc, Nat.mul_comm n], ← Nat.mod_add_mod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ## The job -/

section
variable [Kraken.Labels]

/-- Part `p` as a task's part. -/
def deepPart (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (out pl : BitVec 64) (p : Nat × Nat) : Part where
  dst := off out (8 * (n * p.1))
  dstLen := n * p.2
  run := off (reg m0 .r9) (8 * p.1)
  runLen := p.2
  pos := ps.getD p.1 0
  lp := off pl (8 * p.1)
  live := (List.range p.2).map fun j => ps.getD (p.1 + j) 0 % 2 ^ (N - deep)
  blk := keyAt ps (N - deep) p.1

/-- **The job of the dispatch at 1386.** The words of the frame are at the offsets of `capW` and `jobW`. -/
def deepJob (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (xs : List K) (w ev tb out pl pt : BitVec 64)
    (parts : List (Nat × Nat)) : BrArgs :=
  let fb := rspOf m0 - BitVec.ofNat 64 608
  { v := .stage
    dim := N
    deep := deep
    lanes := n
    env := off fb 224
    e := off fb 112
    view := off fb 152
    clp := off fb 96
    cl := off fb 496
    aLog := off fb 144
    aLanes := off fb 104
    b := off fb 376
    s := off fb 248
    vec := off (reg m0 .rdx) 48
    aSub := off fb 352
    aDim := off fb 360
    aDeep := off fb 240
    aNum := off fb 368
    parts := pt
    cnt := parts.length
    part := fun i => deepPart m0 N deep n ps out pl (parts.getD i (0, 0))
    ntt := reg m0 .rsi
    ev := ev
    tb := tb
    src := w
    srcLen := xs.length
    ys := fun i => (List.range (n * 2 ^ (N - deep))).map fun j =>
      xs.getD (keyAt ps (N - deep) (parts.getD i (0, 0)).1 * (n * 2 ^ (N - deep)) % xs.length + j) 0 }

end

section
variable [Host] {rt : Runtime} {S N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K} {ps : List Nat}
  {xs : List K} {w ev tb out pl pt : BitVec 64} {m0 : MachineData} {parts : List (Nat × Nat)}

/-- What a position's part says of it. -/
theorem deep_pos (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hr : RunsTo ps (N - deep) ps.length parts)
    {i : Nat} (hi : i < parts.length) {j : Nat} (hj : j < parts[i].2) :
    parts[i].1 + j < ps.length ∧ ps.getD (parts[i].1 + j) 0 < 2 ^ N ∧
      keyAt ps (N - deep) parts[i].1 < 2 ^ deep ∧
      keyAt ps (N - deep) parts[i].1 * 2 ^ (N - deep) + ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep) =
        ps.getD (parts[i].1 + j) 0 := by
  have hm := hr.mem _ (List.getElem_mem hi)
  have hle := hm.le
  have hlt : parts[i].1 + j < ps.length := by omega
  have hq : ps.getD (parts[i].1 + j) 0 < 2 ^ N := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hW.lt _ (List.getElem_mem hlt)
  have hk := hm.same j hj
  refine ⟨hlt, hq, ?_, ?_⟩
  · rw [← hk, keyAt, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show deep + (N - deep) = N by have := hW.deep_le; omega]
    exact hq
  · rw [← hk, keyAt, Nat.mul_comm]
    exact Nat.div_add_mod _ _

omit [Host] in
theorem deepJob_part [Kraken.Labels] {i : Nat} (hi : i < parts.length) :
    (deepJob m0 N deep n ps xs w ev tb out pl pt parts).part i = deepPart m0 N deep n ps out pl parts[i] := by
  show deepPart m0 N deep n ps out pl (parts.getD i (0, 0)) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **The row that task `i` writes for its position `j` is the codeword's.** -/
theorem deepJob_row (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hr : RunsTo ps (N - deep) ps.length parts)
    {i : Nat} (hi : i < parts.length) {j : Nat} (hj : j < parts[i].2) {l : Nat} (hl : l < n) :
    (deepJob m0 N deep n ps xs w ev tb out pl pt parts).row i (ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep)) l =
      codewordAt N start lane (ps.getD (parts[i].1 + j) 0) l := by
  obtain ⟨-, -, hb, he⟩ := deep_pos hW hr hi hj
  obtain ⟨e, hle, hlen⟩ := hW.sub
  have hg : parts.getD i (0, 0) = parts[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h := finished_row (ys := (deepJob m0 N deep n ps xs w ev tb out pl pt parts).ys i) (l := l) hW.start_le
    hW.deep_le hW.N_le hW.rows hle hlen (fun j hj => by
      show ((List.range (n * 2 ^ (N - deep))).map _).getD j 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, hg]
      rfl) hb (Nat.mod_lt (ps.getD (parts[i].1 + j) 0) (Nat.two_pow_pos (N - deep))) hl
  rw [he] at h
  rw [← h]
  show layers _ N deep (N - deep) (fun q l => lanesOf n _ (q - ((deepJob m0 N deep n ps xs w ev tb out pl pt
    parts).part i).blk * 2 ^ (N - deep)) l) (((deepJob m0 N deep n ps xs w ev tb out pl pt parts).part i).blk *
      2 ^ (N - deep) + _) l = _
  rw [deepJob_part hi]
  show layers _ N deep (N - deep) (fun q l => lanesOf n _ (q - keyAt ps (N - deep) parts[i].1 * 2 ^ (N - deep)) l)
    (keyAt ps (N - deep) parts[i].1 * 2 ^ (N - deep) + _) l = _
  rw [he]
  rfl

/-- **The output, if every task's rows are in it**: row `t` of the output is the codeword's row of position `t`. -/
theorem deepJob_rows (hW : Before rt S σ0 N start deep n lane ps xs w m0)
    (hr : RunsTo ps (N - deep) ps.length parts) {d : DataMem}
    (hg : ∀ i < parts.length, (deepJob m0 N deep n ps xs w ev tb out pl pt parts).Good i d) :
    ∀ t < ps.length, ∀ l < n,
      BytesAt d (off out (8 * (t * n + l))) (codewordAt N start lane (ps.getD t 0) l).toBytes := by
  intro t ht l hl
  obtain ⟨i, hi, j, hj, rfl⟩ := hr.cover t ht
  have hG := hg i hi
  unfold BrArgs.Good at hG
  have h := hG j (by rw [deepJob_part hi]; simpa [deepPart] using hj) l hl
  have hlv : ((deepJob m0 N deep n ps xs w ev tb out pl pt parts).part i).live[j]'(by
      rw [deepJob_part hi]; simpa [deepPart] using hj) = ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep) := by
    simp [deepJob_part hi, deepPart]
  rw [hlv, deepJob_row hW hr hi hj hl, deepJob_part hi] at h
  have e : off (deepPart m0 N deep n ps out pl parts[i]).dst (8 * (j * n + l)) =
      off out (8 * ((parts[i].1 + j) * n + l)) := by
    show off (off out (8 * (n * parts[i].1))) _ = _
    simp only [off, addr_add]
    congr 2
    rw [Nat.add_mul, Nat.mul_comm n]
    omega
  rw [← e]
  exact h

/-- **The job's shape.** -/
theorem deepJob_shape (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hsort : ps.Pairwise (· ≤ ·))
    (hr : RunsTo ps (N - deep) ps.length parts) (hw0 : w ≠ 0) (hpl0 : pl ≠ 0)
    (hpl : pl.toNat + 8 * ps.length ≤ 2 ^ 64) (hcnt57 : parts.length ≤ 2 ^ 57) :
    (deepJob m0 N deep n ps xs w ev tb out pl pt parts).Shape := by
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.toArmPre.nums
  obtain ⟨e, hle, hlen⟩ := hW.sub
  have hdN := hW.deep_le
  have hnwW : w.toNat + 8 * xs.length ≤ 2 ^ 64 := hW.words.1
  have hL := hW.xs0
  have hwp : 0 < w.toNat := Nat.pos_of_ne_zero fun h => hw0 (BitVec.eq_of_toNat_eq h)
  have hplp : 0 < pl.toNat := Nat.pos_of_ne_zero fun h => hpl0 (BitVec.eq_of_toNat_eq h)
  have hcnt : parts.length ≤ ps.length := hr.length_le
  have hne : ∀ {a : BitVec 64} {o : Nat}, 0 < a.toNat → a.toNat + o < 2 ^ 64 → off a o ≠ 0 := fun h0 h h' => by
    have h' := congrArg BitVec.toNat h'
    rw [off, toNat_add_ofNat _ _ h, show (0 : BitVec 64).toNat = 0 from rfl] at h'
    omega
  refine ⟨hdN, hW.N_le, hW.dim0, hn0, hW.fits, by show xs.length ≤ _; omega, ?_,
    fun i hi => ?_⟩
  · exact lt_of_le_of_lt hcnt57 (by decide)
  have hi : i < parts.length := hi
  have hm := hr.mem _ (List.getElem_mem hi)
  obtain ⟨h1, -, hb, -⟩ := deep_pos hW hr hi hm.pos
  have hsrc := BrArgs.stage_src (x := deepJob m0 N deep n ps xs w ev tb out pl pt parts) rfl (m := e) hle hn0 hlen i
  have hwpos : 0 < (deepJob m0 N deep n ps xs w ev tb out pl pt parts).words :=
    Nat.mul_pos hn0 (Nat.two_pow_pos _)
  have hmle := hm.le
  have hys : ((deepJob m0 N deep n ps xs w ev tb out pl pt parts).ys i).length =
      (deepJob m0 N deep n ps xs w ev tb out pl pt parts).words := by
    show ((List.range (n * 2 ^ (N - deep))).map _).length = _
    rw [List.length_map, List.length_range]
    rfl
  have hsn : (deepJob m0 N deep n ps xs w ev tb out pl pt parts).srcAt i ≠ 0 := by
    have h2 : (deepJob m0 N deep n ps xs w ev tb out pl pt parts).at_ i +
        (deepJob m0 N deep n ps xs w ev tb out pl pt parts).words ≤ xs.length := hsrc
    have h3 : w.toNat + 8 * (deepJob m0 N deep n ps xs w ev tb out pl pt parts).at_ i < 2 ^ 64 := by omega
    exact hne hwp h3
  constructor
  all_goals first
    | exact hsn
    | exact hsrc
    | exact hys
    | (rw [deepJob_part hi])
  · rfl
  · exact hb
  · exact Nat.pos_iff_ne_zero.mp hm.pos
  · show 0 < ((List.range parts[i].2).map _).length
    rw [List.length_map, List.length_range]
    exact hm.pos
  · show ((List.range parts[i].2).map _).Pairwise (· ≤ ·)
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := parts[i].2))
    intro a b ha hb hab
    obtain ⟨ha1, -, -, ha4⟩ := deep_pos hW hr hi (List.mem_range.mp ha)
    obtain ⟨hb1, -, -, hb4⟩ := deep_pos hW hr hi (List.mem_range.mp hb)
    have hs := List.pairwise_iff_getElem.mp hsort _ _ ha1 hb1 (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha1, Option.getD_some] at ha4 ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb1, Option.getD_some] at hb4 ⊢
    omega
  · intro r hr'
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr'
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · show n * parts[i].2 = ((List.range parts[i].2).map _).length * n
    rw [List.length_map, List.length_range, Nat.mul_comm]
  · have h3 : pl.toNat + 8 * parts[i].1 < 2 ^ 64 := by omega
    exact hne hplp h3

end

end

end ProverAsm.Commit.X64.Rows
