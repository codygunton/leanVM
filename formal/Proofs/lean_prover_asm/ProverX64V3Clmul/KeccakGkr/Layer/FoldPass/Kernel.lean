module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.KernelWalks
public import ProverX64V3Clmul.KeccakGkr.Value.Ctx
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
import ProverAsm.Heavy

/-!
# `fold_row` on the machine (x86-64)

A row's fold in the closure: from the place where the code has the rows' addresses (275 for one other row, 482 for three) to the end of the row (132), the folded row is at the
destination (`fold1_go`, `fold3_go`). `RowFold` is the row's job, `RowFold.out` the model's row, `RowFold.In` the memory that the code reads, `RowFold.Left` what it leaves.

- `CAt`: the constants that the code before a loop spreads in the frame. `KAt`: before iteration `i` of a loop.
- `row_word`: a stored word is the model's, from the check of its term (`KernelWalks`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverX64V3Clmul.KeccakGkr.Layer.Pass (wroteS wrote8 wrote8_at)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off apart_of_off lim_at ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- **One row's fold**: `N` other rows at `rw b`, with the words `R b` and the weights `E b`, folded onto the row `L` at `lo`, to `D`; the frame is at `B`, the field `F`. -/
structure RowFold where
  N : Nat
  B : BitVec 64
  lo : BitVec 64
  D : BitVec 64
  rw : ℕ → BitVec 64
  F : PowerField
  L : ℕ → ℕ
  R : ℕ → ℕ → ℕ
  E : ℕ → ℕ → ℕ

namespace RowFold
variable (J : RowFold)

/-- The folded row. -/
def out : ℕ → ℕ := J.F.foldRowPortable (fun _ ↦ 0) J.L J.N (fun b ↦ (J.R b, J.E b)) width

/-- The rows' regions: the frame, `lo`, the other rows, the destination, `n` bytes each from their byte `o`. -/
def regs (o n : Nat) : List (BitVec 64 × Nat) :=
  (J.B, 1472) :: (((J.lo :: (List.range J.N).map J.rw) ++ [J.D]).map fun a ↦ (a + BitVec.ofNat 64 o, n))

/-- The rows' words in `d`. -/
structure Rows (d : DataMem) : Prop where
  lo : ∀ j < 4800, WordAt d (J.lo + BitVec.ofNat 64 (8 * j)) 8 (J.L j)
  rw : ∀ b < J.N, ∀ j < 4800, WordAt d (J.rw b + BitVec.ofNat 64 (8 * j)) 8 (J.R b j)

/-- The code's writes to the frame, and the destination. -/
def Wrote (q : BitVec 64) : Prop := InRange J.D 38400 q ∨ ∃ i, (56 ≤ i ∧ i < 80 ∨ 216 ≤ i ∧ i < 1464) ∧ q = J.B + BitVec.ofNat 64 i

end RowFold

/-- **The constants in the frame**: Barrett's third word at `bo`, the modulus' words at `mo`, weight `b`'s split constants at `so b`, four lanes each. -/
structure CAt (J : RowFold) (bo : Nat) (mo : List Nat) (so : Nat → List (List Nat)) (d : DataMem) : Prop where
  bar : ∀ c < 4, WordAt d (J.B + BitVec.ofNat 64 (bo + 8 * c)) 8 (J.F.barrett 2)
  md : ∀ k < mo.length, ∀ c < 4, WordAt d (J.B + BitVec.ofNat 64 (mo.getD k 0 + 8 * c)) 8 (J.F.modulus k)
  sp : ∀ b < J.N, ∀ k < 3, ∀ m < 3, ∀ c < 4, WordAt d (J.B + BitVec.ofNat 64 (((so b).getD k []).getD m 0 + 8 * c)) 8 (J.F.split (J.E b) k m)

/-- The bytes that a loop changes: the destination, and the frame's bytes `tmp`. -/
def LoopWr (J : RowFold) (tmp : List (Nat × Nat)) (q : BitVec 64) : Prop :=
  InRange J.D 38400 q ∨ ∃ z ∈ tmp, ∃ i, z.1 ≤ i ∧ i < z.2 ∧ q = J.B + BitVec.ofNat 64 i

/-- **Before iteration `i` of a loop** that started at `s0`: RDX counts from `x0`, `4 i` entries are folded. -/
structure KAt (J : RowFold) (x0 : BitVec 64) (tmp : List (Nat × Nat)) (s0 : MachineData) (i : Nat) (d : MachineData) : Prop where
  regs : ∀ r, r ≠ .rdx → reg d r = reg s0 r
  rdx : reg d .rdx = x0 + BitVec.ofNat 64 (32 * i)
  df : d.df = s0.df
  kept : Kept s0.dmem d.dmem
  same : SameOutside s0.dmem d.dmem (LoopWr J tmp)
  out : ∀ k < 3, ∀ e < 4 * i, WordAt d.dmem (J.D + BitVec.ofNat 64 (8 * (1600 * k + e))) 8 (J.out (1600 * k + e))

/-- The frame's bytes that the loop for three other rows uses. -/
def tmp3 : List (Nat × Nat) := [(216, 312), (472, 600)]

end

public section

section
variable {Rd Wr : BitVec 64 → Prop}

/-- **Windows inside windows.** -/
theorem win_sub {d : DataMem} {rs rs' : List (BitVec 64 × Nat)} {ro : List Nat} (h : Win Rd Wr d rs ro)
    (hs : ∀ (i : Nat) (r' : BitVec 64 × Nat), rs'[i]? = some r' → ∃ (r : BitVec 64 × Nat) (o : Nat), rs[i]? = some r ∧ r'.1 = r.1 + BitVec.ofNat 64 o ∧ o + r'.2 ≤ r.2 ∧ 0 < r'.2) : Win Rd Wr d rs' ro := by
  refine ⟨fun r' hr ↦ ?_, fun i r' hi ↦ ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨r, o, h1, h2, h3, h4⟩ := hs i r' hi
    obtain ⟨m, n, rd⟩ := h.each r (List.mem_of_getElem? h1)
    unfold NoWrap at n ⊢
    rw [h2]
    exact ⟨fun j hj ↦ by rw [add_off]; exact m _ (by omega), by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega, fun j hj ↦ by rw [add_off]; exact rd _ (by omega)⟩
  · obtain ⟨r, o, h1, h2, h3, h4⟩ := hs i r' hi
    refine (h.ro i r h1).imp_right fun ⟨w, a⟩ ↦ ⟨fun j hj ↦ by rw [h2, add_off]; exact w _ (by omega), fun j s' hj hs' ↦ ?_⟩
    obtain ⟨s, o', g1, g2, g3, g4⟩ := hs j s' hs'
    have n1 := (h.each r (List.mem_of_getElem? h1)).2.1
    have n2 := (h.each s (List.mem_of_getElem? g1)).2.1
    have ap := a j s hj g1
    unfold NoWrap at n1 n2
    unfold Apart at ap ⊢
    rw [h2, g2, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]
    omega

end

section
variable {J : RowFold}

/-- Word `1600 k + j` of the folded row. -/
theorem out_at {k j : Nat} (hk : k < 3) (hj : j < 1600) : J.out (1600 * k + j) =
    add (ProverAsm.Model.KeccakGkr.Power.get J.L width j) (J.F.reduce4 ((List.range J.N).foldl (fun acc b ↦ PowerField.addSplit acc (add (ProverAsm.Model.KeccakGkr.Power.get J.L width j) (ProverAsm.Model.KeccakGkr.Power.get (J.R b) width j)) (J.F.split (J.E b)))
      fun _ ↦ 0)) k := by
  have h1 : (1600 * k + j) % 1600 = j := by omega
  have h2 : (1600 * k + j) / 1600 = k := by omega
  let f : ℕ → ℕ → ℕ := fun j ↦ add (ProverAsm.Model.KeccakGkr.Power.get J.L width j) (J.F.reduce4 ((List.range J.N).foldl (fun acc b ↦
    PowerField.addSplit acc (add (ProverAsm.Model.KeccakGkr.Power.get J.L width j) (ProverAsm.Model.KeccakGkr.Power.get (J.R b) width j)) (J.F.split (J.E b))) fun _ ↦ 0))
  have e : J.out (1600 * k + j) = if 1600 * k + j < 3 * 1600 then f ((1600 * k + j) % 1600) ((1600 * k + j) / 1600) else 0 := rfl
  rw [e, ite_eq_left (by omega), h1, h2]

/-- **A stored word is the folded row's**, from the check of its term. -/
theorem row_word [Kraken.Labels] {env : Env} {b2 v : Sym} {md l : ℕ → Sym} {r : ℕ → ℕ → Sym} {sp : ℕ → ℕ → ℕ → Sym} {k j : Nat} (hk : k < 3) (hj : j < 1600)
    (hF : ConstsOk env J.F b2 md) (hl : ∀ k < 3, ((l k).eval env).toNat = J.L (1600 * k + j)) (hr : ∀ b < J.N, ∀ k < 3, ((r b k).eval env).toNat = J.R b (1600 * k + j))
    (hsp : ∀ b < J.N, ∀ k < 3, ∀ m < 3, ((sp b k m).eval env).toNat = J.F.split (J.E b) k m) (hc : XorForm.check v (foldS J.N b2 md l r sp k) = true) :
    (v.eval env).toNat = J.out (1600 * k + j) := by
  rw [XorForm.eval_eq_of_check env hc, foldS_toNat (L := ProverAsm.Model.KeccakGkr.Power.get J.L width j) (R := fun b ↦ ProverAsm.Model.KeccakGkr.Power.get (J.R b) width j) (E := J.E) hF
    (fun k hk ↦ (hl k hk).trans (congrArg J.L (by show _ = k * 1600 + j; omega)))
    (fun b hb k hk ↦ (hr b hb k hk).trans (congrArg (J.R b) (by show _ = k * 1600 + j; omega))) hsp hk, out_at hk hj]

/-- A word that the run loads, as a number. -/
theorem load_nat [Kraken.Labels] {env : Env} {r o v : Nat} {b : BitVec 64} (hb : env.base r = b) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 v) :
    ((Sym.load r o 8).eval env).toNat = v := by
  have hv : v < 2 ^ 64 := by rw [← h.2]; exact wordOf_lt_pow _ _ 8
  have e : (Sym.load r o 8).eval env = BitVec.ofNat 64 v := ld hb h
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-! ## The regions -/

theorem regs_at (o n : Nat) : (J.regs o n)[0]? = some (J.B, 1472) ∧ (J.regs o n)[1]? = some (J.lo + BitVec.ofNat 64 o, n) ∧
    (∀ b < J.N, (J.regs o n)[b + 2]? = some (J.rw b + BitVec.ofNat 64 o, n)) ∧ (J.regs o n)[J.N + 2]? = some (J.D + BitVec.ofNat 64 o, n) := by
  refine ⟨rfl, rfl, fun b hb ↦ ?_, ?_⟩ <;>
    simp [RowFold.regs, List.getElem?_append, *]

theorem regs_cases {o n i : Nat} {r : BitVec 64 × Nat} (h : (J.regs o n)[i]? = some r) :
    i = 0 ∧ r = (J.B, 1472) ∨ ∃ a, r = (a + BitVec.ofNat 64 o, n) ∧ ∀ o' n', (J.regs o' n')[i]? = some (a + BitVec.ofNat 64 o', n') := by
  cases i with
  | zero => cases h; exact .inl ⟨rfl, rfl⟩
  | succ i =>
    refine .inr ?_
    simp only [RowFold.regs, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, h1, rfl⟩ := h
    exact ⟨a, rfl, fun o' n' ↦ ⟨a, h1, rfl⟩⟩

variable {Rd Wr : BitVec 64 → Prop}

theorem win_kept {d d' : DataMem} {rs : List (BitVec 64 × Nat)} {ro : List Nat} (h : Win Rd Wr d rs ro) (hk : Kept d d') : Win Rd Wr d' rs ro :=
  ⟨fun r hr ↦ ⟨fun i hi ↦ hk _ ((h.each r hr).1 i hi), (h.each r hr).2⟩, h.ro⟩

/-- The windows of iteration `i`. -/
theorem win_at {d : DataMem} (h : Win Rd Wr d (J.regs 0 38400) (List.range' 1 (J.N + 1))) {i : Nat} (hi : i < 400) :
    Win Rd Wr d (J.regs (32 * i) rowSpan) (List.range' 1 (J.N + 1)) :=
  win_sub h fun j r' hj ↦ by
    rcases regs_cases hj with ⟨rfl, rfl⟩ | ⟨a, rfl, ha⟩
    · exact ⟨_, 0, rfl, (BitVec.add_zero _).symm, Nat.le_refl _, Nat.succ_pos _⟩
    · refine ⟨_, 32 * i, ha 0 38400, by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a], ?_, by show 0 < 25632; decide⟩
      show 32 * i + 25632 ≤ 38400
      omega

/-- The destination is apart from the frame and the rows, the frame from the rows. -/
theorem win_apart {d : DataMem} (h : Win Rd Wr d (J.regs 0 38400) (List.range' 1 (J.N + 1))) :
    NoWrap J.B 1472 ∧ NoWrap J.D 38400 ∧ Apart J.B 1472 J.D 38400 ∧ ∀ a, a = J.lo ∨ (∃ b < J.N, a = J.rw b) → NoWrap a 38400 ∧ Apart a 38400 J.D 38400 ∧ Apart a 38400 J.B 1472 := by
  obtain ⟨g0, g1, g2, g3⟩ := regs_at (J := J) 0 38400
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  simp only [z] at g1 g2 g3
  have n0 := (h.each _ (List.mem_of_getElem? g0)).2.1
  have n3 := (h.each _ (List.mem_of_getElem? g3)).2.1
  have hD := (h.ro _ _ g3).resolve_left (by simp only [List.mem_range'_1]; omega)
  have hB := (h.ro _ _ g0).resolve_left (by simp only [List.mem_range'_1]; omega)
  have sy : ∀ {a b : BitVec 64} {n m : Nat}, Apart a n b m → Apart b m a n := fun h ↦ by unfold Apart at *; omega
  refine ⟨n0, n3, hB.2 _ _ (by omega) g3, fun a ha ↦ ?_⟩
  obtain ⟨j, hj, hjN, gj⟩ : ∃ j, 0 < j ∧ j < J.N + 2 ∧ (J.regs 0 38400)[j]? = some (a, 38400) := by
    rcases ha with rfl | ⟨b, hb, rfl⟩
    · exact ⟨1, by decide, by omega, g1⟩
    · exact ⟨b + 2, by omega, by omega, g2 b hb⟩
  exact ⟨(h.each _ (List.mem_of_getElem? gj)).2.1, sy (hD.2 _ _ (by omega) gj), sy (hB.2 _ _ (by omega) gj)⟩

/-- A byte at `i` of a run that is apart from another is not in the other. -/
theorem not_in {a b : BitVec 64} {n m i : Nat} (h : Apart a n b m) (ha : NoWrap a n) (hb : NoWrap b m) (hi : i < n) : ¬ InRange b m (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha
  rw [Sym.inRange_iff hb, Sym.toNat_add_ofNat _ _ (by omega)]
  unfold Apart at h
  omega

/-! ## A loop's iteration -/

section
variable {d0 : DataMem} (W0 : Win Rd Wr d0 (J.regs 0 38400) (List.range' 1 (J.N + 1))) {x0 : BitVec 64} {tmp : List (Nat × Nat)} {s0 d : MachineData} {i : Nat}
include W0

/-- The rows' words stay. -/
theorem KAt.rows (ht : ∀ z ∈ tmp, z.2 ≤ 1472) (h : KAt J x0 tmp s0 i d) (hr : J.Rows s0.dmem) : J.Rows d.dmem := by
  obtain ⟨nB, nD, aBD, aR⟩ := win_apart W0
  have key : ∀ a, a = J.lo ∨ (∃ b < J.N, a = J.rw b) → ∀ j < 38400, d.dmem.get? (a + BitVec.ofNat 64 j) = s0.dmem.get? (a + BitVec.ofNat 64 j) := fun a ha j hj ↦ by
    obtain ⟨n1, a1, a2⟩ := aR a ha
    refine h.same _ fun hw ↦ ?_
    rcases hw with hw | ⟨z, hz, t, -, h2, e⟩
    · exact not_in a1 n1 nD hj hw
    · refine not_in a2 n1 nB hj ?_
      rw [e]
      exact LibcWitness.inRange_ofNat (by have := ht z hz; omega) (by decide)
  exact ⟨fun j hj ↦ (hr.lo j hj).of_agree fun t ht ↦ by rw [add_off]; exact key _ (.inl rfl) _ (by omega),
    fun b hb j hj ↦ (hr.rw b hb j hj).of_agree fun t ht ↦ by rw [add_off]; exact key _ (.inr ⟨b, hb, rfl⟩) _ (by omega)⟩

/-- A word of the frame off the loop's own bytes stays. -/
theorem KAt.frame (h : KAt J x0 tmp s0 i d) {o v : Nat} (ho : o + 8 ≤ 1472) (hz : ∀ z ∈ tmp, o + 8 ≤ z.1 ∨ z.2 ≤ o) (ht : ∀ z ∈ tmp, z.2 ≤ 1472)
    (hw : WordAt s0.dmem (J.B + BitVec.ofNat 64 o) 8 v) : WordAt d.dmem (J.B + BitVec.ofNat 64 o) 8 v := by
  obtain ⟨nB, nD, aBD, -⟩ := win_apart W0
  refine hw.of_agree fun t ht' ↦ by
    rw [add_off]
    refine h.same _ fun hw ↦ ?_
    rcases hw with hw | ⟨z, hz', u, h1, h2, e⟩
    · exact not_in aBD nB nD (by omega) hw
    · have e := congrArg BitVec.toNat e
      have := hz z hz'
      have := ht z hz'
      unfold NoWrap at nB
      rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
      omega

/-- **What an iteration leaves**, from its stored words. -/
theorem KAt.next [Kraken.Labels] (h : KAt J x0 tmp s0 i d) (hi : i < 400) {ret : BitVec 64} {ro : List Nat}
    (hwf : (wenv d (J.regs (32 * i) rowSpan) ro ret).WFRo) {S : SState} {d' : MachineData} (hm : Match (wenv d (J.regs (32 * i) rowSpan) ro ret) S d')
    (hw : writesWithin S ([(J.N + 2, 0, 32), (J.N + 2, 12800, 12832), (J.N + 2, 25600, 25632)] ++ tmp.map fun z ↦ (0, z.1, z.2)) = true)
    (hf : ∀ k < 3, ∀ c < 4, wrote8 S (J.N + 2) (12800 * k + 8 * c) = true)
    (hv : ∀ k < 3, ∀ c < 4, ((wroteS S (J.N + 2) (12800 * k + 8 * c)).eval (wenv d (J.regs (32 * i) rowSpan) ro ret)).toNat = J.out (1600 * k + (4 * i + c)))
    (ht : ∀ z ∈ tmp, z.2 ≤ 1472) (hregs : ∀ r, r ≠ .rdx → reg d' r = reg d r) (hrdx : reg d' .rdx = reg d .rdx + 32#64) : KAt J x0 tmp s0 (i + 1) d' := by
  obtain ⟨nB, nD, aBD, -⟩ := win_apart W0
  obtain ⟨g0, -, -, g3⟩ := regs_at (J := J) (32 * i) rowSpan
  -- a byte that the iteration changes
  have ch : ∀ q, d'.dmem.get? q ≠ d.dmem.get? q → (∃ k < 3, ∃ u < 32, q = J.D + BitVec.ofNat 64 (12800 * k + 32 * i + u)) ∨
      ∃ z ∈ tmp, ∃ t, z.1 ≤ t ∧ t < z.2 ∧ q = J.B + BitVec.ofNat 64 t := fun q hne ↦ by
    by_contra hc
    refine hne (Win.byte hwf hm hw fun p hp b n hg t h1 h2 e ↦ hc ?_)
    rcases List.mem_append.1 hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hb : b = J.D + BitVec.ofNat 64 (32 * i) := by
        have : p.1 = J.N + 2 := by rcases hp with rfl | rfl | rfl <;> rfl
        rw [this, g3] at hg
        cases hg; rfl
      rw [hb, add_off] at e
      refine .inl ?_
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by decide, t, h2, e.trans (congrArg (J.D + BitVec.ofNat 64 ·) (by omega))⟩
      · exact ⟨1, by decide, t - 12800, by dsimp only at h1 h2; omega, e.trans (congrArg (J.D + BitVec.ofNat 64 ·) (by dsimp only at h1; omega))⟩
      · exact ⟨2, by decide, t - 25600, by dsimp only at h1 h2; omega, e.trans (congrArg (J.D + BitVec.ofNat 64 ·) (by dsimp only at h1; omega))⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      cases hg
      exact .inr ⟨z, hz, t, h1, h2, e⟩
  refine ⟨fun r hr ↦ (hregs r hr).trans (h.regs r hr), ?_, hm.df.trans h.df, fun q hq ↦ hm.kept_ro hwf q (h.kept q hq), fun q hq ↦ ?_, fun k hk e he ↦ ?_⟩
  · rw [hrdx, h.rdx, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · refine (Classical.byContradiction fun hne ↦ ?_ : d'.dmem.get? q = d.dmem.get? q).trans (h.same q hq)
    rcases ch q hne with ⟨k, hk, u, hu, e⟩ | hz
    · exact hq (.inl (e ▸ LibcWitness.inRange_ofNat (by omega) (by decide)))
    · exact hq (.inr hz)
  · by_cases hlt : e < 4 * i
    · refine (h.out k hk e hlt).of_agree fun t ht' ↦ Classical.byContradiction fun hne ↦ ?_
      unfold NoWrap at nB nD
      rcases ch _ hne with ⟨k', hk', u, hu, e'⟩ | ⟨z, hz, t', h1, h2, e'⟩
      · have e' := congrArg BitVec.toNat e'
        rw [add_off, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e'
        omega
      · have := ht z hz
        have e' := congrArg BitVec.toNat e'
        rw [add_off, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e'
        unfold Apart at aBD
        omega
    · obtain ⟨c, rfl⟩ : ∃ c, e = 4 * i + c := ⟨e - 4 * i, by omega⟩
      have hc : c < 4 := by omega
      have hlt' : J.out (1600 * k + (4 * i + c)) < 2 ^ 64 := by rw [← hv k hk c hc]; exact BitVec.isLt _
      have := LibcWitness.wordAt_of_write hm g3 (o := 12800 * k + 8 * c) (n := 8) (by show _ ≤ 25632; omega) (wrote8_at (hf k hk c hc))
        (x := J.out (1600 * k + (4 * i + c))) (by rw [hv k hk c hc]; exact Nat.mod_eq_of_lt (by simpa using hlt'))
      rw [add_off, show 32 * i + (12800 * k + 8 * c) = 8 * (1600 * k + (4 * i + c)) by omega] at this
      exact this

end

/-- **A loop of `n` iterations.** -/
theorem iterate {tr : MachineState → (MachineState → Prop) → Prop} {P : Nat → MachineState → Prop} {n : Nat}
    (h : ∀ i < n, ∀ st, P i st → Eventually tr (P (i + 1)) st) {st : MachineState} (h0 : P 0 st) : ∀ m ≤ n, Eventually tr (P m) st
  | 0, _ => .done _ h0
  | m + 1, hm => eventually_trans _ _ _ _ (iterate h h0 m (by omega)) fun st' h' ↦ h m (by omega) st' h'

/-! ## The loop for one other row -/

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The registers and constants that a loop starts from. -/
structure Start (J : RowFold) (s0 : MachineData) : Prop where
  rsp : rspOf s0 = J.B + 8#64
  rbx : reg s0 .rbx = J.lo
  r11 : reg s0 .r11 = J.D
  rows : J.Rows s0.dmem

/-- Where a loop is before iteration `i`: at its head `h`, or after its last iteration at the row's end. -/
@[expose] def LoopPc (k h i : Nat) (st : MachineState) : Prop := st.pc = Host.addrOf (k + if i = 400 then 132 else h)

omit [Host] in
theorem rowSum (a x y : BitVec 64) : a + (x + y) = a + y + x := by rw [BitVec.add_comm x y, BitVec.add_assoc]

/-- **An iteration for one other row.** -/
theorem loop1_step (hp : Placed code k) (hl : Lift tr Rd Wr) (hN : J.N = 1) {s0 : MachineData} (W : Win Rd Wr s0.dmem (J.regs 0 38400) (List.range' 1 (J.N + 1)))
    (hs : Start J s0) (hax : reg s0 .rax = J.rw 0) (hC : CAt J 568 modO1 (fun _ ↦ split1) s0.dmem)
    (i : Nat) (hi : i < 400) (st : MachineState)
    (h : KAt J 0 [] s0 i st.data ∧ LoopPc k 334 i st ∧ ∀ c < 4, (lane64 (st.data.zmms.get512 .mm12) c).toNat = J.F.modulus 2) :
    Eventually tr (fun st' ↦ KAt J 0 [] s0 (i + 1) st'.data ∧ LoopPc k 334 (i + 1) st' ∧ ∀ c < 4, (lane64 (st'.data.zmms.get512 .mm12) c).toNat = J.F.modulus 2) st := by
  obtain ⟨hK, hpc, h12⟩ := h
  have ht : ∀ z ∈ ([] : List (Nat × Nat)), z.2 ≤ 1472 := fun _ h ↦ absurd h List.not_mem_nil
  have hR := hK.rows W ht hs.rows
  have fr : ∀ {o v : Nat}, o + 8 ≤ 1472 → WordAt s0.dmem (J.B + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (J.B + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hK.frame W ho (fun _ h ↦ absurd h List.not_mem_nil) ht hw
  have W1 := win_at (win_kept W hK.kept) hi
  have eL : J.regs (32 * i) rowSpan = [(J.B, 1472), (J.lo + BitVec.ofNat 64 (32 * i), rowSpan), (J.rw 0 + BitVec.ofNat 64 (32 * i), rowSpan),
      (J.D + BitVec.ofNat 64 (32 * i), rowSpan)] := by rw [RowFold.regs, hN]; rfl
  have eO : List.range' 1 (J.N + 1) = [1, 2] := by rw [hN]; rfl
  have next := fun {S : SState} {d' : MachineData} ↦ hK.next W hi (S := S) (d' := d') (W1.wf (m := st.data) (ret := 0))
  rw [eL, eO] at W1 next
  rw [hN] at next
  let E := wenv st.data [(J.B, 1472), (J.lo + BitVec.ofNat 64 (32 * i), rowSpan), (J.rw 0 + BitVec.ofNat 64 (32 * i), rowSpan),
      (J.D + BitVec.ofNat 64 (32 * i), rowSpan)] [1, 2] 0
  have rx := hK.rdx
  have al : ∀ {r : Reg64} {a : BitVec 64}, r ≠ .rdx → reg s0 r = a → (idxS r .rdx).eval E = a + BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 0 := fun {r a} hr ha ↦ by
    show reg st.data r + reg st.data .rdx = _
    rw [hK.regs r hr, ha, rx]
    exact rowSum _ _ _
  have hm : Match E loop1S st.data := (show Match E loop1B st.data from match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨(hK.regs .rsp (by decide)).trans hs.rsp, trivial⟩ trivial trivial ⟨al (by decide) hs.rbx, al (by decide) hax, al (by decide) hs.r11, trivial⟩).withVReg .mm12
      (vecOk_vreg .mm12)
  have hF : ∀ e < 4, ConstsOk E J.F (constS 568 (e / 2 * 2)) (mod1 e) := fun e he ↦ by
    have hc : e / 2 * 2 < 4 := by omega
    refine ⟨(load_nat (b := J.B) rfl (fr (by omega) (hC.bar _ hc))).symm, fun k hk ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact (load_nat (b := J.B) rfl (fr (by show 376 + 8 * _ + 8 ≤ 1472; omega) (hC.md 0 (by decide) _ hc))).symm
    · exact (load_nat (b := J.B) rfl (fr (by show 344 + 8 * _ + 8 ≤ 1472; omega) (hC.md 1 (by decide) _ hc))).symm
    · exact (h12 _ hc).symm
  have so : ∀ k < 3, ∀ m < 3, (split1.getD k []).getD m 0 + 32 ≤ 1472 := by decide
  have hv : ∀ k < 3, ∀ c < 4, ((wroteS loop1.S0 3 (12800 * k + 8 * c)).eval E).toNat = J.out (1600 * k + (4 * i + c)) := fun k hk c hc ↦ by
    have rows : ∀ {r : Nat} {a : BitVec 64} {f : ℕ → ℕ}, E.base r = a + BitVec.ofNat 64 (32 * i) → (∀ j < 4800, WordAt st.data.dmem (a + BitVec.ofNat 64 (8 * j)) 8 (f j)) →
        ∀ k < 3, ((rowWordS r c k).eval E).toNat = f (1600 * k + (4 * i + c)) := fun {r a f} hb hf k hk ↦ by
      refine load_nat hb ?_
      rw [add_off, show 32 * i + (12800 * k + 8 * c) = 8 * (1600 * k + (4 * i + c)) by omega]
      exact hf _ (by omega)
    refine row_word (b2 := constS 568 (c / 2 * 2)) (md := mod1 c) (l := rowWordS 1 c) (r := fun _ ↦ rowWordS 2 c) (sp := fun _ ↦ splitAt split1 c) hk (by omega) (hF c hc)
      (rows rfl hR.lo) (fun b hb ↦ ?_) (fun b hb k hk m hm ↦ load_nat (b := J.B) rfl (fr (by have := so k hk m hm; omega) (hC.sp b hb k hk m hm c hc)))
      (by rw [hN]; exact fold1_sym k hk c hc)
    obtain rfl : b = 0 := by omega
    exact rows rfl (hR.rw 0 hb)
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.reg .rdx)) (.lit 12800)).eval E = decide (i + 1 = 400) := by
    have e : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (32 * i) := rx.trans (BitVec.zero_add _)
    refine (RowsSums.nv_eq (RowsSums.nv_add (RowsSums.nv_lit 32) e) (RowsSums.nv_lit 12800) (by omega) (by decide)).trans (decide_eq_decide.2 (by omega))
  have post : ∀ {s : MachineState}, Match E loop1.S0 s.data → KAt J 0 [] s0 (i + 1) s.data ∧ ∀ c < 4, (lane64 (s.data.zmms.get512 .mm12) c).toNat = J.F.modulus 2 := fun {s} h1 ↦ by
    refine ⟨next h1 (by exact fold1_writes.2) fold1_writes.1 hv ht (fun r hr ↦ ?_) ?_, fun c hc ↦ ?_⟩
    · by_cases h4 : r = .rsp
      · subst h4
        exact (h1.regs .rsp (.ptr 0 8) loop1_regs.2.1).trans ((hK.regs .rsp (by decide)).trans hs.rsp).symm
      · exact h1.regs r _ (loop1_regs.1 r h4 hr)
    · exact (h1.regs .rdx _ loop1_regs.2.2).trans (BitVec.add_comm _ _)
    · have e := h1.vregs .mm12 _ mm12_kept.1 c (by show 64 * c < 512; omega)
      rw [e, ← h12 c hc]
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rfl
  have pc0 : st.pc = Host.addrOf (k + 334) := by rw [hpc, ite_eq_right (by omega)]
  refine Win.walk hl hp loop1 (ret := 0) W1 pc0 hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, trivial⟩
  · have hne : ¬ i + 1 = 400 := of_decide_eq_true ((RowsSums.nv_not hex).symm.trans c1.1)
    exact ⟨(post h1).1, by unfold LoopPc; rw [ite_eq_right hne]; exact h3, (post h1).2⟩
  · have he : i + 1 = 400 := Classical.not_not.1 (of_decide_eq_false ((RowsSums.nv_not hex).symm.trans c1.1))
    exact ⟨(post h1).1, by unfold LoopPc; rw [ite_eq_left he]; exact h3, (post h1).2⟩

/-- **An iteration for three other rows.** -/
theorem loop3_step (hp : Placed code k) (hl : Lift tr Rd Wr) (hN : J.N = 3) {s0 : MachineData} (W : Win Rd Wr s0.dmem (J.regs 0 38400) (List.range' 1 (J.N + 1)))
    (hs : Start J s0) (h8 : reg s0 .r8 = J.rw 0) (h10 : reg s0 .r10 = J.rw 1) (hax : reg s0 .rax = J.rw 2)
    (hC : CAt J 440 modO3 (fun b ↦ split3.getD b []) s0.dmem)
    (i : Nat) (hi : i < 400) (st : MachineState)
    (h : KAt J (-12800#64) tmp3 s0 i st.data ∧ LoopPc k 626 i st) :
    Eventually tr (fun st' ↦ KAt J (-12800#64) tmp3 s0 (i + 1) st'.data ∧ LoopPc k 626 (i + 1) st') st := by
  obtain ⟨hK, hpc⟩ := h
  have ht : ∀ z ∈ tmp3, z.2 ≤ 1472 := by decide
  have hR := hK.rows W ht hs.rows
  have fr : ∀ {o v : Nat}, o + 8 ≤ 1472 → (∀ z ∈ tmp3, o + 8 ≤ z.1 ∨ z.2 ≤ o) → WordAt s0.dmem (J.B + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (J.B + BitVec.ofNat 64 o) 8 v := fun ho hz hw ↦
    hK.frame W ho hz ht hw
  have W1 := win_at (win_kept W hK.kept) hi
  have eL : J.regs (32 * i) rowSpan = [(J.B, 1472), (J.lo + BitVec.ofNat 64 (32 * i), rowSpan), (J.rw 0 + BitVec.ofNat 64 (32 * i), rowSpan),
      (J.rw 1 + BitVec.ofNat 64 (32 * i), rowSpan), (J.rw 2 + BitVec.ofNat 64 (32 * i), rowSpan), (J.D + BitVec.ofNat 64 (32 * i), rowSpan)] := by rw [RowFold.regs, hN]; rfl
  have eO : List.range' 1 (J.N + 1) = [1, 2, 3, 4] := by rw [hN]; rfl
  have next := fun {S : SState} {d' : MachineData} ↦ hK.next W hi (S := S) (d' := d') (W1.wf (m := st.data) (ret := 0))
  rw [eL, eO] at W1 next
  rw [hN] at next
  let E := wenv st.data [(J.B, 1472), (J.lo + BitVec.ofNat 64 (32 * i), rowSpan), (J.rw 0 + BitVec.ofNat 64 (32 * i), rowSpan),
      (J.rw 1 + BitVec.ofNat 64 (32 * i), rowSpan), (J.rw 2 + BitVec.ofNat 64 (32 * i), rowSpan), (J.D + BitVec.ofNat 64 (32 * i), rowSpan)] [1, 2, 3, 4] 0
  have rx := hK.rdx
  have al : ∀ {r : Reg64} {a : BitVec 64}, r ≠ .rdx → reg s0 r = a → (idxS r .rdx).eval E = a + BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 (-12800) := fun {r a} hr ha ↦ by
    show reg st.data r + reg st.data .rdx = _
    rw [hK.regs r hr, ha, rx]
    exact rowSum _ _ _
  have hm : Match E loop3S st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨(hK.regs .rsp (by decide)).trans hs.rsp, trivial⟩ trivial trivial
    ⟨al (by decide) hs.rbx, al (by decide) h8, al (by decide) h10, al (by decide) hax, al (by decide) hs.r11, trivial⟩
  have hF : ∀ e < 4, ConstsOk E J.F (constS 440 (e / 2 * 2)) (mod3 e) := fun e he ↦ by
    have hc : e / 2 * 2 < 4 := by omega
    have mo : ∀ k < 3, 600 ≤ modO3.getD k 0 ∧ modO3.getD k 0 + 32 ≤ 1472 := by decide
    have hz : ∀ {o : Nat}, 600 ≤ o → ∀ z ∈ tmp3, o + 8 ≤ z.1 ∨ z.2 ≤ o := fun {o} ho z hz ↦ by
      simp only [tmp3, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> (dsimp only; omega)
    refine ⟨(load_nat (b := J.B) rfl (fr (by omega) (fun z hz ↦ ?_) (hC.bar _ hc))).symm, fun k hk ↦ ?_⟩
    · simp only [tmp3, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> (dsimp only; omega)
    · have := mo k hk
      exact (load_nat (b := J.B) rfl (fr (by omega) (hz (by omega)) (hC.md k hk _ hc))).symm
  have so : ∀ b < 3, ∀ k < 3, ∀ m < 3, let o := ((split3.getD b []).getD k []).getD m 0; o + 32 ≤ 1472 ∧ ∀ z ∈ tmp3, o + 32 ≤ z.1 ∨ z.2 ≤ o := by decide
  have hv : ∀ k < 3, ∀ c < 4, ((wroteS loop3.S0 5 (12800 * k + 8 * c)).eval E).toNat = J.out (1600 * k + (4 * i + c)) := fun k hk c hc ↦ by
    have rows : ∀ {r : Nat} {a : BitVec 64} {f : ℕ → ℕ}, E.base r = a + BitVec.ofNat 64 (32 * i) → (∀ j < 4800, WordAt st.data.dmem (a + BitVec.ofNat 64 (8 * j)) 8 (f j)) →
        ∀ k < 3, ((rowWordS r c k).eval E).toNat = f (1600 * k + (4 * i + c)) := fun {r a f} hb hf k hk ↦ by
      refine load_nat hb ?_
      rw [add_off, show 32 * i + (12800 * k + 8 * c) = 8 * (1600 * k + (4 * i + c)) by omega]
      exact hf _ (by omega)
    refine row_word (b2 := constS 440 (c / 2 * 2)) (md := mod3 c) (l := rowWordS 1 c) (r := fun b ↦ rowWordS (b + 2) c) (sp := fun b ↦ splitAt (split3.getD b []) c) hk
      (by omega) (hF c hc) (rows rfl hR.lo) (fun b hb ↦ ?_) (fun b hb k hk m hm ↦ ?_) (by rw [hN]; exact fold3_sym k hk c hc)
    · rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
      · exact rows rfl (hR.rw 0 hb)
      · exact rows rfl (hR.rw 1 hb)
      · exact rows rfl (hR.rw 2 hb)
    · obtain ⟨o1, o2⟩ := so b (by omega) k hk m hm
      exact load_nat (b := J.B) rfl (fr (by omega) (fun z hz ↦ by have := o2 z hz; omega) (hC.sp b hb k hk m hm c hc))
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.reg .rdx)) (.lit 0)).eval E = decide (i + 1 = 400) := by
    have e : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (18446744073709538816 + 32 * i) := rx.trans (BitVec.ofNat_add _ _).symm
    have e2 := RowsSums.nv_add (RowsSums.nv_lit (E := E) 32) e
    show ((Sym.bin .add .W64 (.lit 32) (.reg .rdx)).eval E == BitVec.ofNat 64 0) = _
    rw [e2, beq_eq_decide]
    refine decide_eq_decide.2 ⟨fun h' ↦ ?_, fun h' ↦ BitVec.eq_of_toNat_eq ?_⟩
    · have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  have post : ∀ {s : MachineState}, Match E loop3.S0 s.data → KAt J (-12800#64) tmp3 s0 (i + 1) s.data := fun {s} h1 ↦ by
    refine next h1 (by exact fold3_writes.2) fold3_writes.1 hv ht (fun r hr ↦ ?_) ?_
    · by_cases h4 : r = .rsp
      · subst h4
        exact (h1.regs .rsp (.ptr 0 8) loop3_regs.2.1).trans ((hK.regs .rsp (by decide)).trans hs.rsp).symm
      · exact h1.regs r _ (loop3_regs.1 r h4 hr)
    · exact (h1.regs .rdx _ loop3_regs.2.2).trans (BitVec.add_comm _ _)
  have pc0 : st.pc = Host.addrOf (k + 626) := by rw [hpc, ite_eq_right (by omega)]
  refine Win.walk hl hp loop3 (ret := 0) W1 pc0 hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, trivial⟩
  · have hne : ¬ i + 1 = 400 := of_decide_eq_true ((RowsSums.nv_not hex).symm.trans c1.1)
    exact ⟨post h1, by unfold LoopPc; rw [ite_eq_right hne]; exact h3⟩
  · have he : i + 1 = 400 := Classical.not_not.1 (of_decide_eq_false ((RowsSums.nv_not hex).symm.trans c1.1))
    exact ⟨post h1, by unfold LoopPc; rw [ite_eq_left he]; exact h3⟩

end

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
