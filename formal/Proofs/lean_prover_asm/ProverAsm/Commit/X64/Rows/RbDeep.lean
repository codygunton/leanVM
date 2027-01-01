module

public import ProverAsm.Commit.X64.Rows.RbPartsGrow
public import ProverAsm.Commit.X64.Rows.RbLink
public import ProverAsm.Commit.X64.Rows.DeepJob
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the job of the last dispatch (2024)

Each part is a run of positions in one sub-block. The `i`-th part's sub-block is the `i`-th of those that the code rebuilt
(`runs_subs`), and the deep layers of the rows built are the codeword's rows (`rebuilt_row`). `builtJob` is the job, in
tag 1's terms; `builtJob_rows` says that its output is the rows of the codeword.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.BuiltRows (Part BrArgs)
open ProverX64V3Clmul.Ntt.GatheredRun (lanesOf)

set_option Elab.async false

@[expose] public section

/-- The plan of the codeword. -/
abbrev planOf (N start deep maxG n : Nat) : Plan :=
  { logD := N, numNtts := n, start := start, deepStart := deep, maxG := maxG }

/-- **The job of the dispatch at 2024.** The words of the frame are at the offsets of `Tag2.capW` and `Tag2.jobW`; the rows
built are at `bt`, `tot` words, and `val` is what they hold. -/
def builtJob [Kraken.Labels] (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (val : Nat → Nat → K) (tot : Nat)
    (bt ev tb out pl pt : BitVec 64) (parts : List (Nat × Nat)) : BrArgs :=
  let fb := rspOf m0 - BitVec.ofNat 64 608
  { v := .built
    dim := N
    deep := deep
    lanes := n
    env := off fb 96
    e := off fb 248
    view := off fb 152
    clp := off fb 144
    cl := off fb 496
    aLog := off fb 104
    aLanes := off fb 240
    b := off fb 376
    s := off fb 224
    vec := off fb 264
    aSub := off fb 552
    aDim := off fb 352
    aDeep := off fb 368
    aNum := off fb 360
    parts := pt
    cnt := parts.length
    part := fun i => deepPart m0 N deep n ps out pl (parts.getD i (0, 0))
    ntt := reg m0 .rsi
    ev := ev
    tb := tb
    src := bt
    srcLen := tot
    ys := fun i => (List.range (n * 2 ^ (N - deep))).map fun j => val (i * 2 ^ (N - deep) + j / n) (j % n) }

end

public section

/-! ## The sub-blocks of the parts -/

theorem keys_snoc (ps : List Nat) (ls i : Nat) :
    (List.range (i + 1)).map (keyAt ps ls) = (List.range i).map (keyAt ps ls) ++ [keyAt ps ls i] := by
  rw [List.range_succ, List.map_append]; rfl

theorem runs_keys {ps : List Nat} {ls i : Nat} {parts : List (Nat × Nat)} (h : RunsTo ps ls i parts) :
    dedupConsec ((List.range i).map (keyAt ps ls)) = parts.map (fun p => keyAt ps ls p.1) ∧
      (0 < i → i < ps.length → keyAt ps ls i ≠ keyAt ps ls (i - 1)) := by
  induction h with
  | nil => exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
  | @snoc i r parts hp hr ih =>
    have hpos := hr.pos
    have hle := hr.le
    have key : ∀ t, t + 1 ≤ r → dedupConsec ((List.range (i + (t + 1))).map (keyAt ps ls)) =
        parts.map (fun p => keyAt ps ls p.1) ++ [keyAt ps ls i] := by
      intro t
      induction t with
      | zero =>
        intro _
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · have h1 := ih.1
          have h2 : parts.map (fun p => keyAt ps ls p.1) = [] := h1.symm
          rw [h2]
          rfl
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have hne := ih.2 hi (by omega)
          rw [Nat.add_sub_cancel] at hne
          rw [show j + 1 + (0 + 1) = j + 1 + 1 from rfl, keys_snoc, keys_snoc, List.append_assoc]
          show dedupConsec (_ ++ [_, _]) = _
          rw [dedupConsec_snoc, ite_eq_right hne, ← keys_snoc, ih.1]
      | succ t iht =>
        intro ht
        have h1 := iht (by omega)
        have e1 : keyAt ps ls (i + (t + 1)) = keyAt ps ls (i + t) :=
          (hr.same (t + 1) (by omega)).trans (hr.same t (by omega)).symm
        rw [show i + (t + 1 + 1) = i + t + 1 + 1 by omega, keys_snoc, keys_snoc, List.append_assoc]
        show dedupConsec (_ ++ [_, _]) = _
        rw [dedupConsec_snoc, ite_eq_left (by rw [show i + t + 1 = i + (t + 1) by omega]; exact e1), ← keys_snoc]
        exact h1
    refine ⟨?_, fun _ hlt => ?_⟩
    · have h := key (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at h
      rw [h, List.map_append]
      rfl
    · have h1 := hr.stop hlt
      have h2 := hr.same (r - 1) (by omega)
      rw [show i + (r - 1) = i + r - 1 by omega] at h2
      rw [h2]
      exact h1

/-- **The sub-blocks are those of the parts**, in order. -/
theorem runs_subs {ps : List Nat} {ls : Nat} {parts : List (Nat × Nat)} (h : RunsTo ps ls ps.length parts) :
    subsOf ps ls = parts.map fun p => keyAt ps ls p.1 := by
  rw [← (runs_keys h).1]
  show dedupConsec (ps.map (· / 2 ^ ls)) = _
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < ps.length := by simpa using h1
  simp [keyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## The rows built -/

section
variable {N start deep maxG nl n : Nat} {msg : List K} {lane : Nat → Array K}

/-- **The gathered pass's state is the rows before the deep layers.** -/
theorem rebuildG_eq (hs : start ≤ deep) (hd : deep ≤ N) (hN : N ≤ 63)
    (hl : ∀ t, lane t = laneMsg msg nl n (2 ^ (N - start)) t) {q : Nat} (hq : q < 2 ^ N) (l : Nat) :
    rebuildG (planOf N start deep maxG n) msg.toArray nl q l =
      beforeDeepAt N start deep lane q l := by
  rw [ProverAsm.Contract.Commit.Equiv.beforeDeepAt_eq N start deep hs hd hN lane q l hq, rebuildG]
  show layers _ N start (deep - start) (fun q l => laneWord msg.toArray nl (2 ^ (N - start)) n (q % 2 ^ (N - start)) l) q l = _
  rw [ProverAsm.Contract.Commit.Equiv.lanesBuf_eq _ _ _ _ (Nat.two_pow_pos _)]
  have e : (fun q l => (laneMsg msg.toArray.toList nl n (2 ^ (N - start)) l).getD (q % 2 ^ (N - start)) 0) =
      fun q l => (lane l).getD (q % 2 ^ (N - start)) 0 := funext fun q => funext fun l => by rw [hl]
  rw [e]

/-- **A row of the rows built, after the deep layers.** -/
theorem rebuilt_row (hs : start ≤ deep) (hd : deep ≤ N) (hN : N ≤ 63)
    (hl : ∀ t, lane t = laneMsg msg nl n (2 ^ (N - start)) t) {subs : List Nat} {i blk : Nat}
    (hb : blk < 2 ^ deep) (hsub : subs.getD i 0 = blk) {ys : List K}
    (hys : ∀ j < n * 2 ^ (N - deep), ys.getD j 0 = rebuildT (planOf N start deep maxG n) msg.toArray nl subs (i * 2 ^ (N - deep) + j / n) (j % n))
    {r l : Nat} (hr : r < 2 ^ (N - deep)) (hln : l < n) :
    layers (AdditiveNtt.standard N).twiddle N deep (N - deep)
      (fun q l => lanesOf n ys (q - blk * 2 ^ (N - deep)) l) (blk * 2 ^ (N - deep) + r) l =
      codewordAt N start lane (blk * 2 ^ (N - deep) + r) l := by
  have hpow : 2 ^ deep * 2 ^ (N - deep) = 2 ^ N := by rw [← Nat.pow_add]; congr 1; omega
  have hn : 0 < n := by omega
  have hbl : (blk + 1) * 2 ^ (N - deep) ≤ 2 ^ N := by rw [← hpow]; exact Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul] at hbl
  -- the rows of the whole domain, one after the other
  have hx : ∀ q < 2 ^ N, ∀ l < n, ((List.range (n * 2 ^ N)).map fun j => beforeDeepAt N start deep lane (j / n) (j % n)).getD
      (q * n + l) 0 = beforeDeepAt N start deep lane q l := fun q hq l hl => by
    have hlt : q * n + l < n * 2 ^ N := by
      have h1 : (q + 1) * n ≤ 2 ^ N * n := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [Nat.mul_comm n]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    show beforeDeepAt N start deep lane ((q * n + l) / n) ((q * n + l) % n) = _
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  refine finished_row (e := N) (xs := (List.range (n * 2 ^ N)).map fun j => beforeDeepAt N start deep lane (j / n) (j % n))
    hs hd hN (fun q hq l hl => ?_) (Nat.sub_le _ _) (by simp) (fun j hj => ?_) hb hr hln
  · rw [List.length_map, List.length_range, Nat.mod_eq_of_lt ?_]
    · exact hx q hq l hl
    · have h1 : (q + 1) * n ≤ 2 ^ N * n := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [Nat.mul_comm n]
      omega
  · have hjd : j / n < 2 ^ (N - deep) := Nat.div_lt_of_lt_mul hj
    have hjm : j % n < n := Nat.mod_lt _ hn
    have hlt : blk * (n * 2 ^ (N - deep)) < n * 2 ^ N := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos (N - deep); omega) hn
    rw [hys j hj, List.length_map, List.length_range, Nat.mod_eq_of_lt hlt]
    have e : blk * (n * 2 ^ (N - deep)) + j = (blk * 2 ^ (N - deep) + j / n) * n + j % n := by
      rw [Nat.add_mul, Nat.add_assoc, show j / n * n + j % n = j by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _]
      congr 1
      rw [Nat.mul_assoc, Nat.mul_comm n]
    rw [e, hx _ (by omega) _ hjm, ← rebuildG_eq (maxG := maxG) hs hd hN hl (by omega)]
    show rebuildG _ _ _ (subs.getD ((i * 2 ^ (N - deep) + j / n) / 2 ^ (N - deep)) 0 * 2 ^ (N - deep) +
      (i * 2 ^ (N - deep) + j / n) % 2 ^ (N - deep)) _ = _
    rw [Nat.mul_comm i, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hjd, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hjd, hsub]

end

/-! ## The job -/

section
variable [Host] {rt : Runtime} {S N start deep maxG nl n tot : Nat} {σ0 : RtState} {msg : List K} {ps : List Nat}
  {lane : Nat → Array K} {xs : List K} {w ev tb out pl pt bt : BitVec 64} {m0 : MachineData} {parts : List (Nat × Nat)}
  {val : Nat → Nat → K}

/-- What a position's part says of it. -/
theorem built_pos (hW : ArmPre rt S σ0 N n ps xs w m0) (hdN : deep ≤ N) (hr : RunsTo ps (N - deep) ps.length parts)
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
  · rw [← hk, keyAt, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show deep + (N - deep) = N by omega]
    exact hq
  · rw [← hk, keyAt, Nat.mul_comm]
    exact Nat.div_add_mod _ _

omit [Host] in
theorem builtJob_part [Kraken.Labels] {i : Nat} (hi : i < parts.length) :
    (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).part i = deepPart m0 N deep n ps out pl parts[i] := by
  show deepPart m0 N deep n ps out pl (parts.getD i (0, 0)) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **The row that task `i` writes for its position `j` is the codeword's.** -/
theorem builtJob_row (hW : ArmPre rt S σ0 N n ps xs w m0) (hs : start ≤ deep) (hdN : deep ≤ N) (hN : N ≤ 63)
    (hl : ∀ t, lane t = laneMsg msg nl n (2 ^ (N - start)) t) (hr : RunsTo ps (N - deep) ps.length parts)
    (hval : ∀ r l, val r l = rebuildT (planOf N start deep maxG n) msg.toArray nl (subsOf ps (N - deep)) r l)
    {i : Nat} (hi : i < parts.length) {j : Nat} (hj : j < parts[i].2) {l : Nat} (hln : l < n) :
    (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).row i (ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep)) l =
      codewordAt N start lane (ps.getD (parts[i].1 + j) 0) l := by
  obtain ⟨-, -, hb, he⟩ := built_pos hW hdN hr hi hj
  have hsub : (subsOf ps (N - deep)).getD i 0 = keyAt ps (N - deep) parts[i].1 := by
    rw [runs_subs hr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have h := rebuilt_row (maxG := maxG) (ys := (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).ys i) (l := l) hs hdN hN hl hb hsub
    (fun j hj => by
      show ((List.range (n * 2 ^ (N - deep))).map _).getD j 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      exact hval _ _) (Nat.mod_lt (ps.getD (parts[i].1 + j) 0) (Nat.two_pow_pos (N - deep))) hln
  rw [he] at h
  rw [← h]
  show layers _ N deep (N - deep) (fun q l => lanesOf n _ (q - ((builtJob m0 N deep n ps val tot bt ev tb out pl pt
    parts).part i).blk * 2 ^ (N - deep)) l) (((builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).part i).blk *
      2 ^ (N - deep) + _) l = _
  rw [builtJob_part hi]
  show layers _ N deep (N - deep) (fun q l => lanesOf n _ (q - keyAt ps (N - deep) parts[i].1 * 2 ^ (N - deep)) l)
    (keyAt ps (N - deep) parts[i].1 * 2 ^ (N - deep) + _) l = _
  rw [he]
  rfl

/-- **The output, if every task's rows are in it**: row `t` of the output is the codeword's row of position `t`. -/
theorem builtJob_rows (hW : ArmPre rt S σ0 N n ps xs w m0) (hs : start ≤ deep) (hdN : deep ≤ N) (hN : N ≤ 63)
    (hl : ∀ t, lane t = laneMsg msg nl n (2 ^ (N - start)) t) (hr : RunsTo ps (N - deep) ps.length parts)
    (hval : ∀ r l, val r l = rebuildT (planOf N start deep maxG n) msg.toArray nl (subsOf ps (N - deep)) r l)
    {d : DataMem} (hg : ∀ i < parts.length, (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).Good i d) :
    ∀ t < ps.length, ∀ l < n,
      BytesAt d (off out (8 * (t * n + l))) (codewordAt N start lane (ps.getD t 0) l).toBytes := by
  intro t ht l hln
  obtain ⟨i, hi, j, hj, rfl⟩ := hr.cover t ht
  have hG := hg i hi
  unfold BrArgs.Good at hG
  have h := hG j (by rw [builtJob_part hi]; simpa [deepPart] using hj) l hln
  have hlv : ((builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).part i).live[j]'(by
      rw [builtJob_part hi]; simpa [deepPart] using hj) = ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep) := by
    simp [builtJob_part hi, deepPart]
  rw [hlv, builtJob_row hW hs hdN hN hl hr hval hi hj hln, builtJob_part hi] at h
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
theorem builtJob_shape (hW : ArmPre rt S σ0 N n ps xs w m0) (hdN : deep ≤ N) (hN : N ≤ 63) (hN0 : 0 < N)
    (hfit : n * 2 ^ N < 2 ^ 60) (hsort : ps.Pairwise (· ≤ ·))
    (hr : RunsTo ps (N - deep) ps.length parts) (ht : tot = parts.length * (n * 2 ^ (N - deep))) (ht60 : tot < 2 ^ 60)
    (hb0 : bt ≠ 0) (hbt : bt.toNat + 8 * tot ≤ 2 ^ 64) (hpl0 : pl ≠ 0)
    (hpl : pl.toNat + 8 * ps.length ≤ 2 ^ 64) (hcnt58 : parts.length < 2 ^ 58) :
    (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).Shape := by
  have hn0 := hW.n0
  have hwp : 0 < bt.toNat := Nat.pos_of_ne_zero fun h => hb0 (BitVec.eq_of_toNat_eq h)
  have hplp : 0 < pl.toNat := Nat.pos_of_ne_zero fun h => hpl0 (BitVec.eq_of_toNat_eq h)
  have hne : ∀ {a : BitVec 64} {o : Nat}, 0 < a.toNat → a.toNat + o < 2 ^ 64 → off a o ≠ 0 := fun h0 h h' => by
    have h' := congrArg BitVec.toNat h'
    rw [off, toNat_add_ofNat _ _ h, show (0 : BitVec 64).toNat = 0 from rfl] at h'
    omega
  refine ⟨hdN, hN, hN0, hn0, by show n * 2 ^ N ≤ _; omega, by show tot ≤ _; omega, hcnt58, fun i hi => ?_⟩
  have hi : i < parts.length := hi
  have hm := hr.mem _ (List.getElem_mem hi)
  obtain ⟨h1, -, hb, -⟩ := built_pos hW hdN hr hi hm.pos
  have hwpos : 0 < n * 2 ^ (N - deep) := Nat.mul_pos hn0 (Nat.two_pow_pos _)
  have hsrc : i * (n * 2 ^ (N - deep)) + n * 2 ^ (N - deep) ≤ tot := by
    have h := Nat.mul_le_mul_right (n * 2 ^ (N - deep)) hi
    rw [Nat.succ_mul] at h
    omega
  have hmle := hm.le
  have hsn : (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).srcAt i ≠ 0 := by
    show off bt (8 * (i * (n * 2 ^ (N - deep)))) ≠ 0
    exact hne hwp (by omega)
  have hys : ((builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).ys i).length = n * 2 ^ (N - deep) := by
    show ((List.range (n * 2 ^ (N - deep))).map _).length = _
    rw [List.length_map, List.length_range]
  constructor
  all_goals first
    | exact hsn
    | exact hsrc
    | exact hys
    | (rw [builtJob_part hi])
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
    obtain ⟨ha1, -, -, ha4⟩ := built_pos hW hdN hr hi (List.mem_range.mp ha)
    obtain ⟨hb1, -, -, hb4⟩ := built_pos hW hdN hr hi (List.mem_range.mp hb)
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

#guard_axioms runs_subs
#guard_axioms rebuilt_row
#guard_axioms builtJob_rows
#guard_axioms builtJob_shape

end

end ProverAsm.Commit.X64.Rows
