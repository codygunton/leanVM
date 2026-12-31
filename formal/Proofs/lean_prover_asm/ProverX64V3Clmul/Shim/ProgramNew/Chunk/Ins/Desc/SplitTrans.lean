module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitCall

/-!
# A full leaf's split: the steps between its cuts

Generic in the key's index `i`, each step takes its walk and the walk's checks:

- `step_sb`: `SB i` to `C1 i` (the new node's `parent` and length, its keys' `memcpy`);
- `step_c1`: `C1 i` to `C2 i` (its values' `memcpy`);
- `step_c2m`, `step_c2e`: `C2 i` to `M1 i` (the leaf's length, the key's half's keys' `memmove`), or
  to `E i` when the key goes last in its half;
- `step_m1`: `M1 i` to `M2 i` (the values' `memmove`); `step_m2`: `M2 i` to `E i`.

`walk_keep`, `copy_keep`: a node's bytes outside what the walk wrote, or the call copied, are kept.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-! ## The split's numbers -/

theorem split_nums {i : Nat} (hi : i ≤ 11) :
    4 ≤ smid i ∧ smid i ≤ 6 ∧ sidx i ≤ sxlen i ∧ sxlen i ≤ 6 ∧
      sxlen i = (if sgt i then 10 - smid i else smid i) ∧ (sxr i = 11 ∨ sxr i = 12) ∧
      (sxr i = 12 ↔ sgt i = true) := by
  interval_cases i <;> decide

/-! ## Bytes -/

/-- Offsets within a node's block are injective. -/
theorem off_inj {b : BitVec 64} {t t' : Nat} (hlt : b.toNat + 368 < 2 ^ 64) (ht : t < 368)
    (ht' : t' < 368) (h : b + BitVec.ofNat 64 t = b + BitVec.ofNat 64 t') : t = t' := by
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- The walk's ranges in region `rr` lie within `ws`. -/
def limIn (lim : List (Nat × Nat × Nat)) (rr : Nat) (ws : List (Nat × Nat)) : Bool :=
  lim.all fun q => q.1 != rr || ws.any fun p => decide (p.1 ≤ q.2.1) && decide (q.2.2 ≤ p.2)

/-- An offset within one of the ranges. -/
def InWs (ws : List (Nat × Nat)) (t : Nat) : Prop := ∃ p ∈ ws, p.1 ≤ t ∧ t < p.2

/-- Bytes a walk wrote, a known value's. -/
theorem wrote_bytes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rr : Nat} {b : BitVec 64} {n o len : Nat} {v : Sym} (hb : env.regions[rr]? = some (b, n))
    (hon : o + len ≤ n) (hw : ∀ t < len, findWrite rr (o + t) S.mem = some (v, t)) :
    ∀ t < len, m.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 t) =
      some (byteOf (v.eval env) t) := by
  intro t ht
  rw [Repr.addr_add, hm.mem rr b n hb (o + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- A `usize` a walk wrote, of literal value. -/
theorem wrote_usize [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rr : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[rr]? = some (b, n))
    (hon : o + 8 ≤ n) (hv : v < 2 ^ 64)
    (hw : ∀ t < 8, findWrite rr (o + t) S.mem = some (.lit v, t)) :
    UsizeAt m.dmem (off b o) v := by
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (wrote_bytes hm hb hon hw)
  rwa [show (Sym.lit v).eval env = BitVec.ofNat 64 v from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv] at this

/-- A 2-byte length a walk wrote, of literal value. -/
theorem wrote_len [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rr : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[rr]? = some (b, n))
    (hon : o + 2 ≤ n) (hv : v < 2 ^ 16)
    (hw : ∀ t < 2, findWrite rr (o + t) S.mem = some (.lit v, t)) :
    WordAt m.dmem (off b o) 2 v :=
  wordAt_of_bytes (by omega) (by omega) (wrote_bytes hm hb hon hw)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The two node blocks of distinct regions are apart. -/
theorem nb_apart {cj w : Nat} {ns : List FNode} {n : FNode} {g : Nat → BitVec 64}
    {d : MachineData} (h : SCtx rt r cj w ns n g d) {r1 r2 : Nat} (h1 : r1 = 11 ∨ r1 = 12)
    (h2 : r2 = 11 ∨ r2 = 12) (hne : r1 ≠ r2) : Apart (nbase r1 g) 368 (nbase r2 g) 368 := by
  have hap := sctx_apart h
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · exact hap
  · exact ProverAsm.Bus.X64.BTree.apart_symm hap
  · exact absurd rfl hne

/-- **A node's bytes the walk did not write** are kept. -/
theorem walk_keep (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2} (hsA : SCut A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) {cj w : Nat} {ns : List FNode} {n : FNode}
    (hctx : SCtx rt r cj w ns n g st.data) {lim : List (Nat × Nat × Nat)} (hl : LimOk lim = true)
    {d1 : DataMem} (hs : SameOutside st.data.dmem d1 (InLim (A.envAt r.k g st.data) lim))
    {rr : Nat} (hrr : rr = 11 ∨ rr = 12) {ws : List (Nat × Nat)} (hin : limIn lim rr ws = true)
    {t : Nat} (ht : t < 368) (hnw : ¬InWs ws t) :
    d1.get? (nbase rr g + BitVec.ofNat 64 t) = st.data.dmem.get? (nbase rr g + BitVec.ofNat 64 t) := by
  have hN := sctx_node hr hctx (nbase_mem hrr g)
  dsimp only at hN
  refine hs _ fun h => ?_
  rcases lim_cases hr hS hsA hA hl h with hsc | ⟨q, hq, h1112, hle, hq1⟩
  · exact hN.2.2.2.2.2 t ht hsc
  · obtain ⟨q1, q2, q3⟩ := q
    simp only at h1112 hle
    have hN1 := sctx_node hr hctx (nbase_mem h1112 g)
    dsimp only at hN1
    obtain ⟨t', h1, h2, he⟩ := inLim_node (hsA.base_nb h1112) hN1.2.2.2.1 hq1 hle
    by_cases hqr : q1 = rr
    · subst hqr
      have htt := off_inj hN.2.2.2.1 ht (by omega) he
      subst htt
      have := List.all_eq_true.mp hin _ hq
      simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at this
      obtain ⟨p, hp, hp1, hp2⟩ := this
      exact hnw ⟨p, hp, by omega, by omega⟩
    · exact not_inRange_of_apart hN.2.2.1 hN1.2.2.1 (nb_apart hctx hrr h1112 (Ne.symm hqr)) ht
        (by rw [he]; exact Err.inRange_self hN1.2.2.1 (by omega))

/-- **A node's bytes outside a copy's destination** are kept. -/
theorem copy_keep {cj w : Nat} (hr : r.Ok rt S) {ns : List FNode} {n : FNode} {g : Nat → BitVec 64}
    {d : MachineData} (hctx : SCtx rt r cj w ns n g d) {rD oD N : Nat} (hrD : rD = 11 ∨ rD = 12)
    (hoD : oD + N ≤ 368) {d1 d2 : DataMem}
    (hs : SameOutside d1 d2 (fun a => InRange (nbase rD g + BitVec.ofNat 64 oD) N a ∨
      scratchRet r.m0 S a))
    {rr : Nat} (hrr : rr = 11 ∨ rr = 12) {t : Nat} (ht : t < 368)
    (hout : rr ≠ rD ∨ t < oD ∨ oD + N ≤ t) :
    d2.get? (nbase rr g + BitVec.ofNat 64 t) = d1.get? (nbase rr g + BitVec.ofNat 64 t) := by
  have hN := sctx_node hr hctx (nbase_mem hrr g)
  have hD := sctx_node hr hctx (nbase_mem hrD g)
  dsimp only at hN hD
  refine hs _ fun h => ?_
  rcases h with h | h
  · obtain ⟨t', h1, h2, he⟩ := inRange_sub hD.2.2.2.1 hoD h
    by_cases hqr : rD = rr
    · subst hqr
      have := off_inj hN.2.2.2.1 ht (by omega) he
      omega
    · exact not_inRange_of_apart hN.2.2.1 hD.2.2.1 (nb_apart hctx hrr hrD (Ne.symm hqr)) ht
        (by rw [he]; exact Err.inRange_self hD.2.2.1 (by omega))
  · exact hN.2.2.2.2.2 t ht h

end

/-! ## The halves -/

theorem lHalf_size (n : FNode) (h0 : n.h = 0) (m : Nat) : (n.lHalf m).size = 368 := by
  simp [FNode.size, FNode.lHalf, h0]

theorem rHalf_size (n : FNode) (m : Nat) (b : BitVec 64) : (n.rHalf m b).size = 368 := by
  simp [FNode.size, FNode.rHalf]

/-- A node's memory in memory that agrees on its 368 bytes. -/
theorem at_keep {x : FNode} {d d' : DataMem} (h : x.At d) (hs : x.size = 368)
    (ha : ∀ t < 368, d'.get? (x.a + BitVec.ofNat 64 t) = d.get? (x.a + BitVec.ofNat 64 t)) :
    x.At d' :=
  h.congr fun b hb t ht => by
    rw [List.mem_singleton] at hb
    subst hb
    exact ha t (by rw [← hs]; exact ht)

theorem xHalf_eq (i : Nat) (n : FNode) (b : BitVec 64) :
    xHalf i n b = if sgt i then n.rHalf (smid i) b else n.lHalf (smid i) := rfl

theorem halves_at {i : Nat} {n : FNode} {b : BitVec 64} {d : DataMem}
    (hl : (n.lHalf (smid i)).At d) (hr : (n.rHalf (smid i) b).At d) :
    (xHalf i n b).At d ∧ (oHalf i n b).At d := by
  unfold xHalf oHalf
  split
  · exact ⟨hr, hl⟩
  · exact ⟨hl, hr⟩

/-- The key's half: its block, its length. -/
theorem xHalf_facts {i : Nat} (hi : i ≤ 11) {n : FNode} (h11 : n.vals.length = 11) (h0 : n.h = 0)
    {g : Nat → BitVec 64} (hna : n.a = g 80) :
    (xHalf i n (g 81)).a = nbase (sxr i) g ∧ (oHalf i n (g 81)).a = nbase (if sgt i then 11 else 12) g ∧
      (xHalf i n (g 81)).vals.length = sxlen i ∧ (xHalf i n (g 81)).size = 368 ∧
      (oHalf i n (g 81)).size = 368 ∧ (xHalf i n (g 81)).h = 0 := by
  obtain ⟨h4, h6, -, -, hxl, -, -⟩ := split_nums hi
  unfold xHalf oHalf sxr nbase
  rw [hxl]
  cases hs : sgt i <;> simp [FNode.rHalf, FNode.lHalf, FNode.size, h0, hna, h11]
  omega

/-- `FNode.AtIns` in memory that agrees on the node's 368 bytes. -/
theorem AtIns.keep {x : FNode} {d d' : DataMem} {i : Nat} {k v : Bool} (h : x.AtIns d i k v)
    (ha : ∀ t < 368, d'.get? (x.a + BitVec.ofNat 64 t) = d.get? (x.a + BitVec.ofNat 64 t)) :
    x.AtIns d' i k v := by
  obtain ⟨h11, hlen, hpar, hpi, hvals, h0, he⟩ := h
  have win : ∀ o n, o + n ≤ 368 → ∀ t, o ≤ t → t < o + n →
      d'.get? (x.a + BitVec.ofNat 64 t) = d.get? (x.a + BitVec.ofNat 64 t) :=
    fun o n h t h1 h2 => ha t (by omega)
  refine ⟨h11, word_win hlen (win 362 2 (by omega)), usize_base hpar fun t ht => ha t (by omega),
    fun hp0 => word_win (hpi hp0) (win 360 2 (by omega)), fun j hj => ?_, h0, he⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j hj
  have hs : ∀ b : Bool, shf b i j ≤ 10 := fun b => by
    simp only [shf]; split <;> omega
  have s1 := hs true
  have s2 := hs v
  have s3 := hs k
  exact ⟨usize_win a1 (win _ 8 (by omega)), usize_win a2 (win _ 8 (by omega)),
    usize_win a3 (win _ 8 (by omega)), usize_win a4 (win _ 8 (by omega)), a5, a6⟩

theorem σMid_ctx (i : Nat) : ∀ j ∈ ctxG, (σMid i).lookup j = none := by
  intro j hj
  have hj96 : j < 96 := by
    simp only [ctxG, loopGhosts, blkGhosts, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hj
    omega
  have h1 : (j == 96) = false := by simp; omega
  have h2 : (j == 97) = false := by simp; omega
  have h3 : (j == 98) = false := by simp; omega
  have h4 : (j == 99) = false := by simp; omega
  simp only [σMid, List.lookup, h1, h2, h3, h4]

theorem nil_ctx : ∀ j ∈ ctxG, ([] : List (Nat × Sym)).lookup j = none := fun _ _ => rfl

theorem nbase11 (g : Nat → BitVec 64) : nbase 11 g = g 80 := by simp [nbase]
theorem nbase12 (g : Nat → BitVec 64) : nbase 12 g = g 81 := by simp [nbase]

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The node blocks' bytes across a walk (`walk_keep`), by address. -/
theorem walk_keep' (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2} (hsA : SCut A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) {cj w : Nat} {ns : List FNode} {n : FNode}
    (hctx : SCtx rt r cj w ns n g st.data) {lim : List (Nat × Nat × Nat)} (hl : LimOk lim = true)
    {d1 : DataMem} (hs : SameOutside st.data.dmem d1 (InLim (A.envAt r.k g st.data) lim))
    (h11 : limIn lim 11 [] = true) (h12 : limIn lim 12 [] = true) :
    (∀ t < 368, d1.get? (g 80 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 80 + BitVec.ofNat 64 t)) ∧
      ∀ t < 368, d1.get? (g 81 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 81 + BitVec.ofNat 64 t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := walk_keep hr hS hsA hA hctx hl hs (.inl rfl) h11 ht (by rintro ⟨p, hp, -⟩; cases hp)
    rwa [nbase11] at this
  · have := walk_keep hr hS hsA hA hctx hl hs (.inr rfl) h12 ht (by rintro ⟨p, hp, -⟩; cases hp)
    rwa [nbase12] at this

/-- **`SB i` to `C1 i`**: the new node's `parent` and length, its keys copied (`memcpy`). -/
theorem step_sb (hr : r.Ok rt S) (hS : fsz ≤ S) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    (hcpy : MemcpySpec rt Sr) {cj w i : Nat} (hi : i ≤ 11) {S0 : SState} {lim : List (Nat × Nat × Nat)}
    (hw : run code jt ecuts (SB i).i (SB i).S = some [⟨[], S0, .call "memcpy" (C1 i).i⟩])
    (hok : callOk2 (σMid i) [] [] (SB i) (C1 i) 13 S0 lim [(12, 8, 8 + 8 * (10 - smid i))] [] = true)
    (hww : writesWithin S0 lim = true) (hlim : LimOk lim = true)
    (cov : ((SB i).dirty ++ lim ++ [(12, 8, 8 + 8 * (10 - smid i))]).all (fun q =>
      covered (σMid i) [] (SB i) (C1 i) q || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0)) (rdi0 : S0.reg .rdi = some (.ptr 12 ((8 : Nat) : Int)))
    (rsi0 : S0.reg .rsi = some (.ptr 11 ((8 + 8 * (smid i + 1) : Nat) : Int)))
    (rdx0 : S0.reg .rdx = some (.lit (8 * (10 - smid i))))
    (hl11 : limIn lim 11 [] = true)
    (hw0 : ∀ t < 8, findWrite 12 (0 + t) S0.mem = some (.lit 0, t))
    (hwl : ∀ t < 2, findWrite 12 (362 + t) S0.mem = some (.lit (10 - smid i), t)) :
    r.Reach S (SB i) (SP rt r cj w QSB) (r.In S (C1 i) (SP rt r cj w (QC1 i))) := by
  intro g st hA
  obtain ⟨h4, h6, -⟩ := split_nums hi
  refine copy_step hr hS hSr (A := SB i) (B := C1 i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl (σMid_ctx i) hw
    rfl hok hww hlim cov rsp0 rdi0 rsi0 rdx0 (.inr rfl) (.inl rfl) (by omega) (by omega) (by omega)
    hcpy (fun _ _ h => h) (fun d hd => memcpy_pc hd) ?_ hA
  intro ns n st1 d2 hctx hq hm hs1 hs2 hby
  have hctx0 := hctx
  obtain ⟨-, -, -, -, -, hna, hh0, h11, -⟩ := hctx0
  have hsc : SCut (SB i) := ⟨rfl, rfl⟩
  -- the leaf, kept
  have hk1 : ∀ t < 368, st1.data.dmem.get? (g 80 + BitVec.ofNat 64 t) =
      st.data.dmem.get? (g 80 + BitVec.ofNat 64 t) := fun t ht => by
    have := walk_keep hr hS hsc hA hctx hlim hs1 (.inl rfl) hl11 ht (by rintro ⟨p, hp, -⟩; cases hp)
    rwa [nbase11] at this
  have hk2 : ∀ t < 368, d2.dmem.get? (g 80 + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (g 80 + BitVec.ofNat 64 t) := fun t ht => by
    have := copy_keep hr hctx (rD := 12) (.inr rfl) (by omega) hs2 (.inl rfl) ht (.inl (by decide))
    rwa [nbase11] at this
  have hk2r : ∀ t < 368, (t < 8 ∨ 8 + 8 * (10 - smid i) ≤ t) →
      d2.dmem.get? (g 81 + BitVec.ofNat 64 t) = st1.data.dmem.get? (g 81 + BitVec.ofNat 64 t) :=
    fun t ht h => by
      have := copy_keep hr hctx (rD := 12) (.inr rfl) (by omega) hs2 (.inr rfl) ht (.inr h)
      rwa [nbase12] at this
  have hsz : n.size = 368 := by simp [FNode.size, hh0]
  have hn1 : n.At st1.data.dmem := at_keep hq hsz fun t ht => by rw [hna]; exact hk1 t ht
  have hn2 : n.At d2.dmem := at_keep hn1 hsz fun t ht => by rw [hna]; exact hk2 t ht
  have hm6 : smid i < n.vals.length := by omega
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := hq.2.2.2.2.1 (smid i) hm6
  have hb11 : ((SB i).envAt r.k g st.data).regions[11]? = some (g 80, 368) := hsc.r11
  have hb12 : ((SB i).envAt r.k g st.data).regions[12]? = some (g 81, 368) := hsc.r12
  rw [hna] at a1 a2 a3 a4
  have l1 := load_usize hb11 a1
  have l2 := load_usize hb11 a2
  have l3 := load_usize hb11 a3
  have l4 := load_usize hb11 a4
  have e1 : (BitVec.ofNat 64 n.vals[smid i].1).toNat = n.vals[smid i].1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.1]
  have e2 : (BitVec.ofNat 64 n.vals[smid i].2.1).toNat = n.vals[smid i].2.1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a2.1]
  have e3 : (BitVec.ofNat 64 n.vals[smid i].2.2.1).toNat = n.vals[smid i].2.2.1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a3.1]
  have e4 : (BitVec.ofNat 64 n.vals[smid i].2.2.2).toNat = n.vals[smid i].2.2.2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a4.1]
  refine ⟨hn2, ?_, fun j hj => ?_, ?_, ?_⟩
  · show n.vals[smid i]? = some ((((SB i).envAt r.k g st.data).load 11 (8 + 8 * smid i) 8).toNat,
      (((SB i).envAt r.k g st.data).load 11 (96 + 24 * smid i) 8).toNat,
      (((SB i).envAt r.k g st.data).load 11 (104 + 24 * smid i) 8).toNat,
      (((SB i).envAt r.k g st.data).load 11 (112 + 24 * smid i) 8).toNat) ∧
      (((SB i).envAt r.k g st.data).load 11 (112 + 24 * smid i) 8).toNat ≤
      (((SB i).envAt r.k g st.data).load 11 (96 + 24 * smid i) 8).toNat
    rw [l1, l2, l3, l4, e1, e2, e3, e4]
    exact ⟨List.getElem?_eq_getElem hm6, a5⟩
  · show UsizeAt d2.dmem (off (g 81) (8 + 8 * j)) (n.vals.drop (smid i + 1))[j].1
    simp only [List.length_drop] at hj
    rw [List.getElem_drop]
    have hs := (hn1.2.2.2.2.1 (smid i + 1 + j) (by omega)).1
    have hsrc : UsizeAt st1.data.dmem (off (nbase 11 g + BitVec.ofNat 64 (8 + 8 * (smid i + 1)))
        (8 * j)) n.vals[smid i + 1 + j].1 := by
      rw [nbase11, off, Repr.addr_add, ← hna, show 8 + 8 * (smid i + 1) + 8 * j =
        8 + 8 * (smid i + 1 + j) by omega]
      exact hs
    have := usize_copy hby (o := 8 * j) (by omega) hsrc
    rwa [nbase12, off, Repr.addr_add, show 8 + 8 * j = 8 + 8 * j from rfl] at this
  · show UsizeAt d2.dmem (g 81) 0
    have hu := wrote_usize hm hb12 (o := 0) (by omega) (by decide) hw0
    have := usize_win hu fun t h1 h2 => hk2r t (by omega) (.inl (by omega))
    simpa [off] using this
  · show WordAt d2.dmem (off (g 81) 362) 2 (10 - smid i)
    have hl := wrote_len hm hb12 (o := 362) (by omega) (by omega) hwl
    exact word_win hl fun t h1 h2 => hk2r t (by omega) (.inr (by omega))

/-- **`C1 i` to `C2 i`**: the new node's values copied (`memcpy`): the right half. -/
theorem step_c1 (hr : r.Ok rt S) (hS : fsz ≤ S) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    (hcpy : MemcpySpec rt Sr) {cj w i : Nat} (hi : i ≤ 11) {S0 : SState} {lim : List (Nat × Nat × Nat)}
    (hw : run code jt ecuts (C1 i).i (C1 i).S = some [⟨[], S0, .call "memcpy" (C2 i).i⟩])
    (hok : callOk2 [] [] [] (C1 i) (C2 i) 13 S0 lim [(12, 96, 96 + 24 * (10 - smid i))] [] = true)
    (hww : writesWithin S0 lim = true) (hlim : LimOk lim = true)
    (cov : ((C1 i).dirty ++ lim ++ [(12, 96, 96 + 24 * (10 - smid i))]).all (fun q =>
      covered [] [] (C1 i) (C2 i) q || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0)) (rdi0 : S0.reg .rdi = some (.ptr 12 ((96 : Nat) : Int)))
    (rsi0 : S0.reg .rsi = some (.ptr 11 ((96 + 24 * (smid i + 1) : Nat) : Int)))
    (rdx0 : S0.reg .rdx = some (.lit (24 * (10 - smid i))))
    (hl11 : limIn lim 11 [] = true) (hl12 : limIn lim 12 [] = true) :
    r.Reach S (C1 i) (SP rt r cj w (QC1 i)) (r.In S (C2 i) (SP rt r cj w (QC2 i))) := by
  intro g st hA
  obtain ⟨h4, h6, -⟩ := split_nums hi
  refine copy_step hr hS hSr (A := C1 i) (B := C2 i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl nil_ctx hw
    rfl hok hww hlim cov rsp0 rdi0 rsi0 rdx0 (.inr rfl) (.inl rfl) (by omega) (by omega) (by omega)
    hcpy (fun _ _ h => h) (fun d hd => memcpy_pc hd) ?_ hA
  intro ns n st1 d2 hctx hq hm hs1 hs2 hby
  rw [gC_nil]
  have hctx0 := hctx
  obtain ⟨-, -, -, -, -, hna, hh0, h11, -⟩ := hctx0
  obtain ⟨hn, hmid, hkeys, hpar, hlen⟩ := hq
  have hsc : SCut (C1 i) := ⟨rfl, rfl⟩
  obtain ⟨hk1l, hk1r⟩ := walk_keep' hr hS hsc hA hctx hlim hs1 hl11 hl12
  have hk2 : ∀ t < 368, d2.dmem.get? (g 80 + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (g 80 + BitVec.ofNat 64 t) := fun t ht => by
    have := copy_keep hr hctx (rD := 12) (.inr rfl) (by omega) hs2 (.inl rfl) ht (.inl (by decide))
    rwa [nbase11] at this
  have hk2r : ∀ t < 368, (t < 96 ∨ 96 + 24 * (10 - smid i) ≤ t) →
      d2.dmem.get? (g 81 + BitVec.ofNat 64 t) = st1.data.dmem.get? (g 81 + BitVec.ofNat 64 t) :=
    fun t ht h => by
      have := copy_keep hr hctx (rD := 12) (.inr rfl) (by omega) hs2 (.inr rfl) ht (.inr h)
      rwa [nbase12] at this
  have hsz : n.size = 368 := by simp [FNode.size, hh0]
  have hn1 : n.At st1.data.dmem := at_keep hn hsz fun t ht => by rw [hna]; exact hk1l t ht
  have hn2 : n.At d2.dmem := at_keep hn1 hsz fun t ht => by rw [hna]; exact hk2 t ht
  -- the new node's words at `d2`
  have hr2 : ∀ t < 368, (t < 96 ∨ 96 + 24 * (10 - smid i) ≤ t) →
      d2.dmem.get? (g 81 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 81 + BitVec.ofNat 64 t) :=
    fun t ht h => (hk2r t ht h).trans (hk1r t ht)
  have hdl : (n.vals.drop (smid i + 1)).length = 10 - smid i := by
    simp only [List.length_drop, h11]; omega
  have hlen' : WordAt d2.dmem (off (g 81) 362) 2 (n.vals.drop (smid i + 1)).length := by
    rw [hdl]; exact word_win hlen fun t h1 h2 => hr2 t (by omega) (.inr (by omega))
  have hpar' : UsizeAt d2.dmem (g 81) 0 :=
    usize_base hpar fun t ht => hr2 t (by omega) (.inl (by omega))
  refine ⟨hn2, hmid, ?_⟩
  show (FNode.mk (g 81) 0 0 0 (n.vals.drop (smid i + 1)) []).At d2.dmem
  refine FNode.At.mkLeaf (l := n.vals.drop (smid i + 1)) (by rw [hdl]; omega) hlen' hpar'
    fun j hj => ?_
  rw [hdl] at hj
  rw [List.getElem_drop]
  obtain ⟨-, b2, b3, b4, b5, b6⟩ := hn1.2.2.2.2.1 (smid i + 1 + j) (by omega)
  have key := hkeys j (by rw [hdl]; exact hj)
  rw [List.getElem_drop] at key
  have cp : ∀ o v, o + 8 ≤ 24 → UsizeAt st1.data.dmem (off n.a (96 + 24 * (smid i + 1 + j) + o)) v →
      UsizeAt d2.dmem (off (g 81) (96 + 24 * j + o)) v := by
    intro o v ho hu
    have hsrc : UsizeAt st1.data.dmem (off (nbase 11 g + BitVec.ofNat 64 (96 + 24 * (smid i + 1)))
        (24 * j + o)) v := by
      rw [nbase11, off, Repr.addr_add, ← hna, show 96 + 24 * (smid i + 1) + (24 * j + o) =
        96 + 24 * (smid i + 1 + j) + o by omega]
      exact hu
    have := usize_copy hby (o := 24 * j + o) (by omega) hsrc
    rwa [nbase12, off, Repr.addr_add, show 96 + (24 * j + o) = 96 + 24 * j + o by omega] at this
  refine ⟨usize_win key fun t h1 h2 => hr2 t (by omega) (.inl (by omega)),
    by simpa using cp 0 _ (by omega) (by simpa using b2), ?_, ?_, b5, b6⟩
  · have e : 96 + 24 * (smid i + 1 + j) + 8 = 104 + 24 * (smid i + 1 + j) := by omega
    have := cp 8 _ (by omega) (by rw [e]; exact b3)
    rwa [show 96 + 24 * j + 8 = 104 + 24 * j by omega] at this
  · have e : 96 + 24 * (smid i + 1 + j) + 16 = 112 + 24 * (smid i + 1 + j) := by omega
    have := cp 16 _ (by omega) (by rw [e]; exact b4)
    rwa [show 96 + 24 * j + 16 = 112 + 24 * j by omega] at this

omit [Host] in
/-- The halves after the leaf's length is written (`smid i`, at `362`), the new node kept. -/
theorem halves_after {n : FNode} (hh0 : n.h = 0) (h11 : n.vals.length = 11) {i : Nat}
    (hi : i ≤ 11) {g : Nat → BitVec 64} (hna : n.a = g 80) {d d1 : DataMem} (hn : n.At d)
    (hr : (n.rHalf (smid i) (g 81)).At d)
    (hk1l : ∀ t < 368, (t < 362 ∨ 364 ≤ t) →
      d1.get? (g 80 + BitVec.ofNat 64 t) = d.get? (g 80 + BitVec.ofNat 64 t))
    (hk1r : ∀ t < 368, d1.get? (g 81 + BitVec.ofNat 64 t) = d.get? (g 81 + BitVec.ofNat 64 t))
    (hl : WordAt d1 (off (g 80) 362) 2 (smid i)) :
    (xHalf i n (g 81)).At d1 ∧ (oHalf i n (g 81)).At d1 := by
  obtain ⟨h4, h6, -⟩ := split_nums hi
  have hl' : (n.lHalf (smid i)).At d1 :=
    FNode.At.lHalf hn hh0 (by omega) (fun t ht h => by rw [hna]; exact hk1l t ht h)
      (by rw [hna]; exact hl)
  exact halves_at hl' (at_keep hr (rHalf_size _ _ _) fun t ht => hk1r t ht)

/-- The other half's region. -/
def sor (i : Nat) : Nat := if sgt i then 11 else 12

omit [Host] in
theorem sor_facts {i : Nat} : (sor i = 11 ∨ sor i = 12) ∧ sor i ≠ sxr i := by
  unfold sor sxr
  cases sgt i <;> simp

omit [Host] in
/-- The halves' blocks. -/
theorem halves_a {i : Nat} (hi : i ≤ 11) {n : FNode} (h11 : n.vals.length = 11) (h0 : n.h = 0)
    {g : Nat → BitVec 64} (hna : n.a = g 80) :
    (xHalf i n (g 81)).a = nbase (sxr i) g ∧ (oHalf i n (g 81)).a = nbase (sor i) g :=
  ⟨(xHalf_facts hi h11 h0 hna).1, (xHalf_facts hi h11 h0 hna).2.1⟩

/-- **`C2 i` to `M1 i`**: the leaf's length, the key's half's keys from the key on moved
(`memmove`). -/
theorem step_c2m (hr : r.Ok rt S) (hS : fsz ≤ S) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    (hmv : MemmoveSpec rt Sr) {cj w i : Nat} (hi : i ≤ 11) (hlt : sidx i < sxlen i) {S0 : SState}
    {lim : List (Nat × Nat × Nat)}
    (hw : run code jt ecuts (C2 i).i (C2 i).S = some [⟨[], S0, .call "memmove" (M1 i).i⟩])
    (hok : callOk2 [] [] [] (C2 i) (M1 i) 13 S0 lim
      [(sxr i, 8 + 8 * (sidx i + 1), 8 + 8 * (sidx i + 1) + 8 * (sxlen i - sidx i))] [] = true)
    (hww : writesWithin S0 lim = true) (hlim : LimOk lim = true)
    (cov : ((C2 i).dirty ++ lim ++
      [(sxr i, 8 + 8 * (sidx i + 1), 8 + 8 * (sidx i + 1) + 8 * (sxlen i - sidx i))]).all (fun q =>
      covered [] [] (C2 i) (M1 i) q || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0))
    (rdi0 : S0.reg .rdi = some (.ptr (sxr i) ((8 + 8 * (sidx i + 1) : Nat) : Int)))
    (rsi0 : S0.reg .rsi = some (.ptr (sxr i) ((8 + 8 * sidx i : Nat) : Int)))
    (rdx0 : S0.reg .rdx = some (.lit (8 * (sxlen i - sidx i))))
    (hl11 : limIn lim 11 [(362, 364)] = true) (hl12 : limIn lim 12 [] = true)
    (hwl : ∀ t < 2, findWrite 11 (362 + t) S0.mem = some (.lit (smid i), t)) :
    r.Reach S (C2 i) (SP rt r cj w (QC2 i)) (r.In S (M1 i) (SP rt r cj w (QM1 i))) := by
  intro g st hA
  obtain ⟨h4, h6, hsl, hx6, hxl, hsxr, -⟩ := split_nums hi
  refine copy_step hr hS hSr (A := C2 i) (B := M1 i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl nil_ctx hw
    rfl hok hww hlim cov rsp0 rdi0 rsi0 rdx0 hsxr hsxr (by omega) (by omega) (by omega)
    hmv (fun _ _ h => h) (fun d hd => memmove_pc hd) ?_ hA
  intro ns n st1 d2 hctx hq hm hs1 hs2 hby
  rw [gC_nil]
  have hctx0 := hctx
  obtain ⟨-, -, -, -, -, hna, hh0, h11, -⟩ := hctx0
  obtain ⟨hn, hmid, hrh⟩ := hq
  have hsc : SCut (C2 i) := ⟨rfl, rfl⟩
  have hk1l : ∀ t < 368, (t < 362 ∨ 364 ≤ t) →
      st1.data.dmem.get? (g 80 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 80 + BitVec.ofNat 64 t) :=
    fun t ht h => by
      have := walk_keep hr hS hsc hA hctx hlim hs1 (.inl rfl) hl11 ht (by
        rintro ⟨p, hp, h1, h2⟩
        simp only [List.mem_singleton] at hp
        subst hp
        simp only at h1 h2
        omega)
      rwa [nbase11] at this
  have hk1r : ∀ t < 368,
      st1.data.dmem.get? (g 81 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 81 + BitVec.ofNat 64 t) :=
    fun t ht => by
      have := walk_keep hr hS hsc hA hctx hlim hs1 (.inr rfl) hl12 ht (by rintro ⟨p, hp, -⟩; cases hp)
      rwa [nbase12] at this
  have hl := wrote_len hm hsc.r11 (o := 362) (by omega) (by omega) hwl
  obtain ⟨hx1, ho1⟩ := halves_after hh0 h11 hi hna hn hrh hk1l hk1r hl
  obtain ⟨hxa, hoa⟩ := halves_a hi h11 hh0 hna
  obtain ⟨-, -, hxlen, hxs, hos, hxh⟩ := xHalf_facts hi h11 hh0 hna
  refine ⟨hmid, at_keep ho1 hos fun t ht => ?_, ?_⟩
  · rw [hoa]
    exact copy_keep hr hctx hsxr (by omega) hs2 sor_facts.1 ht (.inl sor_facts.2)
  · refine FNode.At.shiftKeys hx1 hxh (by omega) (by omega) ?_ fun t ht h => ?_
    · rw [hxa, hxlen]; exact hby
    · rw [hxa]
      exact copy_keep hr hctx hsxr (by omega) hs2 hsxr ht (.inr (by rw [hxlen] at h; omega))

/-- **`C2 i` to `E i`**: the leaf's length; the key goes last in its half. -/
theorem step_c2e (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} (hi : i ≤ 11)
    (heq : sidx i = sxlen i) {S0 : SState} {lim : List (Nat × Nat × Nat)}
    (hw : run code jt ecuts (C2 i).i (C2 i).S = some [⟨[], S0, .at (E i).i⟩])
    (hok : edgeOk2 [] (C2 i) (E i) 13 S0 lim = true)
    (hww : writesWithin S0 lim = true) (hlim : LimOk lim = true)
    (cov : ((C2 i).dirty ++ lim).all (fun q =>
      covered [] [] (C2 i) (E i) q || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (hl11 : limIn lim 11 [(362, 364)] = true) (hl12 : limIn lim 12 [] = true)
    (hwl : ∀ t < 2, findWrite 11 (362 + t) S0.mem = some (.lit (smid i), t)) :
    r.Reach S (C2 i) (SP rt r cj w (QC2 i)) (r.In S (E i) (SP rt r cj w (QM2 i))) := by
  intro g st hA
  obtain ⟨h4, h6, hsl, hx6, hxl, hsxr, -⟩ := split_nums hi
  refine At2.walk hr.1 hA hw ⟨trivial, trivial⟩ ⟨fun st1 hlf => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hlf
  refine .done _ (plain_step hr hS (A := C2 i) (B := E i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl nil_ctx hok
    hww hlim cov hA hm hpc fun ns n hctx hq hs1 => ?_)
  have hctx0 := hctx
  obtain ⟨-, -, -, -, -, hna, hh0, h11, -⟩ := hctx0
  obtain ⟨hn, hmid, hrh⟩ := hq
  have hsc : SCut (C2 i) := ⟨rfl, rfl⟩
  have hk1l : ∀ t < 368, (t < 362 ∨ 364 ≤ t) →
      st1.data.dmem.get? (g 80 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 80 + BitVec.ofNat 64 t) :=
    fun t ht h => by
      have := walk_keep hr hS hsc hA hctx hlim hs1 (.inl rfl) hl11 ht (by
        rintro ⟨p, hp, h1, h2⟩
        simp only [List.mem_singleton] at hp
        subst hp
        simp only at h1 h2
        omega)
      rwa [nbase11] at this
  have hk1r : ∀ t < 368,
      st1.data.dmem.get? (g 81 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 81 + BitVec.ofNat 64 t) :=
    fun t ht => by
      have := walk_keep hr hS hsc hA hctx hlim hs1 (.inr rfl) hl12 ht (by rintro ⟨p, hp, -⟩; cases hp)
      rwa [nbase12] at this
  have hl := wrote_len hm hsc.r11 (o := 362) (by omega) (by omega) hwl
  obtain ⟨hx1, ho1⟩ := halves_after hh0 h11 hi hna hn hrh hk1l hk1r hl
  obtain ⟨-, -, hxlen, -, -, hxh⟩ := xHalf_facts hi h11 hh0 hna
  exact ⟨hmid, ho1, FNode.At.atIns hx1 hxh (by omega) (by omega)⟩

/-- **`M1 i` to `M2 i`**: the key's half's values from the key on moved (`memmove`). -/
theorem step_m1 (hr : r.Ok rt S) (hS : fsz ≤ S) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    (hmv : MemmoveSpec rt Sr) {cj w i : Nat} (hi : i ≤ 11) (hlt : sidx i < sxlen i) {S0 : SState}
    {lim : List (Nat × Nat × Nat)}
    (hw : run code jt ecuts (M1 i).i (M1 i).S = some [⟨[], S0, .call "memmove" (M2 i).i⟩])
    (hok : callOk2 [] [] [] (M1 i) (M2 i) 13 S0 lim
      [(sxr i, 96 + 24 * (sidx i + 1), 96 + 24 * (sidx i + 1) + 24 * (sxlen i - sidx i))] [] = true)
    (hww : writesWithin S0 lim = true) (hlim : LimOk lim = true)
    (cov : ((M1 i).dirty ++ lim ++
      [(sxr i, 96 + 24 * (sidx i + 1), 96 + 24 * (sidx i + 1) + 24 * (sxlen i - sidx i))]).all (fun q =>
      covered [] [] (M1 i) (M2 i) q || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0))
    (rdi0 : S0.reg .rdi = some (.ptr (sxr i) ((96 + 24 * (sidx i + 1) : Nat) : Int)))
    (rsi0 : S0.reg .rsi = some (.ptr (sxr i) ((96 + 24 * sidx i : Nat) : Int)))
    (rdx0 : S0.reg .rdx = some (.lit (24 * (sxlen i - sidx i))))
    (hl11 : limIn lim 11 [] = true) (hl12 : limIn lim 12 [] = true) :
    r.Reach S (M1 i) (SP rt r cj w (QM1 i)) (r.In S (M2 i) (SP rt r cj w (QM2 i))) := by
  intro g st hA
  obtain ⟨h4, h6, hsl, hx6, hxl, hsxr, -⟩ := split_nums hi
  refine copy_step hr hS hSr (A := M1 i) (B := M2 i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl nil_ctx hw
    rfl hok hww hlim cov rsp0 rdi0 rsi0 rdx0 hsxr hsxr (by omega) (by omega) (by omega)
    hmv (fun _ _ h => h) (fun d hd => memmove_pc hd) ?_ hA
  intro ns n st1 d2 hctx hq hm hs1 hs2 hby
  rw [gC_nil]
  have hctx0 := hctx
  obtain ⟨-, -, -, -, -, hna, hh0, h11, -⟩ := hctx0
  obtain ⟨hmid, ho, hx⟩ := hq
  have hsc : SCut (M1 i) := ⟨rfl, rfl⟩
  obtain ⟨hk1l, hk1r⟩ := walk_keep' hr hS hsc hA hctx hlim hs1 hl11 hl12
  obtain ⟨hxa, hoa⟩ := halves_a hi h11 hh0 hna
  obtain ⟨-, -, hxlen, hxs, hos, hxh⟩ := xHalf_facts hi h11 hh0 hna
  have hk1 : ∀ rr, (rr = 11 ∨ rr = 12) → ∀ t < 368, st1.data.dmem.get? (nbase rr g + BitVec.ofNat 64 t) =
      st.data.dmem.get? (nbase rr g + BitVec.ofNat 64 t) := by
    rintro rr (rfl | rfl) t ht
    · rw [nbase11]; exact hk1l t ht
    · rw [nbase12]; exact hk1r t ht
  have ho1 : (oHalf i n (g 81)).At st1.data.dmem :=
    at_keep ho hos fun t ht => by rw [hoa]; exact hk1 _ sor_facts.1 t ht
  have hx1 : (xHalf i n (g 81)).AtIns st1.data.dmem (sidx i) true false :=
    AtIns.keep hx fun t ht => by rw [hxa]; exact hk1 _ hsxr t ht
  refine ⟨hmid, at_keep ho1 hos fun t ht => ?_, ?_⟩
  · rw [hoa]
    exact copy_keep hr hctx hsxr (by omega) hs2 sor_facts.1 ht (.inl sor_facts.2)
  · refine FNode.AtIns.shiftVals hx1 (by omega) ?_ fun t ht h => ?_
    · rw [hxa, hxlen]; exact hby
    · rw [hxa]
      exact copy_keep hr hctx hsxr (by omega) hs2 hsxr ht (.inr (by rw [hxlen] at h; omega))

/-- **`M2 i` to `E i`**: nothing written. -/
theorem step_m2 (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} {S0 : SState}
    (hw : run code jt ecuts (M2 i).i (M2 i).S = some [⟨[], S0, .at (E i).i⟩])
    (hok : edgeOk2 [] (M2 i) (E i) 13 S0 [] = true) (hww : writesWithin S0 [] = true)
    (cov : (M2 i).dirty.all (fun q => covered [] [] (M2 i) (E i) q ||
      ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true) :
    r.Reach S (M2 i) (SP rt r cj w (QM2 i)) (r.In S (E i) (SP rt r cj w (QM2 i))) := by
  intro g st hA
  refine At2.walk hr.1 hA hw ⟨trivial, trivial⟩ ⟨fun st1 hlf => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hlf
  refine .done _ (plain_step hr hS (A := M2 i) (B := E i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl nil_ctx hok
    hww rfl (by simpa using cov) hA hm hpc fun ns n hctx hq hs1 => ?_)
  have he : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p =>
    hs1 p fun ⟨q, hq, _⟩ => by cases hq
  obtain ⟨hmid, ho, hx⟩ := hq
  exact ⟨hmid, ho.congr fun b _ t _ => he _, AtIns.keep hx fun t _ => he _⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
