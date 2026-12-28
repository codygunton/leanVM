module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CPath

/-!
# `Program::new`'s collect: the loop's edges and frees

- `cov_mem`, `next_cm`: `next_c` with the edge's ranges in any order (the entry's store writes the
  `Vec`'s slot, a born region, between frame ranges).
- `edge2`: an edge to a cut whose regions past the base are a node's bytes (ghost `75`) and the
  entry's node (ghost `84`), inside blocks the function holds.
- `cs_free`: the loop's state across a `free` of a live node (`free_call`'s result).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop} {rel : Option (BitVec 64 → Prop)}

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **An edge's writes**, its ranges each among `l1` (covered) or `l2` (born). -/
theorem cov_mem {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st rel) {σ : List (Nat × Sym)} {d' : MachineData}
    {lim l1 l2 : List (Nat × Nat × Nat)} (hl : ∀ q ∈ A.dirty ++ lim, q ∈ l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hH : ∀ a, H g a → H' (gOf σ (A.envAt k g st.data)) a)
    (hU : ∀ a, Unm m0 a → H' (gOf σ (A.envAt k g st.data)) a) :
    ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) d') B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a := by
  intro a h
  rcases h with ⟨q0, hq0, hr0⟩ | h
  · have h' : InLim (A.envAt k g st.data) (l1 ++ l2) a := ⟨q0, hl q0 hq0, hr0⟩
    rw [inLim_append] at h'
    rcases h' with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hc h)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      have hq' := List.all_eq_true.mp hl2 q hq
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hq'
      replace hb : (A.regions g)[q.1]? = some (b, sz) := hb
      have hsz := sizeAt_of hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      rcases hA.born q.1 hq'.1 b sz hb i hi with h | h
      · exact .inr (.inr h)
      · exact .inr (.inl (hU _ (by unfold Unm; rw [h]; rfl)))
  · exact .inr (.inl (hH a h))

/-- **`next_c` with the edge's ranges in any order.** -/
theorem next_cm (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {P' : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At S A P g st) (hbA : BaseOk A = true)
    (hbB : BaseOk B = true) {Sl : SState} (hm : Match (A.envAt r.k g st.data) Sl st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 11 Sl lim = true) (hσ : ∀ j < 26, σ.lookup j = none)
    {l1 l2 : List (Nat × Nat × Nat)} (hl : ∀ q ∈ A.dirty ++ lim, q ∈ l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {nb : List HeapBlock} (hrt : RtIn Tb rt r.σ0 r.m0 nb st.data)
    (hin : ∀ q, 11 ≤ q → ∀ b n, (B.regions (gOf σ (A.envAt r.k g st.data)))[q]? = some (b, n) →
      0 < n ∧ ∃ x ∈ nb, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o)
    (hborn : ∀ q, 11 ≤ q → q < B.rs.length → q ∈ B.born)
    (hsep : ∀ q q2 b n b2 n2, 11 ≤ q → 11 ≤ q2 → q2 ≠ q →
      (B.regions (gOf σ (A.envAt r.k g st.data)))[q]? = some (b, n) →
      (B.regions (gOf σ (A.envAt r.k g st.data)))[q2]? = some (b2, n2) → (q ∉ B.ro ∨ q2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data) =
      (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt r.k g st.data)) st'.data) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' :=
  hA.next_out hm hpc hok (fresh_nb hr.2 hS hA hbA
      (base_keep (gOf_lt26 hσ) (rs_of_baseOk hbA) (rs_of_baseOk hbB)) hrt hin hborn hsep
      (hm.kept_ro hA.wf)) hal hbd
    (cov_mem hA hl hc hl2 (fun _ h => h) fun _ h => .inr h) hP

/-- **An edge to a cut of two regions past the base**: a node's bytes (ghost `75`, `n1` of them at
`o1` in the block `x`) and the entry's node (ghost `84`, `n2` at `o2` in `y`), both read-only. -/
theorem edge2 (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {P' : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At S A P g st) (hbA : BaseOk A = true)
    (hbB : BaseOk B = true) {Sl : SState} (hm : Match (A.envAt r.k g st.data) Sl st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 11 Sl lim = true) (hσk : (σ.map (·.1)).all (26 ≤ ·) = true)
    {l1 l2 : List (Nat × Nat × Nat)} (hl : ∀ q ∈ A.dirty ++ lim, q ∈ l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {nb : List HeapBlock} (hrt : RtIn Tb rt r.σ0 r.m0 nb st.data) {n1 n2 : Nat}
    (hB : B.rs = baseRs ++ [(75, n1), (84, n2)]) (hborn : 11 ∈ B.born ∧ 12 ∈ B.born)
    (hro : 11 ∈ B.ro ∧ 12 ∈ B.ro) (hal : B.aliases = [])
    {x y : HeapBlock} (hx : x ∈ nb) (hy : y ∈ nb) {o1 o2 : Nat} (h1 : 0 < n1 ∧ o1 + n1 ≤ x.2)
    (h2 : 0 < n2 ∧ o2 + n2 ≤ y.2)
    (h75 : gOf σ (A.envAt r.k g st.data) 75 = x.1 + BitVec.ofNat 64 o1)
    (h84 : gOf σ (A.envAt r.k g st.data) 84 = y.1 + BitVec.ofNat 64 o2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt r.k g st.data)) st'.data) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' := by
  have hreg := regs_of (B := B) (L := [(75, n1), (84, n2)]) hB
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hborn.1
      · exact hborn.2)
    (g' := gOf σ (A.envAt r.k g st.data)) (nb := nb)
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨h1.1, x, hx, o1, h1.2, h75⟩
      · exact ⟨h2.1, y, hy, o2, h2.2, h84⟩)
    (fun i i2 hi hi2 hne hro' => by
      simp only [List.length_cons, List.length_nil] at hi hi2
      exfalso
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show i2 = 0 ∨ i2 = 1 by omega) with rfl | rfl <;>
        simp_all)
  exact next_cm hr hS hA hbA hbB hm hpc hok (keys_none hσk) hl hc hl2 hrt hreg.1 hreg.2.1 hreg.2.2
    (fun q hq => by rw [hal] at hq; cases hq) hbd hP

omit [Host] in
/-- A ghost an edge sets that the cuts' facts do not read. -/
theorem vg_none' {σ : List (Nat × Sym)} (h : (σ.map (·.1)).all (fun j => !vecGhosts.contains j) = true) :
    ∀ j ∈ vecGhosts, σ.lookup j = none :=
  vg_none h

/-- **The collect's state across a `free`** of a live node `x`: the function holds its other
blocks as they were. -/
theorem cs_free {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem} {k : Nat}
    {F live : List HeapBlock} {g : Nat → BitVec 64} {d d2 : MachineData}
    (hcs : CS rt r cj t hh D k F live g d) {x : HeapBlock} (hxl : x ∈ live) {F' : List HeapBlock}
    (hF' : ∀ b, BTree.Live (BTree.restBlocks progGeom t k) F' b ↔
      BTree.Live (BTree.restBlocks progGeom t k) F b ∧ b ≠ x)
    (hrt2 : RtIn True rt r.σ0 r.m0 (((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ collNb live t t.count (g 73)).erase x) d2)
    (hag : AgreeBlks (((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ collNb live t t.count (g 73)).erase x)
      d.dmem d2.dmem) :
    CS rt r cj t hh D k F' (live.erase x) g d2 := by
  obtain ⟨⟨hb, h2⟩, hsh, h77, hL, hk', hlive, hagD, he, hmv, hnw, hnd, hh64⟩ := hcs
  have hrt := cs_rt (r := r) ⟨⟨hb, h2⟩, hsh, h77, hL, hk', hlive, hagD, he, hmv, hnw, hnd, hh64⟩
  obtain ⟨-, σ, -, -, -, -, ⟨hndn, -⟩, -, -⟩ := hrt
  set base := (g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj
    with hbase
  have hnd2 := List.nodup_append.mp hndn
  have hxc : x ∈ collNb live t t.count (g 73) := List.mem_append_left _ hxl
  have hxb : x ∉ base := fun h => hnd2.2.2 _ h _ hxc rfl
  have hlnd : live.Nodup := (hnd2.2.1).sublist (List.sublist_append_left _ _)
  have herase : (base ++ collNb live t t.count (g 73)).erase x =
      base ++ collNb (live.erase x) t t.count (g 73) := by
    rw [List.erase_append_right _ hxb, collNb, collNb, List.erase_append_left _ hxl]
  rw [herase] at hrt2 hag
  have hvx : ∀ i < 32 * t.count, t.count ≠ 0 →
      d2.dmem.get? (g 73 + BitVec.ofNat 64 i) = d.dmem.get? (g 73 + BitVec.ofNat 64 i) := by
    intro i hi h0
    exact hag _ (List.mem_append_right _ (vec_mem (live := live.erase x) (t := t) (buf := g 73) h0)) i hi
  refine ⟨⟨blkG_congr3 hb (fun b hb' i hi => hag b (List.mem_append_left _ hb') i hi) hrt2, h2⟩, hsh,
    h77, hL, hk', fun b => ?_, fun b hb' i hi => ?_, ?_, mapped_congr hmv fun i hi => ?_, hnw, hnd,
    hh64⟩
  · rw [hlnd.mem_erase_iff, hF', hlive]
    exact and_comm
  · rw [hag b (List.mem_append_right _ (List.mem_append_left _ hb')) i hi]
    exact hagD b (List.mem_of_mem_erase hb') i hi
  · by_cases h0 : t.count = 0
    · have hk0 : k = 0 := by omega
      subst hk0
      intro i hi
      simp at hi
    · refine elems_congr he fun i hi => ?_
      have := hvx i (by simp only [List.length_take, entries_length] at hi; omega) h0
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact hvx i hi (by omega)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
